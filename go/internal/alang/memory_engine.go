package alang

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"math"
	"math/big"
	"math/bits"
	"slices"
	"strings"
	"unicode/utf8"
)

// MemoryEvolutionStatus 描述記憶／規則在語意空間上的演化狀態。
type MemoryEvolutionStatus string

const (
	MemEvoSelfUnsat        MemoryEvolutionStatus = "SELF_UNSAT"
	MemEvoNoop             MemoryEvolutionStatus = "EQUIVALENT_NOOP"
	MemEvoTighten          MemoryEvolutionStatus = "STRICT_TIGHTENING"
	MemEvoRelax            MemoryEvolutionStatus = "CONTROLLED_RELAXATION"
	MemEvoTypeIncompatible MemoryEvolutionStatus = "TYPE_INCOMPATIBLE"
)

// MemoryEvolutionReport 為 EvolveMemory 的結構化語意演化驗證報告。
type MemoryEvolutionReport struct {
	Ok                  bool                  `json:"ok"`
	Unit                string                `json:"unit"`
	Status              MemoryEvolutionStatus `json:"status"`
	UnsatCore           []string              `json:"unsat_core,omitempty"`
	RelaxationWitness   map[string]any        `json:"relaxation_witness,omitempty"`
	DomainSurvivalRatio float64               `json:"domain_survival_ratio,omitempty"`
	Warnings            []string              `json:"warnings,omitempty"`
	ErrorCode           string                `json:"error_code,omitempty"`
	Message             string                `json:"message,omitempty"`
}

// SemilatticeMergeReport 為雙分支結晶記憶語意半格合併（Φ_A ∧ Φ_B）結果。
type SemilatticeMergeReport struct {
	Ok                bool     `json:"ok"`
	Unit              string   `json:"unit"`
	MergedAlang       string   `json:"merged_alang,omitempty"`
	MergedAlir        string   `json:"merged_alir,omitempty"`
	KeptInvariants    []string `json:"kept_invariants,omitempty"`
	PrunedRedundant   []string `json:"pruned_redundant,omitempty"`
	ConflictUnsatCore []string `json:"conflict_unsat_core,omitempty"`
}

// meUnitSpec 統一封裝 MemoryDecl 或 RuleDecl 供記憶引擎與 A2A 引擎共用。
type meUnitSpec struct {
	name       string
	isMemory   bool
	epoch      int64
	parentHash string
	evolution  string
	inputs     []InputDecl
	resolved   []ResolvedField
	clauses    []RequireClause
	types      []TypeDecl
	module     string
}

func meParseAndCheck(src string) (ProgramAst, error) {
	return meParseAndCheckWithBaseDir(src, "")
}

func meParseAndCheckWithBaseDir(src, baseDir string) (ProgramAst, error) {
	clean := strings.TrimPrefix(src, "\uFEFF")
	var ast ProgramAst
	var diags []Diagnostic
	if IsALIRSource(clean) {
		ast, _, diags = ParseALIR(clean)
	} else {
		ast, diags = ParseProgram(clean)
	}
	if !HasError(diags) && len(ast.Imports) > 0 {
		diags = append(diags, ResolveImports(&ast, strings.TrimSpace(baseDir))...)
	}
	if !HasError(diags) {
		diags = append(diags, CheckProgram(&ast)...)
	}
	if HasError(diags) {
		var msgs []string
		for _, d := range diags {
			if d.Severity == "error" {
				msgs = append(msgs, fmt.Sprintf("%s(%s): %s", d.Code, d.Unit, d.Message))
			}
		}
		return ast, errors.New("alang parse/check failed: " + strings.Join(msgs, "; "))
	}
	return ast, nil
}

func meFindUnit(ast ProgramAst, unitName string) (meUnitSpec, bool) {
	if unitName != "" {
		for _, m := range ast.Memories {
			if m.Name == unitName {
				return meUnitSpec{
					name: m.Name, isMemory: true, epoch: m.Epoch,
					parentHash: m.ParentHash, evolution: m.Evolution,
					inputs: m.Inputs, resolved: m.Resolved, clauses: m.Invariants,
					types: ast.Types, module: ast.Module,
				}, true
			}
		}
		for _, r := range ast.Rules {
			if r.Name == unitName {
				return meUnitSpec{
					name: r.Name, isMemory: false,
					inputs: r.Inputs, resolved: r.Resolved, clauses: r.Requires,
					types: ast.Types, module: ast.Module,
				}, true
			}
		}
		return meUnitSpec{}, false
	}
	if len(ast.Memories) > 0 {
		m := ast.Memories[0]
		return meUnitSpec{
			name: m.Name, isMemory: true, epoch: m.Epoch,
			parentHash: m.ParentHash, evolution: m.Evolution,
			inputs: m.Inputs, resolved: m.Resolved, clauses: m.Invariants,
			types: ast.Types, module: ast.Module,
		}, true
	}
	if len(ast.Rules) > 0 {
		r := ast.Rules[0]
		return meUnitSpec{
			name: r.Name, isMemory: false,
			inputs: r.Inputs, resolved: r.Resolved, clauses: r.Requires,
			types: ast.Types, module: ast.Module,
		}, true
	}
	return meUnitSpec{}, false
}

// ---------- R1 無碰撞 SMT 符號與 R6 數值精度安全縮放引擎 ----------

type meLeafVar struct {
	key       string // 結構化無碰撞鍵（u:<name> / f:<parent>.<field> / ...）
	smtSym    string // SMT-LIB2 引號符號（|u:<name>|）
	ty        RType  // 原生單元型別
	declScale int    // Z3 宣告所採用的共同小數精度
	isArray   bool   // 大型向量元素函式（declare-fun f (Int) T），不可當作純量變數探測
}

func meSmtDeclLine(sym, sortSpec string) string {
	if retSort, isFun := strings.CutPrefix(sortSpec, "fun:Int:"); isFun {
		return fmt.Sprintf("(declare-fun %s (Int) %s)", sym, retSort)
	}
	return fmt.Sprintf("(declare-const %s %s)", sym, sortSpec)
}

type meBoundExpr struct {
	e      *Expr
	env    *meSmtEnv
	bounds *meBoundsCache
}

// meBoundsCache 記住綁定值的值域；一個名稱用很多次時不必每次重算。
type meBoundsCache struct{ lo, hi *big.Int }

func (b meBoundExpr) intBounds(depth int) (lo, hi *big.Int) {
	if b.bounds.lo == nil {
		b.bounds.lo, b.bounds.hi = meIntBounds(b.e, b.env, depth)
	}
	return b.bounds.lo, b.bounds.hi
}

// meInputRef 指向一份輸入資料：key 是它的結構化鍵，ty 是它宣告的型別。
// 清單有幾個元素、怎麼宣告都要看 ty。運算式的型別可能比較寬：(if c a b) 是兩邊合起來的，a 不一定有那麼多元素。
// idx 不是空白時，它在一份長清單的第 idx 個元素裡：長清單的每個欄位是以索引為參數的函數，要套用到 idx 上。
type meInputRef struct {
	key, idx string
	ty       *RType
}

// leaf 回傳同一個位置底下另一個鍵的 SMT 寫法。
func (r meInputRef) leaf(key string) string {
	if r.idx == "" {
		return meSmtSym(key)
	}
	return "(" + meSmtSym(key) + " " + r.idx + ")"
}

func (r meInputRef) field(name string) meInputRef {
	return meInputRef{key: structuredFieldKey(r.key, name), idx: r.idx, ty: meFieldType(r.ty, name)}
}

// elem 回傳清單的第 i 個元素。
func (r meInputRef) elem(i int64) (meInputRef, bool) {
	switch {
	case r.ty == nil || i < 0 || i >= r.ty.Max:
		return meInputRef{}, false
	case r.ty.Max <= maxVecUnroll:
		return meInputRef{key: structuredElemKey(r.key, i), idx: r.idx, ty: r.ty.Elem}, true
	case r.isArray():
		return r.arrayElem(smtInt(i)), true
	}
	return meInputRef{}, false
}

func (r meInputRef) isArray() bool {
	return r.idx == "" && r.ty != nil && meIsArrayEncoded(r.ty)
}

// arrayElem 回傳長清單的第 idx 個元素，idx 是 SMT 的寫法。
func (r meInputRef) arrayElem(idx string) meInputRef {
	return meInputRef{key: structuredArrKey(r.key), idx: idx, ty: r.ty.Elem}
}

// meIsArrayEncoded：太長而不逐一展開的清單。
func meIsArrayEncoded(vecTy *RType) bool {
	return vecTy.Max > maxVecUnroll && vecTy.Elem != nil && !typeHasLargeVec(vecTy.Elem)
}

// meUnrolledElems 回傳逐一宣告的元素個數。元素裡還有長清單的長清單只宣告第一個，用來比較元素的型別。
func meUnrolledElems(vecTy *RType) int64 {
	switch {
	case vecTy.Max <= maxVecUnroll:
		return vecTy.Max
	case meIsArrayEncoded(vecTy):
		return 0
	}
	return 1
}

type meSmtEnv struct {
	commonScales map[string]int
	finerInputs  bool // 輸入的小數位數比這份規格寫的多，見 meSmtScaleMul
	input        map[string]meInputRef
	expr         map[string]meBoundExpr
}

func structuredArrKey(parent string) string {
	return "arr:" + parent
}

func newMeSmtEnv(commonScales map[string]int) *meSmtEnv {
	return &meSmtEnv{
		commonScales: commonScales,
		input:        map[string]meInputRef{},
		expr:         map[string]meBoundExpr{},
	}
}

func (env *meSmtEnv) clone() *meSmtEnv {
	ne := &meSmtEnv{
		commonScales: nil,
		input:        map[string]meInputRef{},
		expr:         map[string]meBoundExpr{},
	}
	if env != nil {
		ne.commonScales = env.commonScales
		ne.finerInputs = env.finerInputs
		for k, v := range env.input {
			ne.input[k] = v
		}
		for k, v := range env.expr {
			ne.expr[k] = v
		}
	}
	return ne
}

// rebind 回傳一份環境，name 的舊綁定全部移除，由呼叫端接著設定新的。
// let、量詞和暫時變數都可以重複使用外層的名稱；留著舊綁定，運算式就會讀到外層的值。
func (env *meSmtEnv) rebind(name string) *meSmtEnv {
	ne := env.clone()
	delete(ne.input, name)
	delete(ne.expr, name)
	return ne
}

// withInput 把 name 綁定到一份輸入資料。
func (env *meSmtEnv) withInput(name string, ref meInputRef) *meSmtEnv {
	ne := env.rebind(name)
	ne.input[name] = ref
	return ne
}

func (env *meSmtEnv) withBoundExpr(name string, val *Expr) *meSmtEnv {
	return env.withValue(name, val, env)
}

// withValue 把 name 綁定到 val；val 裡的名稱用 valEnv 解析。
func (env *meSmtEnv) withValue(name string, val *Expr, valEnv *meSmtEnv) *meSmtEnv {
	ne := env.rebind(name)
	ne.expr[name] = meBoundExpr{e: val, env: valEnv, bounds: &meBoundsCache{}}
	return ne
}

// lookupInput 回傳變數指向的輸入資料；沒有綁定過就是同名的輸入欄位。
// 變數也可能綁定到運算式，要先看 lookupExpr。
func (env *meSmtEnv) lookupInput(v *Expr) meInputRef {
	if env != nil {
		if ref, ok := env.input[v.Name]; ok {
			return ref
		}
	}
	return meInputRef{key: structuredUserKey(v.Name), ty: v.Ty}
}

func (env *meSmtEnv) lookupExpr(name string) (meBoundExpr, bool) {
	if env == nil || env.expr == nil {
		return meBoundExpr{}, false
	}
	v, ok := env.expr[name]
	return v, ok
}

func (env *meSmtEnv) declScaleOf(key string, ty *RType) int {
	orig := 0
	if ty != nil && ty.Kind == TyDecimal {
		orig = ty.Scale
	}
	if env != nil && env.commonScales != nil {
		if cs, ok := env.commonScales[key]; ok && cs > orig {
			return cs
		}
	}
	return orig
}

// maxScale 是這次比較裡最多的小數位數。用得比需要的多不影響結果，兩邊會乘上同樣的倍數。
func (env *meSmtEnv) maxScale() int {
	best := 0
	for _, scale := range env.commonScales {
		best = max(best, scale)
	}
	return best
}

func meSmtSym(key string) string {
	clean := strings.ReplaceAll(strings.ReplaceAll(key, "|", ""), "\\", "")
	return "|" + clean + "|"
}

func meIsNumericKind(k TypeKind) bool {
	return k == TyInt || k == TyDecimal
}

func meTypeScale(ty RType) int {
	if ty.Kind == TyDecimal {
		return ty.Scale
	}
	return 0
}

func mePow10Big(exp int) *big.Int {
	if exp <= 0 {
		return big.NewInt(1)
	}
	return new(big.Int).Exp(big.NewInt(10), big.NewInt(int64(exp)), nil)
}

func meMulPow10(val int64, delta int) *big.Int {
	b := big.NewInt(val)
	if delta <= 0 {
		return b
	}
	return b.Mul(b, mePow10Big(delta))
}

func meSmtBigInt(v *big.Int) string {
	if v == nil {
		return "0"
	}
	if v.Sign() < 0 {
		return "(- " + new(big.Int).Neg(v).String() + ")"
	}
	return v.String()
}

// meCheckAndPlanTypes 嚴格檢查新舊單元同名欄位之型別域相容性（R6 / CRYPTO-1）：
// - 嚴格拒絕跨領域型別轉換（date <-> int/decimal、bool/enum <-> numeric、str <-> 任何非 str 型別等）
// - 針對合法數值精度轉換（decimal scale s1 -> s2 或 int <-> decimal），計算共同精度 max(s1, s2)。
func meCheckAndPlanTypes(key string, oldTy, newTy RType, commonScales map[string]int) error {
	if meIsNumericKind(oldTy.Kind) && meIsNumericKind(newTy.Kind) {
		cs := max(meTypeScale(oldTy), meTypeScale(newTy))
		commonScales[key] = cs
		return nil
	}
	if oldTy.Kind != newTy.Kind {
		return fmt.Errorf("incompatible type evolution on %s: %s -> %s", key, oldTy.Kind, newTy.Kind)
	}
	switch oldTy.Kind {
	case TyRecord:
		newFields := make(map[string]RType, len(newTy.Fields))
		for _, nf := range newTy.Fields {
			newFields[nf.Name] = nf.Ty
		}
		for _, of := range oldTy.Fields {
			if nft, exists := newFields[of.Name]; exists {
				if err := meCheckAndPlanTypes(structuredFieldKey(key, of.Name), of.Ty, nft, commonScales); err != nil {
					return err
				}
			}
		}
	case TyVec:
		if oldTy.Elem != nil && newTy.Elem != nil {
			// 兩版宣告元素的方式可能不同，每一種都要排進來；漏掉的話，同一個符號在兩版會是不同的小數位數
			var keys []string
			if meIsArrayEncoded(&oldTy) || meIsArrayEncoded(&newTy) {
				keys = append(keys, structuredArrKey(key))
			}
			for i := range max(meUnrolledElems(&oldTy), meUnrolledElems(&newTy), 1) {
				keys = append(keys, structuredElemKey(key, i))
			}
			for _, elemKey := range keys {
				if err := meCheckAndPlanTypes(elemKey, *oldTy.Elem, *newTy.Elem, commonScales); err != nil {
					return err
				}
			}
		}
	}
	return nil
}

func meComputeScalePlan(oldUnit, newUnit meUnitSpec) (map[string]int, error) {
	commonScales := map[string]int{}
	newMap := make(map[string]RType, len(newUnit.resolved))
	for _, nf := range newUnit.resolved {
		newMap[nf.Name] = nf.Ty
	}
	for _, of := range oldUnit.resolved {
		if nft, exists := newMap[of.Name]; exists {
			if err := meCheckAndPlanTypes(structuredUserKey(of.Name), of.Ty, nft, commonScales); err != nil {
				return nil, err
			}
		}
	}
	return commonScales, nil
}

// meCollectDeclsAndDomain 以結構化無碰撞鍵（|u:<name>| / |f:<parent>.<field>|）宣告純變數與值域約束，
// 並依 commonScales 將數值上下界自動縮放至共同精度 max(s1, s2)；當 enforceGridDivisibility 為 true 且新版精度較粗時附加整除網格約束（R1 + R6）。
func meCollectDeclsAndDomain(key string, ty RType, commonScales map[string]int, enforceGridDivisibility bool, declMap map[string]string, domConds *[]string, leaves *[]meLeafVar) error {
	regDecl := func(leafKey, sort string, leafTy RType, declScale int) (string, error) {
		sym := meSmtSym(leafKey)
		if prev, ok := declMap[sym]; ok {
			if prev != sort {
				return "", fmt.Errorf("incompatible SMT sort for %s: %s vs %s", leafKey, prev, sort)
			}
		} else {
			declMap[sym] = sort
		}
		if leaves != nil {
			*leaves = append(*leaves, meLeafVar{key: leafKey, smtSym: sym, ty: leafTy, declScale: declScale})
		}
		return sym, nil
	}

	switch ty.Kind {
	case TyInt, TyDecimal:
		origScale := meTypeScale(ty)
		targetScale := origScale
		if commonScales != nil {
			if cs, ok := commonScales[key]; ok && cs > targetScale {
				targetScale = cs
			}
		}
		delta := targetScale - origScale
		sym, err := regDecl(key, "Int", ty, targetScale)
		if err != nil {
			return err
		}
		minSmt := meSmtBigInt(meMulPow10(ty.Min, delta))
		maxSmt := meSmtBigInt(meMulPow10(ty.Max, delta))
		*domConds = append(*domConds, fmt.Sprintf("(and (>= %s %s) (<= %s %s))", sym, minSmt, sym, maxSmt))
		if enforceGridDivisibility && delta > 0 {
			step := mePow10Big(delta).String()
			*domConds = append(*domConds, fmt.Sprintf("(= (mod %s %s) 0)", sym, step))
		}
	case TyStr:
		sym, err := regDecl(key, "String", ty, 0)
		if err != nil {
			return err
		}
		*domConds = append(*domConds, fmt.Sprintf("(and (>= (str.len %s) %d) (<= (str.len %s) %d))", sym, ty.Min, sym, ty.Max))
	case TyBool:
		if _, err := regDecl(key, "Bool", ty, 0); err != nil {
			return err
		}
	case TyDate:
		sym, err := regDecl(key, "Int", ty, 0)
		if err != nil {
			return err
		}
		*domConds = append(*domConds, fmt.Sprintf("(and (>= %s %s) (<= %s %s))", sym, smtInt(dayMin), sym, smtInt(dayMax)))
	case TyEnum:
		sym, err := regDecl(key, "String", ty, 0)
		if err != nil {
			return err
		}
		parts := make([]string, len(ty.Values))
		for i, v := range ty.Values {
			parts[i] = "(= " + sym + " " + smtStr(v) + ")"
		}
		if len(parts) == 1 {
			*domConds = append(*domConds, parts[0])
		} else if len(parts) > 1 {
			*domConds = append(*domConds, "(or "+strings.Join(parts, " ")+")")
		} else {
			*domConds = append(*domConds, "false")
		}
	case TyOpinion:
		syms := make([]string, 4)
		for i, c := range []string{"b", "d", "u", "a"} {
			ck := structuredOpinionCompKey(key, c)
			csym, err := regDecl(ck, "Int", RType{Kind: TyInt, Min: 0, Max: OpinionScale}, 0)
			if err != nil {
				return err
			}
			syms[i] = csym
			*domConds = append(*domConds, fmt.Sprintf("(and (>= %s 0) (<= %s %d))", csym, csym, OpinionScale))
		}
		*domConds = append(*domConds, fmt.Sprintf("(= (+ %s (+ %s %s)) %d)", syms[0], syms[1], syms[2], OpinionScale))
	case TyRecord:
		for _, f := range ty.Fields {
			if err := meCollectDeclsAndDomain(structuredFieldKey(key, f.Name), f.Ty, commonScales, enforceGridDivisibility, declMap, domConds, leaves); err != nil {
				return err
			}
		}
	case TyVec:
		lk := structuredLenKey(key)
		lsym, err := regDecl(lk, "Int", RType{Kind: TyInt, Min: ty.Min, Max: ty.Max}, 0)
		if err != nil {
			return err
		}
		*domConds = append(*domConds, fmt.Sprintf("(and (>= %s %d) (<= %s %d))", lsym, ty.Min, lsym, ty.Max))
		if ty.Elem != nil && ty.Max > 0 {
			if meIsArrayEncoded(&ty) {
				if err := meCollectArrayDeclsAndDomain(structuredArrKey(key), lsym, *ty.Elem, commonScales, enforceGridDivisibility, declMap, domConds, leaves); err != nil {
					return err
				}
			} else {
				for i := range meUnrolledElems(&ty) {
					elemKey := structuredElemKey(key, i)
					var elemConds []string
					if err := meCollectDeclsAndDomain(elemKey, *ty.Elem, commonScales, enforceGridDivisibility, declMap, &elemConds, leaves); err != nil {
						return err
					}
					if len(elemConds) > 0 {
						*domConds = append(*domConds, fmt.Sprintf("(=> (< %d %s) %s)", i, lsym, meAndExpr(elemConds)))
					}
				}
			}
		}
	}
	return nil
}

func meCollectArrayDeclsAndDomain(arrKey, lenSym string, ty RType, commonScales map[string]int, enforceGridDivisibility bool, declMap map[string]string, domConds *[]string, leaves *[]meLeafVar) error {
	regArr := func(leafKey, elemSort string, leafTy RType, declScale int) (string, error) {
		sym := meSmtSym(leafKey)
		arrSort := "fun:Int:" + elemSort
		if prev, ok := declMap[sym]; ok {
			if prev != arrSort {
				return "", fmt.Errorf("incompatible SMT array sort for %s: %s vs %s", leafKey, prev, arrSort)
			}
		} else {
			declMap[sym] = arrSort
		}
		if leaves != nil {
			*leaves = append(*leaves, meLeafVar{key: leafKey, smtSym: sym, ty: leafTy, declScale: declScale, isArray: true})
		}
		return sym, nil
	}
	wrapForall := func(qSuffix, body string) string {
		q := meSmtSym("q:me:" + arrKey + qSuffix)
		return fmt.Sprintf("(forall ((%s Int)) (=> (and (>= %s 0) (< %s %s)) %s))", q, q, q, lenSym, body)
	}
	qSym := func(qSuffix string) string {
		return meSmtSym("q:me:" + arrKey + qSuffix)
	}
	switch ty.Kind {
	case TyInt, TyDecimal:
		origScale := meTypeScale(ty)
		targetScale := origScale
		if commonScales != nil {
			if cs, ok := commonScales[arrKey]; ok && cs > targetScale {
				targetScale = cs
			}
		}
		delta := targetScale - origScale
		sym, err := regArr(arrKey, "Int", ty, targetScale)
		if err != nil {
			return err
		}
		q := qSym("")
		sel := fmt.Sprintf("(%s %s)", sym, q)
		minSmt := meSmtBigInt(meMulPow10(ty.Min, delta))
		maxSmt := meSmtBigInt(meMulPow10(ty.Max, delta))
		cond := fmt.Sprintf("(and (>= %s %s) (<= %s %s))", sel, minSmt, sel, maxSmt)
		if enforceGridDivisibility && delta > 0 {
			step := mePow10Big(delta).String()
			cond = fmt.Sprintf("(and %s (= (mod %s %s) 0))", cond, sel, step)
		}
		*domConds = append(*domConds, wrapForall("", cond))
	case TyStr:
		sym, err := regArr(arrKey, "String", ty, 0)
		if err != nil {
			return err
		}
		q := qSym("")
		sel := fmt.Sprintf("(%s %s)", sym, q)
		*domConds = append(*domConds, wrapForall("", fmt.Sprintf("(and (>= (str.len %s) %d) (<= (str.len %s) %d))", sel, ty.Min, sel, ty.Max)))
	case TyBool:
		if _, err := regArr(arrKey, "Bool", ty, 0); err != nil {
			return err
		}
	case TyDate:
		sym, err := regArr(arrKey, "Int", ty, 0)
		if err != nil {
			return err
		}
		q := qSym("")
		sel := fmt.Sprintf("(%s %s)", sym, q)
		*domConds = append(*domConds, wrapForall("", fmt.Sprintf("(and (>= %s %s) (<= %s %s))", sel, smtInt(dayMin), sel, smtInt(dayMax))))
	case TyEnum:
		sym, err := regArr(arrKey, "String", ty, 0)
		if err != nil {
			return err
		}
		q := qSym("")
		sel := fmt.Sprintf("(%s %s)", sym, q)
		parts := make([]string, len(ty.Values))
		for i, v := range ty.Values {
			parts[i] = "(= " + sel + " " + smtStr(v) + ")"
		}
		body := "false"
		if len(parts) == 1 {
			body = parts[0]
		} else if len(parts) > 1 {
			body = "(or " + strings.Join(parts, " ") + ")"
		}
		*domConds = append(*domConds, wrapForall("", body))
	case TyOpinion:
		q := qSym(":op")
		sels := make([]string, 4)
		var conds []string
		for i, c := range []string{"b", "d", "u", "a"} {
			ck := structuredOpinionCompKey(arrKey, c)
			csym, err := regArr(ck, "Int", RType{Kind: TyInt, Min: 0, Max: OpinionScale}, 0)
			if err != nil {
				return err
			}
			sel := fmt.Sprintf("(%s %s)", csym, q)
			sels[i] = sel
			conds = append(conds, fmt.Sprintf("(and (>= %s 0) (<= %s %d))", sel, sel, OpinionScale))
		}
		conds = append(conds, fmt.Sprintf("(= (+ %s (+ %s %s)) %d)", sels[0], sels[1], sels[2], OpinionScale))
		*domConds = append(*domConds, wrapForall(":op", meAndExpr(conds)))
	case TyRecord:
		for _, f := range ty.Fields {
			if err := meCollectArrayDeclsAndDomain(structuredFieldKey(arrKey, f.Name), lenSym, f.Ty, commonScales, enforceGridDivisibility, declMap, domConds, leaves); err != nil {
				return err
			}
		}
	case TyVec:
		lk := structuredLenKey(arrKey)
		lsym, err := regArr(lk, "Int", RType{Kind: TyInt, Min: ty.Min, Max: ty.Max}, 0)
		if err != nil {
			return err
		}
		q := qSym(":len")
		lsel := fmt.Sprintf("(%s %s)", lsym, q)
		*domConds = append(*domConds, wrapForall(":len", fmt.Sprintf("(and (>= %s %d) (<= %s %d))", lsel, ty.Min, lsel, ty.Max)))
		if ty.Elem != nil && ty.Max <= maxVecUnroll {
			for i := int64(0); i < ty.Max; i++ {
				if err := meCollectArrayDeclsAndDomain(structuredElemKey(arrKey, i), lenSym, *ty.Elem, commonScales, enforceGridDivisibility, declMap, domConds, leaves); err != nil {
					return err
				}
			}
		}
	}
	return nil
}

// meResolveVecExpr 去掉 let、綁定的名稱和晉升，回傳真正的運算式。
// 結果是清單時只會是 vec_lit、if，或 meInputPath 找得到的輸入資料。
func meResolveVecExpr(e *Expr, env *meSmtEnv, depth int) (*Expr, *meSmtEnv) {
	if e != nil && e.Ty != nil && e.Ty.Kind == TyVec {
		return meResolveSource(e, env, depth)
	}
	return meStripBindings(e, env, depth)
}

// meResolveSource 和 meResolveVecExpr 一樣，但 record 也會解析到底：record_lit、if 或輸入資料。
func meResolveSource(e *Expr, env *meSmtEnv, depth int) (*Expr, *meSmtEnv) {
	e, env = meStripBindings(e, env, depth)
	if e != nil && e.Kind == ExprCall && (e.Op == "get" || e.Op == "at") {
		return meSpreadAccess(e, env, depth)
	}
	return e, env
}

func meStripBindings(e *Expr, env *meSmtEnv, depth int) (*Expr, *meSmtEnv) {
	for steps := depth; e != nil && steps < maxSmtDepth; steps++ {
		if e.Kind == ExprCall && (e.Op == "promote_quorum" || e.Op == "promote_verified") && len(e.Args) >= 1 {
			e = e.Args[0]
			continue
		}
		if e.Kind == ExprCall && e.Op == "let" && len(e.Args) == 2 {
			env = env.withBoundExpr(e.Name, e.Args[0])
			e = e.Args[1]
			continue
		}
		if e.Kind == ExprVar {
			if be, ok := env.lookupExpr(e.Name); ok {
				e = be.e
				env = be.env
				continue
			}
		}
		break
	}
	return e, env
}

// meSpreadAccess 處理從別的資料取出來的清單，例如 (at m i) 或 (get (if c a b) tags)。
// 來源要執行時才知道，就拆成 if，每一支各讀一個固定的來源，由呼叫端逐支編碼。
func meSpreadAccess(e *Expr, env *meSmtEnv, depth int) (*Expr, *meSmtEnv) {
	if _, ok := meInputPath(e, env); ok {
		return e, env
	}
	if depth >= maxSmtDepth {
		smtTooDeep()
	}
	from, fromEnv := meResolveSource(e.Args[0], env, depth+1)
	if from == nil {
		smtNoExactForm()
	}
	call := func(op string, args ...*Expr) *Expr {
		return &Expr{Kind: ExprCall, Op: op, Name: e.Name, Args: args, Ty: e.Ty}
	}
	args := slices.Clone(e.Args)
	if e.Op == "at" && e.Args[1].Kind != ExprInt {
		// 索引要在原本的環境裡算，綁到一個沒人用的名稱再帶過去
		name := fromEnv.unusedName()
		args[1] = &Expr{Kind: ExprVar, Name: name, Ty: e.Args[1].Ty}
		fromEnv = fromEnv.withValue(name, e.Args[1], env)
	}
	accessOf := func(src *Expr) *Expr { return call(e.Op, append([]*Expr{src}, args[1:]...)...) }

	if from.Kind == ExprCall && from.Op == "if" {
		return call("if", from.Args[0], accessOf(from.Args[1]), accessOf(from.Args[2])), fromEnv
	}
	direct := accessOf(from)
	if _, ok := meInputPath(direct, fromEnv); ok {
		return direct, fromEnv
	}
	if e.Op == "get" {
		if i := slices.Index(from.FieldNames, e.Name); from.Kind == ExprCall && from.Op == "record_lit" && i >= 0 {
			return meResolveSource(from.Args[i], fromEnv, depth+1)
		}
		smtNoExactForm()
	}

	literal := func(i int64) *Expr { return &Expr{Kind: ExprInt, Int: i, Ty: &RType{Kind: TyInt, Min: i, Max: i}} }
	elem := func(i int64) *Expr { return call("at", from, literal(i)) }
	count := int64(0)
	if from.Kind == ExprCall && from.Op == "vec_lit" {
		count = int64(len(from.Args))
		elem = func(i int64) *Expr { return from.Args[i] }
	} else if ref, ok := meInputPath(from, fromEnv); ok && ref.ty != nil {
		if ref.isArray() {
			name := fromEnv.unusedName()
			elemRef := ref.arrayElem(meSmtIntValue(e.Args[1], env, depth+1))
			return &Expr{Kind: ExprVar, Name: name, Ty: e.Ty}, fromEnv.withInput(name, elemRef)
		}
		if ref.ty.Max <= maxVecUnroll {
			count = ref.ty.Max
		}
	}
	// 索引超出範圍的輸入另外由 meSmtIndexInRange 擋下，這裡選到哪一個元素都可以
	var choose func(lo, hi int64) *Expr
	choose = func(lo, hi int64) *Expr {
		if hi-lo == 1 {
			return elem(lo)
		}
		mid := (lo + hi) / 2
		return call("if", call("<", args[1], literal(mid)), choose(lo, mid), choose(mid, hi))
	}
	if count == 0 {
		smtNoExactForm()
	}
	return meResolveSource(choose(0, count), fromEnv, depth+1)
}

// meTrySpreadAccess 給只想知道資料來源的呼叫端用；找不到來源（例如空清單）時回傳 error，不放棄整條規則。
func meTrySpreadAccess(e *Expr, env *meSmtEnv, depth int) (src *Expr, srcEnv *meSmtEnv, err error) {
	defer catchSmtGiveUp(&err, "")
	src, srcEnv = meSpreadAccess(e, env, depth)
	return src, srcEnv, nil
}

// unusedName 回傳這份環境裡沒人用的名稱；@ 不能出現在規格的名稱裡，不會和輸入欄位相同。
func (env *meSmtEnv) unusedName() string {
	for i := 0; ; i++ {
		name := fmt.Sprintf("@%d", i)
		_, isExpr := env.expr[name]
		_, isInput := env.input[name]
		if !isExpr && !isInput {
			return name
		}
	}
}

// meInputPath 找出 e 直接讀的是哪一份輸入資料。e 是算出來的、或索引要執行時才知道，就回傳 false。
func meInputPath(e *Expr, env *meSmtEnv) (meInputRef, bool) {
	return meInputPathAt(e, env, false)
}

// meInputList 回傳 v 直接讀的是哪一份輸入清單；v 已經解析過，不是 vec_lit 也不是 if。
func meInputList(v *Expr, venv *meSmtEnv) meInputRef {
	ref, ok := meInputPath(v, venv)
	if !ok || ref.ty == nil || ref.ty.Kind != TyVec {
		smtNoExactForm()
	}
	return ref
}

// meScaleKey 回傳查「比較時用幾位小數」的鍵。同一份清單的元素位數都一樣，索引是多少不影響。
func meScaleKey(e *Expr, env *meSmtEnv) (string, bool) {
	ref, ok := meInputPathAt(e, env, true)
	return ref.key, ok
}

func meInputPathAt(e *Expr, env *meSmtEnv, anyIndex bool) (meInputRef, bool) {
	if e == nil {
		return meInputRef{}, false
	}
	if e.Kind == ExprVar {
		// let 或量詞綁定的名稱可以和輸入欄位同名，要先看綁定，不可以直接當成輸入欄位
		if be, ok := env.lookupExpr(e.Name); ok {
			return meInputPathAt(be.e, be.env, anyIndex)
		}
		return env.lookupInput(e), true
	}
	if e.Kind != ExprCall {
		return meInputRef{}, false
	}
	switch e.Op {
	case "get":
		ref, ok := meInputPathAt(e.Args[0], env, anyIndex)
		return ref.field(e.Name), ok
	case "at":
		ref, ok := meInputPathAt(e.Args[0], env, anyIndex)
		switch {
		case !ok:
			return meInputRef{}, false
		case e.Args[1].Kind == ExprInt:
			return ref.elem(e.Args[1].Int)
		case anyIndex:
			return ref.elem(0)
		}
	case "promote_quorum", "promote_verified":
		return meInputPathAt(e.Args[0], env, anyIndex)
	}
	return meInputRef{}, false
}

func meMaxScaleInExpr(e *Expr, env *meSmtEnv, depth int) int {
	if e == nil {
		return 0
	}
	if depth >= maxSmtDepth {
		smtTooDeep()
	}
	best := 0
	if e.Ty != nil && e.Ty.Kind == TyDecimal && e.Ty.Scale > best {
		best = e.Ty.Scale
	}
	switch e.Kind {
	case ExprVar:
		if be, ok := env.lookupExpr(e.Name); ok {
			if s := meMaxScaleInExpr(be.e, be.env, depth+1); s > best {
				best = s
			}
			return best
		}
		if key, ok := meScaleKey(e, env); ok {
			if s := env.declScaleOf(key, e.Ty); s > best {
				best = s
			}
		}
	case ExprCall:
		switch e.Op {
		case "let":
			return max(best, meMaxScaleInExpr(e.Args[1], env.withBoundExpr(e.Name, e.Args[0]), depth+1))
		case "if": // 條件裡的小數位數和結果無關
			return max(best, meMaxScaleInExpr(e.Args[1], env, depth+1), meMaxScaleInExpr(e.Args[2], env, depth+1))
		case "get", "at":
			if key, ok := meScaleKey(e, env); ok {
				return max(best, env.declScaleOf(key, e.Ty))
			}
			src, srcEnv, err := meTrySpreadAccess(e, env, depth+1)
			if err != nil {
				return max(best, env.maxScale())
			}
			return max(best, meMaxScaleInExpr(src, srcEnv, depth+1))
		case "vec_sum", "vec_map_sum":
			return max(best, meElemScale(e.Args[0], e.Name, e.Ty, env, depth+1))
		default:
			for _, a := range e.Args {
				if s := meMaxScaleInExpr(a, env, depth+1); s > best {
					best = s
				}
			}
		}
	}
	return best
}

// meElemScale 回傳清單元素的小數位數；field 不是空白就看元素的那個欄位。
func meElemScale(vecExpr *Expr, field string, ty *RType, env *meSmtEnv, depth int) int {
	if depth >= maxSmtDepth {
		smtTooDeep()
	}
	v, venv := meResolveVecExpr(vecExpr, env, depth)
	if v != nil && v.Kind == ExprCall && v.Op == "if" {
		return max(meElemScale(v.Args[1], field, ty, venv, depth+1), meElemScale(v.Args[2], field, ty, venv, depth+1))
	}
	if v != nil && v.Kind == ExprCall && v.Op == "vec_lit" {
		best := 0
		for _, elem := range v.Args {
			best = max(best, meMaxScaleInExpr(meElemField(elem, field), venv, depth+1))
		}
		return best
	}
	key, ok := meScaleKey(v, venv)
	if !ok {
		return env.maxScale()
	}
	key = structuredElemKey(key, 0)
	if field != "" {
		key = structuredFieldKey(key, field)
	}
	return env.declScaleOf(key, ty)
}

func meScaleSmtIntExpr(smtVal string, delta int) string {
	if delta < 0 {
		return smtGiveUp("the comparison would drop decimal places")
	}
	if delta == 0 {
		return smtVal
	}
	return fmt.Sprintf("(* %s %s)", smtVal, mePow10Big(delta).String())
}

func meSmtVecLen(e *Expr, env *meSmtEnv, depth int) string {
	if depth >= maxSmtDepth {
		return smtTooDeep()
	}
	v, venv := meResolveVecExpr(e, env, depth)
	if v == nil {
		return smtNoExactForm()
	}
	if v.Kind == ExprCall {
		switch v.Op {
		case "vec_lit":
			return smtInt(int64(len(v.Args)))
		case "if":
			return fmt.Sprintf("(ite %s %s %s)", meSmtExprD(v.Args[0], venv, depth+1), meSmtVecLen(v.Args[1], venv, depth+1), meSmtVecLen(v.Args[2], venv, depth+1))
		}
	}
	ref := meInputList(v, venv)
	return ref.leaf(structuredLenKey(ref.key))
}

func meApplyFieldsToKey(baseKey string, fields []string) string {
	cur := baseKey
	for _, fld := range fields {
		switch fld {
		case "__len_tag__":
			cur = structuredLenKey(cur)
		case "__op_b__":
			cur = structuredOpinionCompKey(cur, "b")
		case "__op_d__":
			cur = structuredOpinionCompKey(cur, "d")
		case "__op_u__":
			cur = structuredOpinionCompKey(cur, "u")
		case "__op_a__":
			cur = structuredOpinionCompKey(cur, "a")
		default:
			cur = structuredFieldKey(cur, fld)
		}
	}
	return cur
}

func meSmtAtFieldAccess(vecExpr *Expr, idxSmt string, fields []string, resTy *RType, targetScale int, env *meSmtEnv, depth int) string {
	if depth >= maxSmtDepth {
		return smtTooDeep()
	}
	v, venv := meResolveVecExpr(vecExpr, env, depth)
	if v == nil {
		return smtNoExactForm()
	}
	if v.Kind == ExprCall && v.Op == "if" {
		return fmt.Sprintf("(ite %s %s %s)",
			meSmtExprD(v.Args[0], venv, depth+1),
			meSmtAtFieldAccess(v.Args[1], idxSmt, fields, resTy, targetScale, venv, depth+1),
			meSmtAtFieldAccess(v.Args[2], idxSmt, fields, resTy, targetScale, venv, depth+1),
		)
	}
	if v.Kind == ExprCall && v.Op == "vec_lit" {
		elems := make([]string, len(v.Args))
		for i, arg := range v.Args {
			if len(fields) == 0 {
				if targetScale >= 0 {
					elems[i] = meEmitNumericAtScale(arg, targetScale, venv, depth+1)
				} else {
					elems[i] = meSmtExprD(arg, venv, depth+1)
				}
			} else if len(fields) == 1 && fields[0] == "__len_tag__" && arg.Ty != nil && arg.Ty.Kind == TyVec {
				elems[i] = meSmtVecLen(arg, venv, depth+1)
			} else {
				elems[i] = meSmtFieldAccess(arg, fields, resTy, targetScale, venv, depth+1)
			}
		}
		return smtBuildAtIte(idxSmt, elems, resTy)
	}
	ref := meInputList(v, venv)
	if ref.isArray() {
		return meSmtInputField(ref.arrayElem(idxSmt), fields, resTy, targetScale, venv)
	}
	if ref.ty.Max > maxVecUnroll {
		return smtNoExactForm()
	}
	if ref.ty.Max <= 0 {
		return smtDefaultVal(resTy)
	}
	elems := make([]string, ref.ty.Max)
	for i := range elems {
		el, _ := ref.elem(int64(i))
		elems[i] = meSmtInputField(el, fields, resTy, targetScale, venv)
	}
	return smtBuildAtIte(idxSmt, elems, resTy)
}

// meSmtInputField 編碼一份輸入資料底下的欄位；targetScale 小於 0 表示不換算小數位數。
func meSmtInputField(ref meInputRef, fields []string, resTy *RType, targetScale int, env *meSmtEnv) string {
	key := meApplyFieldsToKey(ref.key, fields)
	if targetScale < 0 {
		return ref.leaf(key)
	}
	return meScaleSmtIntExpr(ref.leaf(key), targetScale-env.declScaleOf(key, resTy))
}

func meSmtFieldAccess(e *Expr, fields []string, resTy *RType, targetScale int, env *meSmtEnv, depth int) string {
	if e == nil {
		return smtNoExactForm()
	}
	if depth >= maxSmtDepth {
		return smtTooDeep()
	}
	if len(fields) == 0 {
		if targetScale >= 0 {
			return meEmitNumericAtScale(e, targetScale, env, depth+1)
		}
		return meSmtExprD(e, env, depth+1)
	}
	if len(fields) == 1 && fields[0] == "__len_tag__" && e.Ty != nil && e.Ty.Kind == TyVec {
		return meSmtVecLen(e, env, depth+1)
	}
	switch e.Kind {
	case ExprVar:
		if be, ok := env.lookupExpr(e.Name); ok {
			return meSmtFieldAccess(be.e, fields, resTy, targetScale, be.env, depth+1)
		}
		return meSmtInputField(env.lookupInput(e), fields, resTy, targetScale, env)
	case ExprCall:
		switch e.Op {
		case "get":
			next := make([]string, 0, len(fields)+1)
			next = append(next, e.Name)
			next = append(next, fields...)
			return meSmtFieldAccess(e.Args[0], next, resTy, targetScale, env, depth+1)
		case "record_lit":
			for i, fn := range e.FieldNames {
				if fn == fields[0] {
					if len(fields) == 1 {
						if targetScale >= 0 {
							return meEmitNumericAtScale(e.Args[i], targetScale, env, depth+1)
						}
						return meSmtExprD(e.Args[i], env, depth+1)
					}
					return meSmtFieldAccess(e.Args[i], fields[1:], resTy, targetScale, env, depth+1)
				}
			}
			return smtNoExactForm()
		case "let":
			return meSmtFieldAccess(e.Args[1], fields, resTy, targetScale, env.withBoundExpr(e.Name, e.Args[0]), depth+1)
		case "at":
			idxSmt := meSmtIntValue(e.Args[1], env, depth+1)
			return meSmtAtFieldAccess(e.Args[0], idxSmt, fields, resTy, targetScale, env, depth+1)
		case "if":
			return fmt.Sprintf("(ite %s %s %s)",
				meSmtExprD(e.Args[0], env, depth+1),
				meSmtFieldAccess(e.Args[1], fields, resTy, targetScale, env, depth+1),
				meSmtFieldAccess(e.Args[2], fields, resTy, targetScale, env, depth+1),
			)
		case "promote_quorum", "promote_verified":
			return meSmtFieldAccess(e.Args[0], fields, resTy, targetScale, env, depth+1)
		}
	}
	return smtNoExactForm()
}

func meSmtOpinionComp(e *Expr, comp string, env *meSmtEnv, depth int) string {
	if e == nil {
		return smtNoExactForm()
	}
	if depth >= maxSmtDepth {
		return smtTooDeep()
	}
	tag := "__op_" + comp + "__"
	if e.Kind == ExprVar {
		if be, ok := env.lookupExpr(e.Name); ok {
			return meSmtOpinionComp(be.e, comp, be.env, depth+1)
		}
		ref := env.lookupInput(e)
		return ref.leaf(structuredOpinionCompKey(ref.key, comp))
	}
	if e.Kind == ExprCall {
		switch e.Op {
		case "get":
			return meSmtFieldAccess(e, []string{tag}, &RType{Kind: TyInt}, -1, env, depth+1)
		case "at":
			idxSmt := meSmtIntValue(e.Args[1], env, depth+1)
			return meSmtAtFieldAccess(e.Args[0], idxSmt, []string{tag}, &RType{Kind: TyInt}, -1, env, depth+1)
		case "opinion":
			switch comp {
			case "b":
				return meSmtIntValue(e.Args[0], env, depth+1)
			case "d":
				return meSmtIntValue(e.Args[1], env, depth+1)
			case "u":
				return meSmtIntValue(e.Args[2], env, depth+1)
			case "a":
				return meSmtIntValue(e.Args[3], env, depth+1)
			}
		case "decay":
			f := e.Args[1].Int
			b0 := meSmtOpinionComp(e.Args[0], "b", env, depth+1)
			d0 := meSmtOpinionComp(e.Args[0], "d", env, depth+1)
			nb := smtScaleMul(b0, f, OpinionScale, "round_floor")
			nd := smtScaleMul(d0, f, OpinionScale, "round_floor")
			switch comp {
			case "b":
				return nb
			case "d":
				return nd
			case "u":
				return fmt.Sprintf("(- %d (+ %s %s))", OpinionScale, nb, nd)
			case "a":
				return meSmtOpinionComp(e.Args[0], "a", env, depth+1)
			}
		case "if":
			return fmt.Sprintf("(ite %s %s %s)",
				meSmtExprD(e.Args[0], env, depth+1),
				meSmtOpinionComp(e.Args[1], comp, env, depth+1),
				meSmtOpinionComp(e.Args[2], comp, env, depth+1),
			)
		case "let":
			return meSmtOpinionComp(e.Args[1], comp, env.withBoundExpr(e.Name, e.Args[0]), depth+1)
		case "promote_quorum", "promote_verified":
			return meSmtOpinionComp(e.Args[0], comp, env, depth+1)
		}
	}
	return smtNoExactForm()
}

func meSmtVecSum(vecExpr *Expr, field string, targetScale int, env *meSmtEnv, depth int) string {
	if depth >= maxSmtDepth {
		return smtTooDeep()
	}
	v, venv := meResolveVecExpr(vecExpr, env, depth)
	if v == nil {
		return smtNoExactForm()
	}
	if v.Kind == ExprCall && v.Op == "if" {
		return fmt.Sprintf("(ite %s %s %s)",
			meSmtExprD(v.Args[0], venv, depth+1),
			meSmtVecSum(v.Args[1], field, targetScale, venv, depth+1),
			meSmtVecSum(v.Args[2], field, targetScale, venv, depth+1),
		)
	}
	terms := meVecSumTerms(v, venv, field, targetScale, depth)
	switch len(terms) {
	case 0:
		return "0"
	case 1:
		return terms[0]
	default:
		return "(+ " + strings.Join(terms, " ") + ")"
	}
}

// meVecSumTerms 列出要相加的每一項，不存在的元素是 0；v 已經解析過，不是 let 也不是 if。
func meVecSumTerms(v *Expr, venv *meSmtEnv, field string, targetScale int, depth int) []string {
	if v.Kind == ExprCall && v.Op == "vec_lit" {
		terms := make([]string, len(v.Args))
		for i, arg := range v.Args {
			if field == "" {
				terms[i] = meEmitNumericAtScale(arg, targetScale, venv, depth+1)
			} else {
				terms[i] = meSmtFieldAccess(arg, []string{field}, meFieldType(arg.Ty, field), targetScale, venv, depth+1)
			}
		}
		return terms
	}
	ref := meInputList(v, venv)
	if ref.ty.Max <= 0 {
		return nil
	}
	if ref.ty.Max > maxVecUnroll {
		smtNoExactForm()
	}
	lenSmt := ref.leaf(structuredLenKey(ref.key))
	elemTy := ref.ty.Elem
	var fields []string
	if field != "" {
		elemTy = meFieldType(elemTy, field)
		fields = []string{field}
	}
	terms := make([]string, ref.ty.Max)
	for i := range terms {
		el, _ := ref.elem(int64(i))
		terms[i] = fmt.Sprintf("(ite (< %d %s) %s 0)", i, lenSmt, meSmtInputField(el, fields, elemTy, targetScale, venv))
	}
	return terms
}

// meQuantElem 是量詞要檢查的一個元素。present 是元素存在的條件，空白表示一定存在。
type meQuantElem struct {
	present string
	env     *meSmtEnv
}

// meQuantElems 列出量詞依序檢查的元素；v 已經解析過，不是 let 也不是 if。
// 元素太多時不展開，只回傳一個代表，anySym 是它的索引，由呼叫端加上 forall 或 exists。
func meQuantElems(tag, varName string, v *Expr, venv, bodyEnv *meSmtEnv, depth int) (elems []meQuantElem, anySym string) {
	if v.Kind == ExprCall && v.Op == "vec_lit" {
		for _, arg := range v.Args {
			elems = append(elems, meQuantElem{env: bodyEnv.withValue(varName, arg, venv)})
		}
		return elems, ""
	}
	ref := meInputList(v, venv)
	if ref.ty.Max <= 0 {
		return nil, ""
	}
	lenSmt := ref.leaf(structuredLenKey(ref.key))
	if ref.isArray() {
		anySym = meSmtSym(fmt.Sprintf("q:%s:%s:%s:%d", tag, ref.key, varName, depth))
		sub := bodyEnv.withInput(varName, ref.arrayElem(anySym))
		return []meQuantElem{{present: fmt.Sprintf("(and (>= %s 0) (< %s %s))", anySym, anySym, lenSmt), env: sub}}, anySym
	}
	if ref.ty.Max > maxVecUnroll {
		smtNoExactForm()
	}
	for i := range ref.ty.Max {
		el, _ := ref.elem(i)
		elems = append(elems, meQuantElem{present: fmt.Sprintf("(< %d %s)", i, lenSmt), env: bodyEnv.withInput(varName, el)})
	}
	return elems, ""
}

// meSmtVecQuant 用 encode 編碼每一個元素的條件：meSmtExprD 只看值，meSmtAccepts 連算不算得出來一起看。
func meSmtVecQuant(isForall bool, varName string, vecExpr *Expr, vecEnv *meSmtEnv, bodyExpr *Expr, bodyEnv *meSmtEnv, depth int, encode func(*Expr, *meSmtEnv, int) string) string {
	if depth >= maxSmtDepth {
		return smtTooDeep()
	}
	v, venv := meResolveVecExpr(vecExpr, vecEnv, depth)
	if v == nil {
		return smtNoExactForm()
	}
	if v.Kind == ExprCall && v.Op == "if" {
		return fmt.Sprintf("(ite %s %s %s)",
			meSmtExprD(v.Args[0], venv, depth+1),
			meSmtVecQuant(isForall, varName, v.Args[1], venv, bodyExpr, bodyEnv, depth+1, encode),
			meSmtVecQuant(isForall, varName, v.Args[2], venv, bodyExpr, bodyEnv, depth+1, encode),
		)
	}
	elems, anySym := meQuantElems("me_vec", varName, v, venv, bodyEnv, depth)
	clauses := make([]string, len(elems))
	for i, el := range elems {
		clauses[i] = encode(bodyExpr, el.env, depth+1)
		if el.present != "" && isForall {
			clauses[i] = "(=> " + el.present + " " + clauses[i] + ")"
		} else if el.present != "" {
			clauses[i] = "(and " + el.present + " " + clauses[i] + ")"
		}
	}
	switch {
	case anySym != "" && isForall:
		return fmt.Sprintf("(forall ((%s Int)) %s)", anySym, clauses[0])
	case anySym != "":
		return fmt.Sprintf("(exists ((%s Int)) %s)", anySym, clauses[0])
	case len(clauses) == 1:
		return clauses[0]
	case isForall:
		return meAndExpr(clauses)
	case len(clauses) == 0:
		return "false"
	default:
		return "(or " + strings.Join(clauses, " ") + ")"
	}
}

// meSmtScaleMul 用這份規格自己的小數位數捨入，再換算到比較用的位數。
// 直接用比較用的位數捨入會得到別的結果：1.01 的三分之一取兩位是 0.33，取三位是 0.336。
// 輸入的位數比規格寫的多時，規格自己的位數裝不下，同一個比較裡的數值（包括寫死的小數）都改用比較用的位數。
func meSmtScaleMul(e *Expr, targetScale int, env *meSmtEnv, depth int) string {
	value, denom, pad := meScaleMulParts(e, targetScale, env, depth)
	return meScaleSmtIntExpr(smtScaleMul(value, e.Args[1].Int, denom, e.RoundMode), pad)
}

// meScaleMulParts 回傳 scale_mul 的被乘數、分母，以及捨入以後還要補幾位小數。
func meScaleMulParts(e *Expr, targetScale int, env *meSmtEnv, depth int) (value string, denom int64, pad int) {
	ownScale := meTypeScale(*e.Args[0].Ty)
	argScale := max(ownScale, meMaxScaleInExpr(e.Args[0], env, depth+1))
	if env.finerInputs {
		argScale = max(argScale, targetScale)
		ownScale = argScale
	}
	denom = e.Args[2].Int
	for range argScale - ownScale {
		if denom > math.MaxInt64/10 {
			smtGiveUp("the divisor is too large to compare across decimal places")
		}
		denom *= 10
	}
	return meEmitNumericAtScale(e.Args[0], argScale, env, depth+1), denom, targetScale - ownScale
}

// meSmtCompare 編碼兩個數值的比較，op 是 =、<、<=、> 或 >=。兩邊先換算到同樣的小數位數。
func meSmtCompare(op string, l, r *Expr, lenv, renv *meSmtEnv, depth int) string {
	scale := max(meMaxScaleInExpr(l, lenv, depth+1), meMaxScaleInExpr(r, renv, depth+1))
	isScaleMul := func(e *Expr) bool { return e != nil && e.Kind == ExprCall && e.Op == "scale_mul" }
	if e, env := meStripBindings(l, lenv, depth); isScaleMul(e) {
		return meSmtRoundedCompare(op, e, env, meEmitNumericAtScale(r, scale, renv, depth+1), scale, depth+1)
	}
	if e, env := meStripBindings(r, renv, depth); isScaleMul(e) {
		mirrored := map[string]string{"=": "=", "<": ">", "<=": ">=", ">": "<", ">=": "<="}[op]
		return meSmtRoundedCompare(mirrored, e, env, meEmitNumericAtScale(l, scale, lenv, depth+1), scale, depth+1)
	}
	return "(" + op + " " + meEmitNumericAtScale(l, scale, lenv, depth+1) + " " + meEmitNumericAtScale(r, scale, renv, depth+1) + ")"
}

// meSmtRoundedCompare 編碼 scale_mul 的結果和 other 的比較，other 已經換算到 scale 位小數。
// 捨入寫成沒有除法的不等式，意思相同；除法太多時 Z3 會用完步數，比不出結果。
func meSmtRoundedCompare(op string, e *Expr, env *meSmtEnv, other string, scale, depth int) string {
	value, denom, pad := meScaleMulParts(e, scale, env, depth)
	// 被除數是 x。捨入後的整數補上 pad 位小數再和 y 比，等於直接和 y / 10^pad 的整數部分比
	hi, lo := "__y", "__y"
	if pad != 0 {
		unit := meScaleSmtIntExpr("1", pad)
		hi, lo = "(div __y "+unit+")", "(- (div (- __y) "+unit+"))"
	}
	d := smtInt(denom)
	var atMost, atLeast string
	switch e.RoundMode {
	case "round_ceil":
		atMost = fmt.Sprintf("(<= __x (* %s %s))", d, hi)
		atLeast = fmt.Sprintf("(> __x (* %s (- %s 1)))", d, lo)
	case "round_half_even": // 剛好一半時取偶數
		atMost = fmt.Sprintf("(<= (* 2 __x) (- (* %s (+ (* 2 %s) 1)) (mod %s 2)))", d, hi, hi)
		atLeast = fmt.Sprintf("(>= (* 2 __x) (+ (* %s (- (* 2 %s) 1)) (mod %s 2)))", d, lo, lo)
	default:
		atMost = fmt.Sprintf("(< __x (* %s (+ %s 1)))", d, hi)
		atLeast = fmt.Sprintf("(>= __x (* %s %s))", d, lo)
	}
	cond := map[string]string{
		"<=": atMost,
		">":  "(not " + atMost + ")",
		">=": atLeast,
		"<":  "(not " + atLeast + ")",
		"=":  "(and " + atMost + " " + atLeast + ")",
	}[op]
	return fmt.Sprintf("(let ((__x (* %s %s)) (__y %s)) %s)", value, smtInt(e.Args[1].Int), other, cond)
}

// meSmtIntValue 編碼索引、意見分量這類整數運算式；結果不可以乘上比較小數時用的倍數。
func meSmtIntValue(e *Expr, env *meSmtEnv, depth int) string {
	return meEmitNumericAtScale(e, 0, env, depth)
}

func meEmitNumericAtScale(e *Expr, targetScale int, env *meSmtEnv, depth int) string {
	if e == nil {
		return smtNoExactForm()
	}
	if depth >= maxSmtDepth {
		return smtTooDeep()
	}
	switch e.Kind {
	case ExprInt:
		return meSmtBigInt(meMulPow10(e.Int, targetScale))
	case ExprDec:
		if e.Ty != nil && e.Ty.Kind == TyDecimal && targetScale >= e.Ty.Scale {
			return meSmtBigInt(meMulPow10(e.Ty.Min, targetScale-e.Ty.Scale))
		}
		return smtNoExactForm()
	case ExprVar:
		if be, ok := env.lookupExpr(e.Name); ok {
			return meEmitNumericAtScale(be.e, targetScale, be.env, depth+1)
		}
		return meSmtInputField(env.lookupInput(e), nil, e.Ty, targetScale, env)
	case ExprCall:
		switch e.Op {
		case "get":
			return meSmtFieldAccess(e.Args[0], []string{e.Name}, e.Ty, targetScale, env, depth+1)
		case "at":
			idxSmt := meSmtIntValue(e.Args[1], env, depth+1)
			return meSmtAtFieldAccess(e.Args[0], idxSmt, nil, e.Ty, targetScale, env, depth+1)
		case "let":
			if len(e.Args) == 2 {
				return meEmitNumericAtScale(e.Args[1], targetScale, env.withBoundExpr(e.Name, e.Args[0]), depth+1)
			}
		case "+":
			parts := make([]string, len(e.Args))
			for i, arg := range e.Args {
				parts[i] = meEmitNumericAtScale(arg, targetScale, env, depth+1)
			}
			return "(+ " + strings.Join(parts, " ") + ")"
		case "-":
			return "(- " + meEmitNumericAtScale(e.Args[0], targetScale, env, depth+1) + " " + meEmitNumericAtScale(e.Args[1], targetScale, env, depth+1) + ")"
		case "mul_bounded":
			// 有小數的那個因數乘上倍數，另一個維持整數；整數欄位在另一版改成小數時也算有小數
			scale0, scale1 := targetScale, 0
			if meMaxScaleInExpr(e.Args[1], env, depth+1) > 0 {
				scale0, scale1 = 0, targetScale
			}
			return "(* " + meEmitNumericAtScale(e.Args[0], scale0, env, depth+1) + " " + meEmitNumericAtScale(e.Args[1], scale1, env, depth+1) + ")"
		case "min":
			a0 := meEmitNumericAtScale(e.Args[0], targetScale, env, depth+1)
			a1 := meEmitNumericAtScale(e.Args[1], targetScale, env, depth+1)
			return "(let ((__a " + a0 + ") (__b " + a1 + ")) (ite (<= __a __b) __a __b))"
		case "max":
			a0 := meEmitNumericAtScale(e.Args[0], targetScale, env, depth+1)
			a1 := meEmitNumericAtScale(e.Args[1], targetScale, env, depth+1)
			return "(let ((__a " + a0 + ") (__b " + a1 + ")) (ite (>= __a __b) __a __b))"
		case "abs":
			a0 := meEmitNumericAtScale(e.Args[0], targetScale, env, depth+1)
			return "(let ((__a " + a0 + ")) (ite (< __a 0) (- __a) __a))"
		case "if":
			return fmt.Sprintf("(ite %s %s %s)",
				meSmtExprD(e.Args[0], env, depth+1),
				meEmitNumericAtScale(e.Args[1], targetScale, env, depth+1),
				meEmitNumericAtScale(e.Args[2], targetScale, env, depth+1),
			)
		case "scale_mul":
			return meSmtScaleMul(e, targetScale, env, depth)
		case "vec_sum":
			return meSmtVecSum(e.Args[0], "", targetScale, env, depth+1)
		case "vec_map_sum":
			return meSmtVecSum(e.Args[0], e.Name, targetScale, env, depth+1)
		case "promote_quorum", "promote_verified":
			return meEmitNumericAtScale(e.Args[0], targetScale, env, depth+1)
		case "date":
			return smtInt(IsoToDay(e.Args[0].Str))
		default:
			// 無因次整數運算（len / date_diff / belief / ...），若與已升精度整數變數比較則同乘 10^targetScale
			return meScaleSmtIntExpr(meSmtExprD(e, env, depth+1), targetScale)
		}
	}
	return meSmtExprD(e, env, depth+1)
}

func meSmtEq(l, r *Expr, lenv, renv *meSmtEnv, depth int) string {
	if depth >= maxSmtDepth {
		return smtTooDeep()
	}
	l, lenv = meResolveVecExpr(l, lenv, depth)
	r, renv = meResolveVecExpr(r, renv, depth)
	if l == nil || r == nil {
		return smtNoExactForm()
	}
	ty := l.Ty
	if ty == nil {
		ty = r.Ty
	}
	if ty != nil && (ty.Kind == TyVec || ty.Kind == TyRecord || ty.Kind == TyOpinion) {
		if l.Kind == ExprCall && l.Op == "if" {
			return fmt.Sprintf("(ite %s %s %s)",
				meSmtExprD(l.Args[0], lenv, depth+1),
				meSmtEq(l.Args[1], r, lenv, renv, depth+1),
				meSmtEq(l.Args[2], r, lenv, renv, depth+1),
			)
		}
		if r.Kind == ExprCall && r.Op == "if" {
			return fmt.Sprintf("(ite %s %s %s)",
				meSmtExprD(r.Args[0], renv, depth+1),
				meSmtEq(l, r.Args[1], lenv, renv, depth+1),
				meSmtEq(l, r.Args[2], lenv, renv, depth+1),
			)
		}
	}
	if ty != nil {
		switch ty.Kind {
		case TyInt, TyDecimal:
			return meSmtCompare("=", l, r, lenv, renv, depth)
		case TyVec:
			if l.Kind == ExprCall && l.Op == "vec_lit" && r.Kind == ExprCall && r.Op == "vec_lit" {
				if len(l.Args) != len(r.Args) {
					return "false"
				}
				if len(l.Args) == 0 {
					return "true"
				}
				clauses := make([]string, len(l.Args))
				for i := range l.Args {
					clauses[i] = meSmtEq(l.Args[i], r.Args[i], lenv, renv, depth+1)
				}
				return meAndExpr(clauses)
			}
			if l.Ty == nil || r.Ty == nil {
				return smtNoExactForm()
			}
			lenL := meSmtVecLen(l, lenv, depth+1)
			lenR := meSmtVecLen(r, renv, depth+1)
			isLiteral := func(v *Expr) bool { return v.Kind == ExprCall && v.Op == "vec_lit" }
			isLarge := func(v *Expr, venv *meSmtEnv) bool {
				return !isLiteral(v) && meInputList(v, venv).ty.Max > maxVecUnroll
			}
			if isLarge(l, lenv) || isLarge(r, renv) {
				qSym := meSmtSym(fmt.Sprintf("q:me_eq:%d", depth))
				idxName := fmt.Sprintf("__me_eq_idx_%d", depth)
				vecElemSym := func(v *Expr, venv *meSmtEnv) (*Expr, *meSmtEnv) {
					if ref, ok := meInputPath(v, venv); ok && ref.isArray() {
						return &Expr{Kind: ExprVar, Name: "__elem", Ty: v.Ty.Elem}, venv.withInput("__elem", ref.arrayElem(qSym))
					}
					sub := venv.withInput(idxName, meInputRef{key: qSym})
					return &Expr{
						Kind: ExprCall,
						Op:   "at",
						Args: []*Expr{v, {Kind: ExprVar, Name: idxName, Ty: &RType{Kind: TyInt, Min: 0, Max: 1024}}},
						Ty:   v.Ty.Elem,
					}, sub
				}
				elExpr, elEnv := vecElemSym(l, lenv)
				erExpr, erEnv := vecElemSym(r, renv)
				eqElem := meSmtEq(elExpr, erExpr, elEnv, erEnv, depth+1)
				return fmt.Sprintf("(and (= %s %s) (forall ((%s Int)) (=> (and (>= %s 0) (< %s %s)) %s)))",
					lenL, lenR, qSym, qSym, qSym, lenL, eqElem)
			}
			maxOf := func(v *Expr, venv *meSmtEnv) int64 {
				if isLiteral(v) {
					return int64(len(v.Args))
				}
				return meInputList(v, venv).ty.Max
			}
			maxN := min(maxOf(l, lenv), maxOf(r, renv))
			vecElemAt := func(v *Expr, venv *meSmtEnv, idx int64) (*Expr, *meSmtEnv) {
				if isLiteral(v) {
					return v.Args[idx], venv
				}
				elem, _ := meInputList(v, venv).elem(idx)
				return &Expr{Kind: ExprVar, Name: "__elem", Ty: v.Ty.Elem}, venv.withInput("__elem", elem)
			}
			clauses := make([]string, 0, maxN+1)
			clauses = append(clauses, "(= "+lenL+" "+lenR+")")
			for i := range maxN {
				elExpr, elEnv := vecElemAt(l, lenv, i)
				erExpr, erEnv := vecElemAt(r, renv, i)
				eqI := meSmtEq(elExpr, erExpr, elEnv, erEnv, depth+1)
				clauses = append(clauses, fmt.Sprintf("(=> (< %d %s) %s)", i, lenL, eqI))
			}
			return meAndExpr(clauses)
		case TyOpinion:
			comps := []string{"b", "d", "u", "a"}
			clauses := make([]string, 4)
			for i, c := range comps {
				clauses[i] = fmt.Sprintf("(= %s %s)",
					meSmtOpinionComp(l, c, lenv, depth+1),
					meSmtOpinionComp(r, c, renv, depth+1),
				)
			}
			return meAndExpr(clauses)
		case TyRecord:
			if len(ty.Fields) == 0 {
				return "true"
			}
			fieldOf := func(rec *Expr, rc *meSmtEnv, f ResolvedField) (*Expr, *meSmtEnv) {
				if rec.Kind == ExprCall && rec.Op == "record_lit" {
					for i, fn := range rec.FieldNames {
						if fn == f.Name && i < len(rec.Args) {
							return rec.Args[i], rc
						}
					}
				}
				ft := f.Ty
				return &Expr{Kind: ExprCall, Op: "get", Name: f.Name, Args: []*Expr{rec}, Ty: &ft}, rc
			}
			clauses := make([]string, len(ty.Fields))
			for i, f := range ty.Fields {
				fl, flc := fieldOf(l, lenv, f)
				fr, frc := fieldOf(r, renv, f)
				clauses[i] = meSmtEq(fl, fr, flc, frc, depth+1)
			}
			return meAndExpr(clauses)
		}
	}
	return "(= " + meSmtExprD(l, lenv, depth+1) + " " + meSmtExprD(r, renv, depth+1) + ")"
}

// meSmtClause 編碼「直譯器會收下這條條件」；做不到時回傳原因，呼叫端不可以略過這條條件繼續比對。
func meSmtClause(e *Expr, env *meSmtEnv) (string, error) {
	if !canSmt(e) {
		return "", errors.New("it uses an operator or a vector that Z3 cannot take")
	}
	return tryEncodeSmt(func() string { return meSmtAccepts(e, env, 0) })
}

// meCanCompare 判斷比對新舊版時能不能精確編碼這條條件；不能的話，這份記憶之後就沒辦法改版。
func meCanCompare(e *Expr) bool {
	_, err := meSmtClause(e, newMeSmtEnv(nil))
	return err == nil
}

func meSmtExprD(e *Expr, env *meSmtEnv, depth int) string {
	if e == nil {
		return smtNoExactForm()
	}
	if depth >= maxSmtDepth {
		return smtTooDeep()
	}
	switch e.Kind {
	case ExprInt:
		return smtInt(e.Int)
	case ExprDec:
		if e.Ty != nil && e.Ty.Kind == TyDecimal {
			return smtInt(e.Ty.Min)
		}
		return smtNoExactForm()
	case ExprStr:
		return smtStr(e.Str)
	case ExprBool:
		if e.Bool {
			return "true"
		}
		return "false"
	case ExprVar:
		if be, ok := env.lookupExpr(e.Name); ok {
			return meSmtExprD(be.e, be.env, depth+1)
		}
		ref := env.lookupInput(e)
		return ref.leaf(ref.key)
	case ExprCall:
		switch e.Op {
		case "date":
			return smtInt(IsoToDay(e.Args[0].Str))
		case "let":
			return meSmtExprD(e.Args[1], env.withBoundExpr(e.Name, e.Args[0]), depth+1)
		case "get":
			return meSmtFieldAccess(e.Args[0], []string{e.Name}, e.Ty, -1, env, depth+1)
		case "at":
			idxSmt := meSmtIntValue(e.Args[1], env, depth+1)
			return meSmtAtFieldAccess(e.Args[0], idxSmt, nil, e.Ty, -1, env, depth+1)
		case "vec_sum", "vec_map_sum", "scale_mul", "+", "-", "mul_bounded", "min", "max", "abs":
			// 小數的比較都經過 meEmitNumericAtScale，會走到這裡的只有整數
			return meSmtIntValue(e, env, depth+1)
		case "forall_vec":
			return meSmtVecQuant(true, e.Name, e.Args[0], env, e.Args[1], env, depth+1, meSmtExprD)
		case "exists_vec":
			return meSmtVecQuant(false, e.Name, e.Args[0], env, e.Args[1], env, depth+1, meSmtExprD)
		case "len":
			if e.Args[0].Ty != nil && e.Args[0].Ty.Kind == TyVec {
				return meSmtVecLen(e.Args[0], env, depth+1)
			}
			return "(str.len " + meSmtExprD(e.Args[0], env, depth+1) + ")"
		case "belief":
			return meSmtOpinionComp(e.Args[0], "b", env, depth+1)
		case "disbelief":
			return meSmtOpinionComp(e.Args[0], "d", env, depth+1)
		case "uncertainty":
			return meSmtOpinionComp(e.Args[0], "u", env, depth+1)
		case "expected_prob":
			b := meSmtOpinionComp(e.Args[0], "b", env, depth+1)
			u := meSmtOpinionComp(e.Args[0], "u", env, depth+1)
			aConst := smtBaseRate(e.Args[0])
			return fmt.Sprintf("(+ %s %s)", b, smtScaleMul(u, aConst, OpinionScale, "round_floor"))
		case "promote_quorum", "promote_verified":
			return meSmtExprD(e.Args[0], env, depth+1)
		case "=":
			return meSmtEq(e.Args[0], e.Args[1], env, env, depth+1)
		case "!=":
			return "(not " + meSmtEq(e.Args[0], e.Args[1], env, env, depth+1) + ")"
		case "in":
			if len(e.Args) == 2 {
				return meSmtEq(e.Args[0], e.Args[1], env, env, depth+1)
			}
			eqs := make([]string, len(e.Args)-1)
			for i := 1; i < len(e.Args); i++ {
				eqs[i-1] = meSmtEq(e.Args[0], e.Args[i], env, env, depth+1)
			}
			return "(or " + strings.Join(eqs, " ") + ")"
		case "<", "<=", ">", ">=":
			if (e.Args[0].Ty != nil && meIsNumericKind(e.Args[0].Ty.Kind)) || (e.Args[1].Ty != nil && meIsNumericKind(e.Args[1].Ty.Kind)) ||
				e.Args[0].Kind == ExprInt || e.Args[0].Kind == ExprDec || e.Args[1].Kind == ExprInt || e.Args[1].Kind == ExprDec {
				return meSmtCompare(e.Op, e.Args[0], e.Args[1], env, env, depth)
			}
			return "(" + e.Op + " " + meSmtExprD(e.Args[0], env, depth+1) + " " + meSmtExprD(e.Args[1], env, depth+1) + ")"
		case "date_diff":
			return "(- " + meSmtExprD(e.Args[0], env, depth+1) + " " + meSmtExprD(e.Args[1], env, depth+1) + ")"
		case "and":
			a := make([]string, len(e.Args))
			for i, arg := range e.Args {
				a[i] = meSmtExprD(arg, env, depth+1)
			}
			return "(and " + strings.Join(a, " ") + ")"
		case "or":
			a := make([]string, len(e.Args))
			for i, arg := range e.Args {
				a[i] = meSmtExprD(arg, env, depth+1)
			}
			return "(or " + strings.Join(a, " ") + ")"
		case "not":
			return "(not " + meSmtExprD(e.Args[0], env, depth+1) + ")"
		case "implies":
			return "(=> " + meSmtExprD(e.Args[0], env, depth+1) + " " + meSmtExprD(e.Args[1], env, depth+1) + ")"
		case "if":
			return "(ite " + meSmtExprD(e.Args[0], env, depth+1) + " " + meSmtExprD(e.Args[1], env, depth+1) + " " + meSmtExprD(e.Args[2], env, depth+1) + ")"
		}
	}
	return smtNoExactForm()
}

func meReconstructFieldVal(key string, ty RType, flat map[string]any) any {
	switch ty.Kind {
	case TyRecord:
		m := make(map[string]any, len(ty.Fields))
		for _, f := range ty.Fields {
			m[f.Name] = meReconstructFieldVal(structuredFieldKey(key, f.Name), f.Ty, flat)
		}
		return m
	case TyOpinion:
		toI := func(c string) int64 {
			if v, ok := flat[meSmtSym(structuredOpinionCompKey(key, c))].(int64); ok {
				return v
			}
			return 0
		}
		return map[string]any{
			"b": toI("b"),
			"d": toI("d"),
			"u": toI("u"),
			"a": toI("a"),
		}
	case TyVec:
		n := int64(0)
		if v, ok := flat[meSmtSym(structuredLenKey(key))].(int64); ok {
			n = v
		}
		if n < 0 {
			n = 0
		}
		if ty.Elem != nil && ty.Max <= maxVecUnroll {
			if n > ty.Max {
				n = ty.Max
			}
			res := make([]any, n)
			for i := int64(0); i < n; i++ {
				res[i] = meReconstructFieldVal(structuredElemKey(key, i), *ty.Elem, flat)
			}
			return res
		}
		if n > 8 {
			n = 8
		}
		return make([]any, n)
	default:
		return flat[meSmtSym(key)]
	}
}

func meParseGetValueStructured(block string, inputs []ResolvedField, leafBySym map[string]meLeafVar) map[string]any {
	flat := map[string]any{}
	idx := strings.IndexByte(block, '(')
	if idx >= 0 {
		if sx, ok := parseSmtSx(block[idx:]); ok && sx.isLst {
			for _, pair := range sx.items {
				if !pair.isLst || len(pair.items) != 2 || pair.items[0].isLst || pair.items[0].isStr {
					continue
				}
				lf, exists := leafBySym[pair.items[0].atom]
				if !exists {
					continue
				}
				valTy := lf.ty
				if valTy.Kind == TyDecimal {
					valTy.Scale = lf.declScale
					flat[pair.items[0].atom] = smtValToGo(pair.items[1], valTy)
				} else if valTy.Kind == TyInt && lf.declScale > 0 {
					raw := smtValToGo(pair.items[1], RType{Kind: TyInt})
					if n, okI := raw.(int64); okI {
						flat[pair.items[0].atom] = n / pow10(lf.declScale)
					} else {
						flat[pair.items[0].atom] = raw
					}
				} else {
					flat[pair.items[0].atom] = smtValToGo(pair.items[1], valTy)
				}
			}
		}
	}
	out := make(map[string]any, len(inputs))
	for _, f := range inputs {
		out[f.Name] = meReconstructFieldVal(structuredUserKey(f.Name), f.Ty, flat)
	}
	return out
}

func meZ3SectionHasError(section string) bool {
	for _, line := range strings.Split(section, "\n") {
		trimmed := strings.TrimSpace(line)
		if strings.HasPrefix(trimmed, "(error ") || strings.HasPrefix(trimmed, "(error\"") {
			return true
		}
	}
	return false
}

func meExprUsesVar(e *Expr, varName string) bool {
	if e == nil {
		return false
	}
	switch e.Kind {
	case ExprVar:
		return e.Name == varName
	case ExprCall:
		for _, a := range e.Args {
			if meExprUsesVar(a, varName) {
				return true
			}
		}
	}
	return false
}

func meClausesUseVar(clauses []RequireClause, varName string) bool {
	for _, c := range clauses {
		if meExprUsesVar(c.Expr, varName) {
			return true
		}
	}
	return false
}

func meAndExpr(parts []string) string {
	switch len(parts) {
	case 0:
		return "true"
	case 1:
		return parts[0]
	default:
		return "(and " + strings.Join(parts, " ") + ")"
	}
}

func meCheckUnitSat(u meUnitSpec) (bool, []string, error) {
	declMap := map[string]string{}
	var domConds []string
	for _, f := range u.resolved {
		if err := meCollectDeclsAndDomain(structuredUserKey(f.Name), f.Ty, nil, false, declMap, &domConds, nil); err != nil {
			return false, nil, err
		}
	}
	declNames := make([]string, 0, len(declMap))
	for k := range declMap {
		declNames = append(declNames, k)
	}
	slices.Sort(declNames)

	lines := []string{"(set-option :produce-unsat-cores true)", "(set-logic ALL)"}
	for _, k := range declNames {
		lines = append(lines, meSmtDeclLine(k, declMap[k]))
	}
	for _, cond := range domConds {
		lines = append(lines, "(assert "+cond+")")
	}
	bySym := map[string]string{}
	var syms []string
	for idx, c := range u.clauses {
		exprSmt, err := meSmtClause(c.Expr, newMeSmtEnv(nil))
		if err != nil {
			return false, nil, fmt.Errorf("E_MEMORY_SMT_UNSUPPORTED: clause %q in %s cannot be formally encoded for Z3: %w", c.Code, u.name, err)
		}
		sym := fmt.Sprintf("__p%d", idx)
		bySym[sym] = c.Code
		syms = append(syms, sym)
		lines = append(lines, "(declare-const "+sym+" Bool)", "(assert (= "+sym+" "+exprSmt+"))")
	}
	assume := "()"
	if len(syms) > 0 {
		assume = "(" + strings.Join(syms, " ") + ")"
	}
	lines = append(lines, `(echo "__Q_sat__")`, "(check-sat-assuming "+assume+")", `(echo "__C_sat__")`, "(get-unsat-core)")

	stdout, _, err := defaultZ3Pool.Query(strings.Join(lines, "\n"))
	if err != nil {
		return false, nil, err
	}
	sec := splitSections(stdout)
	if meZ3SectionHasError(sec[""]) || meZ3SectionHasError(sec["__Q_sat__"]) {
		return false, nil, fmt.Errorf("z3 reported solver error during satisfiability check: %s", strings.TrimSpace(sec[""]+"\n"+sec["__Q_sat__"]))
	}
	ans := firstWord(sec["__Q_sat__"])
	if ans == "unsat" {
		var core []string
		if parsed, ok := parseSmtSx(sec["__C_sat__"]); ok && parsed.isLst {
			for _, it := range parsed.items {
				if !it.isLst && !it.isStr {
					if code, exists := bySym[it.atom]; exists {
						core = append(core, code)
					}
				}
			}
		}
		return false, core, nil
	}
	if ans != "sat" {
		return false, nil, fmt.Errorf("z3 returned unexpected status: %s", ans)
	}
	return true, nil, nil
}

// EvolveMemory 透過 Z3 形式化驗證新舊記憶（或規則）之間的邏輯蘊含關係：
// 1) SAT(new) 檢查自洽性（失敗回報 SELF_UNSAT + unsat_core）
// 2) SAT(new ∧ ¬old) 與 SAT(old ∧ ¬new) 判定 EQUIVALENT_NOOP / STRICT_TIGHTENING / CONTROLLED_RELAXATION
// 3) 嚴格收緊時估算領域存活率，崩塌超過 95%（存活率 < 0.05）附加 W_OVERCONSTRAINED_COLLAPSE
// 4) 放寬時檢查 evolution == "relax" 且 humanAuthorized == true，否則阻擋並回報 E_MEMORY_ILLEGAL_RELAXATION。
func EvolveMemory(oldSrc, newSrc, unitName string, humanAuthorized bool) (MemoryEvolutionReport, error) {
	return EvolveMemoryWithBaseDir(oldSrc, "", newSrc, "", unitName, humanAuthorized)
}

// EvolveMemoryWithBaseDir 與 EvolveMemory 相同，並支援對含 (import ...) 之新舊規格傳入各自的 baseDir。
func EvolveMemoryWithBaseDir(oldSrc, oldBaseDir, newSrc, newBaseDir, unitName string, humanAuthorized bool) (report MemoryEvolutionReport, err error) {
	defer catchSmtGiveUp(&err, "E_MEMORY_SMT_UNSUPPORTED: ")
	oldAst, err := meParseAndCheckWithBaseDir(oldSrc, oldBaseDir)
	if err != nil {
		return MemoryEvolutionReport{}, fmt.Errorf("old source error: %w", err)
	}
	newAst, err := meParseAndCheckWithBaseDir(newSrc, newBaseDir)
	if err != nil {
		return MemoryEvolutionReport{}, fmt.Errorf("new source error: %w", err)
	}

	newUnit, okNew := meFindUnit(newAst, unitName)
	if !okNew {
		return MemoryEvolutionReport{}, fmt.Errorf("unit %q not found in new source", unitName)
	}
	targetName := unitName
	if targetName == "" {
		targetName = newUnit.name
	}
	oldUnit, okOld := meFindUnit(oldAst, targetName)
	if !okOld && unitName == "" {
		oldUnit, okOld = meFindUnit(oldAst, "")
	}
	if !okOld {
		return MemoryEvolutionReport{}, fmt.Errorf("unit %q not found in old source", targetName)
	}

	if !defaultZ3Pool.Available() {
		return MemoryEvolutionReport{}, ErrZ3Unavailable
	}

	// (a0) R6 / CRYPTO-1：先執行跨領域型別相容性檢查並建立共同數值精度縮放表 max(s1, s2)
	commonScales, typeErr := meComputeScalePlan(oldUnit, newUnit)
	if typeErr != nil {
		return MemoryEvolutionReport{
			Ok:        false,
			Unit:      newUnit.name,
			Status:    MemEvoTypeIncompatible,
			ErrorCode: "E_MEMORY_TYPE_INCOMPATIBLE",
			Message:   typeErr.Error(),
		}, nil
	}

	// (a) 檢查 SAT(new)
	newSat, unsatCore, err := meCheckUnitSat(newUnit)
	if err != nil {
		return MemoryEvolutionReport{}, err
	}
	if !newSat {
		return MemoryEvolutionReport{
			Ok:        false,
			Unit:      newUnit.name,
			Status:    MemEvoSelfUnsat,
			UnsatCore: unsatCore,
			ErrorCode: "E_MEMORY_SELF_UNSAT",
			Message:   fmt.Sprintf("new version of %s is self-contradictory (UNSAT)", newUnit.name),
		}, nil
	}

	// (b) SAT(new ∧ ¬old) 與 (c) SAT(old ∧ ¬new)（使用無碰撞結構化符號與共同精度縮放）
	declMap := map[string]string{}
	var oldDom, oldReadable, newDom []string
	var newLeaves []meLeafVar
	newInputSet := make(map[string]bool, len(newUnit.resolved))
	for _, f := range newUnit.resolved {
		newInputSet[f.Name] = true
	}
	for _, f := range oldUnit.resolved {
		// 若舊欄位已從新版移除且從未被任何舊不變量引用（純冗餘遺留欄位），則予以投影略過避免誤判放寬；
		// 凡被舊不變量引用或零不變量單元之欄位，仍嚴格保留其舊值域約束以防偷刪受約欄位。
		if !newInputSet[f.Name] && len(oldUnit.clauses) > 0 && !meClausesUseVar(oldUnit.clauses, f.Name) {
			continue
		}
		err := meCollectDeclsAndDomain(structuredUserKey(f.Name), f.Ty, commonScales, false, declMap, &oldDom, nil)
		if err == nil {
			err = meCollectDeclsAndDomain(structuredUserKey(f.Name), f.Ty, commonScales, true, declMap, &oldReadable, nil)
		}
		if err != nil {
			return MemoryEvolutionReport{
				Ok:        false,
				Unit:      newUnit.name,
				Status:    MemEvoTypeIncompatible,
				ErrorCode: "E_MEMORY_TYPE_INCOMPATIBLE",
				Message:   err.Error(),
			}, nil
		}
	}
	for _, f := range newUnit.resolved {
		if err := meCollectDeclsAndDomain(structuredUserKey(f.Name), f.Ty, commonScales, true, declMap, &newDom, &newLeaves); err != nil {
			return MemoryEvolutionReport{
				Ok:        false,
				Unit:      newUnit.name,
				Status:    MemEvoTypeIncompatible,
				ErrorCode: "E_MEMORY_TYPE_INCOMPATIBLE",
				Message:   err.Error(),
			}, nil
		}
	}

	oldRules, err := meOldRules(oldUnit, commonScales, oldDom, oldReadable)
	if err != nil {
		return MemoryEvolutionReport{}, err
	}
	newRules, err := meSmtRules("new", newUnit, newMeSmtEnv(commonScales))
	if err != nil {
		return MemoryEvolutionReport{}, err
	}
	oldParts := append(oldDom, oldRules...)
	newParts := append(newDom, newRules...)

	declNames := make([]string, 0, len(declMap))
	for k := range declMap {
		declNames = append(declNames, k)
	}
	slices.Sort(declNames)

	lines := []string{"(set-logic ALL)"}
	for _, k := range declNames {
		lines = append(lines, meSmtDeclLine(k, declMap[k]))
	}
	lines = append(lines,
		"(declare-const __old_ok Bool)",
		"(assert (= __old_ok "+meAndExpr(oldParts)+"))",
		"(declare-const __new_ok Bool)",
		"(assert (= __new_ok "+meAndExpr(newParts)+"))",
	)

	leafBySym := make(map[string]meLeafVar, len(newLeaves))
	varNames := make([]string, 0, len(newLeaves))
	for _, lf := range newLeaves {
		leafBySym[lf.smtSym] = lf
		if !lf.isArray {
			varNames = append(varNames, lf.smtSym)
		}
	}

	lines = append(lines,
		`(echo "__Q_relax__")`,
		"(check-sat-assuming (__new_ok (not __old_ok)))",
	)
	if len(varNames) > 0 {
		lines = append(lines, `(echo "__V_relax__")`, "(get-value ("+strings.Join(varNames, " ")+"))")
	}
	lines = append(lines,
		`(echo "__Q_tight__")`,
		"(check-sat-assuming (__old_ok (not __new_ok)))",
	)

	stdout, _, err := defaultZ3Pool.Query(strings.Join(lines, "\n"))
	if err != nil {
		return MemoryEvolutionReport{}, err
	}
	sec := splitSections(stdout)
	if meZ3SectionHasError(sec[""]) || meZ3SectionHasError(sec["__Q_relax__"]) || meZ3SectionHasError(sec["__Q_tight__"]) {
		return MemoryEvolutionReport{}, fmt.Errorf("z3 reported solver error during memory evolution check: %s", strings.TrimSpace(sec[""]+"\n"+sec["__Q_relax__"]+"\n"+sec["__Q_tight__"]))
	}
	relaxAns := firstWord(sec["__Q_relax__"])
	tightAns := firstWord(sec["__Q_tight__"])

	// Case 1: 等價無變更
	if relaxAns == "unsat" && tightAns == "unsat" {
		return MemoryEvolutionReport{
			Ok:                  true,
			Unit:                newUnit.name,
			Status:              MemEvoNoop,
			DomainSurvivalRatio: 1.0,
			Message:             "semantically equivalent to previous version",
		}, nil
	}

	// Case 2: 嚴格收緊
	if relaxAns == "unsat" && tightAns == "sat" {
		ratio := meEstimateDomainSurvivalRatio(oldUnit, newUnit)
		var warnings []string
		if ratio < 0.05 {
			warnings = append(warnings, "W_OVERCONSTRAINED_COLLAPSE")
		}
		return MemoryEvolutionReport{
			Ok:                  true,
			Unit:                newUnit.name,
			Status:              MemEvoTighten,
			DomainSurvivalRatio: ratio,
			Warnings:            warnings,
			Message:             fmt.Sprintf("strict tightening verified (domain survival ratio: %.4f)", ratio),
		}, nil
	}

	// Case 3: 語意放寬
	if relaxAns == "sat" {
		witness := map[string]any{}
		if len(varNames) > 0 {
			witness = meParseGetValueStructured(sec["__V_relax__"], newUnit.resolved, leafBySym)
		}
		illegal := !humanAuthorized || (newUnit.isMemory && newUnit.evolution != "relax")
		if illegal {
			reason := "human authorization is required to relax constraints"
			if newUnit.isMemory && newUnit.evolution != "relax" {
				reason = fmt.Sprintf("memory %s has evolution=%q (must be \"relax\" with human authorization)", newUnit.name, newUnit.evolution)
			}
			return MemoryEvolutionReport{
				Ok:                false,
				Unit:              newUnit.name,
				Status:            MemEvoRelax,
				RelaxationWitness: witness,
				ErrorCode:         "E_MEMORY_ILLEGAL_RELAXATION",
				Message:           reason,
			}, nil
		}
		return MemoryEvolutionReport{
			Ok:                true,
			Unit:              newUnit.name,
			Status:            MemEvoRelax,
			RelaxationWitness: witness,
			Message:           "controlled relaxation authorized",
		}, nil
	}

	return MemoryEvolutionReport{}, fmt.Errorf("z3 evolution check inconclusive: relax=%q tight=%q", relaxAns, tightAns)
}

func meSmtRules(version string, u meUnitSpec, env *meSmtEnv) ([]string, error) {
	rules := make([]string, len(u.clauses))
	for i, c := range u.clauses {
		exprSmt, err := meSmtClause(c.Expr, env)
		if err != nil {
			return nil, fmt.Errorf("E_MEMORY_SMT_UNSUPPORTED: %s clause %q in %s cannot be formally encoded for Z3: %w", version, c.Code, u.name, err)
		}
		rules[i] = exprSmt
	}
	return rules, nil
}

// meOldRules 編碼舊版的條件。舊版讀得懂的輸入，結果和直譯器相同；小數位數比舊版多的輸入，
// 看同一段文字用兩版中較多的位數算出什麼，這樣只加位數不算放寬，同時提高上限就算。
// readable 是輸入在舊版範圍內、小數位數也沒有超過舊版的條件，domain 只有範圍。
func meOldRules(u meUnitSpec, commonScales map[string]int, domain, readable []string) ([]string, error) {
	rules, err := meSmtRules("old", u, newMeSmtEnv(commonScales))
	if err != nil {
		return nil, err
	}
	env := newMeSmtEnv(commonScales)
	env.finerInputs = true
	finer, err := meSmtRules("old", u, env)
	if err != nil {
		finer = []string{"false"} // 用新的位數算不出來就當成舊版不收，不會漏掉放寬
	}
	if slices.Equal(rules, finer) {
		return rules, nil
	}
	known := make(map[string]bool, len(domain))
	for _, cond := range domain {
		known[cond] = true
	}
	readable = slices.DeleteFunc(readable, func(cond string) bool { return known[cond] })
	return []string{fmt.Sprintf("(ite %s %s %s)", meAndExpr(readable), meAndExpr(rules), meAndExpr(finer))}, nil
}

// meZ3OptimizeLeaf 使用確定性二分搜尋在 Z3 互動模式下求單一有界整數葉變數的精確最大或最小值。
// 範圍可以比 int64 的一半還寬，所以距離用 uint64 計算，否則會溢位而一直找不完。
// Z3 有一次答不出來就回傳 false：那不等於無解，當成無解往下找會得到錯的邊界，而且每一次都要用完步數上限。
func meZ3OptimizeLeaf(baseLines []string, leafName string, lo, hi int64, maximize bool) (int64, bool) {
	if lo > hi {
		return 0, false
	}
	best := lo
	if !maximize {
		best = hi
	}
	found := false

	// 輔助查詢函數；known 是 false 表示 Z3 答不出來
	probe := func(cond string) (val int64, sat, known bool) {
		script := strings.Join(baseLines, "\n") + "\n(assert " + cond + ")\n(echo \"__Q__\")\n(check-sat)\n(echo \"__V__\")\n(get-value (" + leafName + "))\n"
		out, _, err := defaultZ3Pool.Query(script)
		if err != nil {
			return 0, false, false
		}
		sec := splitSections(out)
		if ans := firstWord(sec["__Q__"]); ans != "sat" {
			return 0, false, ans == "unsat"
		}
		vBlock := sec["__V__"]
		idx := strings.IndexByte(vBlock, '(')
		if idx < 0 {
			return 0, false, false
		}
		sx, ok := parseSmtSx(vBlock[idx:])
		if !ok || !sx.isLst || len(sx.items) == 0 {
			return 0, false, false
		}
		pair := sx.items[0]
		if !pair.isLst || len(pair.items) != 2 {
			return 0, false, false
		}
		raw := smtValToGo(pair.items[1], RType{Kind: TyInt})
		if n, ok := raw.(int64); ok {
			return n, true, true
		}
		return 0, false, false
	}

	// 大部分欄位沒有被規則縮小，先試型別的邊界，通常一次就有答案
	atEdge := fmt.Sprintf("(= %s %s)", leafName, smtInt(lo))
	if maximize {
		atEdge = fmt.Sprintf("(= %s %s)", leafName, smtInt(hi))
	}
	if val, sat, known := probe(atEdge); sat || !known {
		return val, sat
	}

	// 先抓任意可行解縮小搜尋區間
	initVal, okInit, _ := probe("true")
	if !okInit {
		return 0, false
	}
	found = true
	best = initVal
	if maximize {
		if initVal > lo {
			lo = initVal
		}
		for lo < hi {
			mid := hi - int64(uint64(hi-lo)/2)
			val, sat, known := probe(fmt.Sprintf("(>= %s %s)", leafName, smtInt(mid)))
			if !known {
				return 0, false
			}
			if sat {
				if val < mid {
					val = mid
				}
				best = val
				lo = val
			} else {
				hi = mid - 1
			}
		}
	} else {
		if initVal < hi {
			hi = initVal
		}
		for lo < hi {
			mid := lo + int64(uint64(hi-lo)/2)
			val, sat, known := probe(fmt.Sprintf("(<= %s %s)", leafName, smtInt(mid)))
			if !known {
				return 0, false
			}
			if sat {
				if val > mid {
					val = mid
				}
				best = val
				hi = val
			} else {
				lo = mid + 1
			}
		}
	}
	return best, found
}

// meBuildUnitBaseLines 建構單元之無碰撞 Z3 基礎宣告與所有可 SMT 化子句斷言（R1）。
func meBuildUnitBaseLines(u meUnitSpec) ([]string, []meLeafVar) {
	declMap := map[string]string{}
	var domConds []string
	var leaves []meLeafVar
	for _, f := range u.resolved {
		_ = meCollectDeclsAndDomain(structuredUserKey(f.Name), f.Ty, nil, false, declMap, &domConds, &leaves)
	}
	declNames := make([]string, 0, len(declMap))
	for k := range declMap {
		declNames = append(declNames, k)
	}
	slices.Sort(declNames)
	lines := []string{"(set-logic ALL)"}
	for _, k := range declNames {
		lines = append(lines, meSmtDeclLine(k, declMap[k]))
	}
	for _, cond := range domConds {
		lines = append(lines, "(assert "+cond+")")
	}
	for _, c := range u.clauses {
		if exprSmt, err := meSmtClause(c.Expr, newMeSmtEnv(nil)); err == nil {
			lines = append(lines, "(assert "+exprSmt+")")
		}
	}
	return lines, leaves
}

// meLeafRange 回傳數值或日期欄位在 [lo, hi] 裡能填的最小與最大值。
func meLeafRange(lines []string, lf meLeafVar, lo, hi int64) (least, most int64, ok bool) {
	if least, ok = meZ3OptimizeLeaf(lines, lf.smtSym, lo, hi, false); ok {
		most, ok = meZ3OptimizeLeaf(lines, lf.smtSym, lo, hi, true)
	}
	return least, most, ok
}

// meLeafChoices 列出選項或是非欄位每一個值的條件。
func meLeafChoices(lf meLeafVar) []string {
	if lf.ty.Kind == TyBool {
		return []string{lf.smtSym, "(not " + lf.smtSym + ")"}
	}
	conds := make([]string, len(lf.ty.Values))
	for i, v := range lf.ty.Values {
		conds[i] = fmt.Sprintf("(= %s %s)", lf.smtSym, smtStr(v))
	}
	return conds
}

// meShortestLists 把每一個清單固定成型別允許的最短長度。
func meShortestLists(leaves []meLeafVar) []string {
	var lines []string
	for _, lf := range leaves {
		if strings.HasPrefix(lf.key, structuredLenKey("")) && !lf.isArray {
			lines = append(lines, fmt.Sprintf("(assert (= %s %s))", lf.smtSym, smtInt(lf.ty.Min)))
		}
	}
	return lines
}

type meNumBound struct {
	name   string
	oldMin int64
	oldMax int64
	newMin int64
	newMax int64
}

func meConvertSampleEnvScale(val any, oldTy, newTy RType) any {
	if oldTy.Kind == newTy.Kind && (oldTy.Kind != TyDecimal || oldTy.Scale == newTy.Scale) {
		if oldTy.Kind == TyRecord {
			m, ok := val.(map[string]any)
			if !ok {
				return val
			}
			newFields := make(map[string]RType, len(newTy.Fields))
			for _, nf := range newTy.Fields {
				newFields[nf.Name] = nf.Ty
			}
			out := make(map[string]any, len(m))
			for _, of := range oldTy.Fields {
				if nft, exists := newFields[of.Name]; exists {
					out[of.Name] = meConvertSampleEnvScale(m[of.Name], of.Ty, nft)
				} else {
					out[of.Name] = m[of.Name]
				}
			}
			return out
		}
		return val
	}
	if meIsNumericKind(oldTy.Kind) && meIsNumericKind(newTy.Kind) {
		n, ok := val.(int64)
		if !ok {
			return val
		}
		s1 := meTypeScale(oldTy)
		s2 := meTypeScale(newTy)
		if s2 > s1 {
			return n * pow10(s2-s1)
		}
		if s1 > s2 {
			return n / pow10(s1-s2)
		}
		return n
	}
	return val
}

// 估算存活率時日期通常只看 2000 到 2099 年：用一萬年當分母，任何正常的期限都會被說成收緊過度。
// 只影響存活率，放寬或收緊的判定不使用這兩個值。
var meRatioDayMin, meRatioDayMax = IsoToDay("2000-01-01"), IsoToDay("2099-12-31")

// meDateWindow 決定估算時看哪一段日期。規則沒有限制的那一端只算到 2000 或 2099 年；
// 規則寫到更早或更晚的日期時，範圍往外延伸，並多留一百年，收緊一天才不會看起來像全部消失。
func meDateWindow(ranges ...[2]int64) (lo, hi int64) {
	const century = 36525
	lo, hi = meRatioDayMin, meRatioDayMax
	include := func(day, unlimited int64) {
		if day == unlimited {
			return
		}
		if day < meRatioDayMin {
			lo = min(lo, max(dayMin, day-century))
		}
		if day > meRatioDayMax {
			hi = max(hi, min(dayMax, day+century))
		}
	}
	for _, r := range ranges {
		include(r[0], dayMin)
		include(r[1], dayMax)
	}
	return lo, hi
}

// meEstimateDomainSurvivalRatio 透過「Z3 緊界二分探測 + 確定性有界抽樣」估算新版本相對於舊版本的合法輸入空間存活率。
func meEstimateDomainSurvivalRatio(oldUnit, newUnit meUnitSpec) float64 {
	oldLines, oldLeaves := meBuildUnitBaseLines(oldUnit)
	newLines, newLeaves := meBuildUnitBaseLines(newUnit)

	newLeafMap := make(map[string]meLeafVar, len(newLeaves))
	for _, lf := range newLeaves {
		newLeafMap[lf.key] = lf
	}

	var probed []meNumBound
	boxRatio := 1.0

	// 表格可能有幾百格，每一格都要問 Z3 好幾次，所以數值格最多看 8 格，選項和是非格最多看 32 格。
	// 有清單時先用較少的步數問整張表格，答不出來就把清單固定成最短再問，後面的格子也這樣問：
	// 清單越長條件越多，最短時能填的範圍通常就是答案。這樣還答不出來的格子不算進存活率，有 3 格就不再問。
	const maxNumbers, maxChoices, maxMisses = 8, 32, 3
	oldAsk, newAsk := oldLines, newLines
	oldShort, newShort := meShortestLists(oldLeaves), meShortestLists(newLeaves)
	wholeTable := len(oldShort)+len(newShort) > 0
	if wholeTable {
		limit := []string{fmt.Sprintf("(set-option :rlimit %d)", DefaultZ3Rlimit/5)}
		oldAsk, newAsk = append(limit, oldLines...), append(limit, newLines...)
	}
	probedCount, choiceCount, misses := 0, 0, 0
	measure := func(ask func() bool) bool {
		if misses >= maxMisses {
			return false
		}
		if ask() {
			return true
		}
		if wholeTable {
			wholeTable = false
			oldAsk, newAsk = append(oldLines, oldShort...), append(newLines, newShort...)
			if ask() {
				return true
			}
		}
		misses++
		return false
	}

	// 1. 針對數值／日期葉變數以 Z3 二分搜尋求精確緊界 [min, max]
	for _, olf := range oldLeaves {
		if olf.isArray {
			continue
		}
		if probedCount >= maxNumbers {
			break
		}
		nlf, exists := newLeafMap[olf.key]
		if !exists {
			continue
		}
		switch olf.ty.Kind {
		case TyInt, TyDecimal, TyDate:
			oLo, oHi := olf.ty.Min, olf.ty.Max
			nLo, nHi := nlf.ty.Min, nlf.ty.Max
			if olf.ty.Kind == TyDate {
				oLo, oHi = dayMin, dayMax
				nLo, nHi = dayMin, dayMax
			}
			var oldMin, oldMax, newMin, newMax int64
			ok := measure(func() (ok bool) {
				if oldMin, oldMax, ok = meLeafRange(oldAsk, olf, oLo, oHi); ok {
					newMin, newMax, ok = meLeafRange(newAsk, nlf, nLo, nHi)
				}
				return ok
			})
			if olf.ty.Kind == TyDate {
				lo, hi := meDateWindow([2]int64{oldMin, oldMax}, [2]int64{newMin, newMax})
				oldMin, oldMax = max(oldMin, lo), min(oldMax, hi)
				newMin, newMax = max(newMin, lo), min(newMax, hi)
			}
			if ok && oldMax >= oldMin && newMax >= newMin {
				probed = append(probed, meNumBound{
					name: olf.key, oldMin: oldMin, oldMax: oldMax, newMin: newMin, newMax: newMax,
				})
				oldSpan := float64(uint64(oldMax-oldMin)) + 1.0
				newSpan := float64(uint64(newMax-newMin)) + 1.0
				// 若數值精度改變（如 decimal 2 -> 4 或 int -> decimal），換算至真實尺度比較區間長度
				if meIsNumericKind(olf.ty.Kind) && meIsNumericKind(nlf.ty.Kind) {
					s1 := meTypeScale(olf.ty)
					s2 := meTypeScale(nlf.ty)
					if s1 != s2 {
						oldSpan = float64(uint64(oldMax-oldMin))/float64(pow10(s1)) + 1.0/float64(pow10(max(s1, s2)))
						newSpan = float64(uint64(newMax-newMin))/float64(pow10(s2)) + 1.0/float64(pow10(max(s1, s2)))
					}
				}
				if oldSpan > 0 {
					r := newSpan / oldSpan
					if r > 1.0 {
						r = 1.0
					}
					boxRatio *= r
				}
				probedCount++
			}
		case TyEnum, TyBool:
			if choiceCount >= maxChoices {
				continue
			}
			var oldFeas, newFeas int
			if measure(func() (ok bool) {
				if oldFeas, ok = meCountFeasible(oldAsk, meLeafChoices(olf)); ok {
					newFeas, ok = meCountFeasible(newAsk, meLeafChoices(nlf))
				}
				return ok
			}) {
				boxRatio *= min(1, float64(newFeas)/float64(oldFeas))
				choiceCount++
			}
		}
	}

	// 1b. 對新版新增的輸入欄位，以宣告值域為分母、新版 Z3 緊界為分子計入 boxRatio（避免漏算或假 0 崩塌）
	oldLeafSet := make(map[string]bool, len(oldLeaves))
	for _, olf := range oldLeaves {
		oldLeafSet[olf.key] = true
	}
	for _, nlf := range newLeaves {
		if oldLeafSet[nlf.key] || nlf.isArray {
			continue
		}
		if probedCount >= maxNumbers {
			break
		}
		switch nlf.ty.Kind {
		case TyInt, TyDecimal, TyDate:
			nLo, nHi := nlf.ty.Min, nlf.ty.Max
			if nlf.ty.Kind == TyDate {
				nLo, nHi = dayMin, dayMax
			}
			var newMin, newMax int64
			ok := measure(func() (ok bool) {
				newMin, newMax, ok = meLeafRange(newAsk, nlf, nLo, nHi)
				return ok
			})
			if nlf.ty.Kind == TyDate {
				nLo, nHi = meDateWindow([2]int64{newMin, newMax})
				newMin, newMax = max(newMin, nLo), min(newMax, nHi)
			}
			if ok && nHi >= nLo && newMax >= newMin {
				// 對新欄位在抽樣盒使用完整宣告區間 [nLo, nHi]，以真實反映新約束篩除比例
				probed = append(probed, meNumBound{
					name: nlf.key, oldMin: nLo, oldMax: nHi, newMin: newMin, newMax: newMax,
				})
				fullSpan := float64(uint64(nHi-nLo)) + 1.0
				newSpan := float64(uint64(newMax-newMin)) + 1.0
				if fullSpan > 0 {
					r := newSpan / fullSpan
					if r > 1.0 {
						r = 1.0
					}
					boxRatio *= r
				}
				probedCount++
			}
		case TyEnum, TyBool:
			if choiceCount >= maxChoices {
				continue
			}
			choices, newFeas := meLeafChoices(nlf), 0
			if measure(func() (ok bool) {
				newFeas, ok = meCountFeasible(newAsk, choices)
				return ok
			}) {
				boxRatio *= float64(newFeas) / float64(len(choices))
				choiceCount++
			}
		}
	}

	// 2. 在舊版緊界包圍盒內執行確定性抽樣，捕捉對角線或耦合約束崩塌（例如 x = y）
	boundByName := make(map[string]meNumBound, len(probed))
	for _, pb := range probed {
		boundByName[pb.name] = pb
	}

	oldFieldSet := make(map[string]RType, len(oldUnit.resolved))
	for _, f := range oldUnit.resolved {
		oldFieldSet[f.Name] = f.Ty
	}
	newFieldMap := make(map[string]RType, len(newUnit.resolved))
	var newOnlyFields []ResolvedField
	for _, f := range newUnit.resolved {
		newFieldMap[f.Name] = f.Ty
		if _, hasOld := oldFieldSet[f.Name]; !hasOld {
			newOnlyFields = append(newOnlyFields, f)
		}
	}

	const sampleCount = 256
	seed := uint64(0xA1A4601E5EED1234)
	nextRand := func() uint64 {
		// 確定性 SplitMix64
		seed += 0x9e3779b97f4a7c15
		z := seed
		z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9
		z = (z ^ (z >> 27)) * 0x94d049bb133111eb
		return z ^ (z >> 31)
	}

	oldSat := 0
	bothSat := 0
	// 若只有單一數值變數（且無新增欄位），採用均勻格點覆蓋整個 [oldMin, oldMax]
	singleNumeric := len(oldUnit.resolved) == 1 && len(newOnlyFields) == 0 && len(probed) == 1
	for i := 0; i < sampleCount; i++ {
		oldEnv := make(map[string]any, len(oldUnit.resolved)+len(newOnlyFields))
		newEnv := make(map[string]any, len(oldUnit.resolved)+len(newOnlyFields))
		for _, f := range oldUnit.resolved {
			var v any
			if singleNumeric {
				pb := probed[0]
				// 第 i 個格點，乘積用 128 位元算
				hi, lo := bits.Mul64(uint64(pb.oldMax-pb.oldMin), uint64(i))
				step, _ := bits.Div64(hi, lo, sampleCount-1)
				v = meScalarFromInt(f.Ty, pb.oldMin+int64(step))
			} else {
				v = meSampleFieldVal(structuredUserKey(f.Name), f.Ty, boundByName, nextRand)
			}
			oldEnv[f.Name] = v
			if nft, hasNew := newFieldMap[f.Name]; hasNew {
				newEnv[f.Name] = meConvertSampleEnvScale(v, f.Ty, nft)
			} else {
				newEnv[f.Name] = v
			}
		}
		for _, nf := range newOnlyFields {
			nv := meSampleFieldVal(structuredUserKey(nf.Name), nf.Ty, boundByName, nextRand)
			oldEnv[nf.Name] = nv
			newEnv[nf.Name] = nv
		}
		if meEvalAllClauses(oldUnit, oldEnv) {
			oldSat++
			if meEvalAllClauses(newUnit, newEnv) {
				bothSat++
			}
		}
	}

	ratio := boxRatio
	if oldSat >= 16 {
		sampleRatio := float64(bothSat) / float64(oldSat)
		if sampleRatio < ratio {
			ratio = sampleRatio
		}
	}
	if ratio < 0 {
		ratio = 0
	}
	if ratio > 1 {
		ratio = 1
	}
	return math.Round(ratio*10000) / 10000
}

// meCountFeasible 數一數有幾個條件還能成立。Z3 有一個答不出來就回傳 false；兩版規則都有解，
// 所以一個都不成立時也回傳 false，那表示清單固定成最短後已經無解，不能拿來估算。
func meCountFeasible(baseLines, conds []string) (int, bool) {
	lines := slices.Clone(baseLines)
	for i, cond := range conds {
		lines = append(lines, fmt.Sprintf(`(echo "__E_%d__")`, i), "(push 1)", "(assert "+cond+")", "(check-sat)", "(pop 1)")
	}
	out, _, err := defaultZ3Pool.Query(strings.Join(lines, "\n"))
	if err != nil {
		return 0, false
	}
	sec := splitSections(out)
	cnt := 0
	for i := range conds {
		switch firstWord(sec[fmt.Sprintf("__E_%d__", i)]) {
		case "sat":
			cnt++
		case "unsat":
		default:
			return 0, false
		}
	}
	return cnt, cnt > 0
}

func meScalarFromInt(ty RType, v int64) any {
	if ty.Kind == TyDate {
		return DayToIso(v)
	}
	return v
}

func meSampleFieldVal(prefix string, ty RType, bounds map[string]meNumBound, nextRand func() uint64) any {
	pickRange := func(lo, hi int64) int64 {
		if lo >= hi {
			return lo
		}
		span := uint64(hi - lo)
		if span == math.MaxUint64 {
			return lo
		}
		return lo + int64(nextRand()%(span+1))
	}
	switch ty.Kind {
	case TyInt, TyDecimal:
		lo, hi := ty.Min, ty.Max
		if b, ok := bounds[prefix]; ok {
			lo, hi = b.oldMin, b.oldMax
		}
		return pickRange(lo, hi)
	case TyDate:
		lo, hi := meRatioDayMin, meRatioDayMax
		if b, ok := bounds[prefix]; ok {
			lo, hi = b.oldMin, b.oldMax
		}
		return DayToIso(pickRange(lo, hi))
	case TyBool:
		return nextRand()%2 == 1
	case TyEnum:
		if len(ty.Values) == 0 {
			return ""
		}
		return ty.Values[nextRand()%uint64(len(ty.Values))]
	case TyStr:
		ln := pickRange(ty.Min, min(ty.Max, ty.Min+16))
		if ln < 0 {
			ln = 0
		}
		return strings.Repeat("a", int(ln))
	case TyOpinion:
		b := pickRange(0, OpinionScale)
		d := pickRange(0, OpinionScale-b)
		u := OpinionScale - b - d
		a := pickRange(0, OpinionScale)
		return OpinionVal{B: b, D: d, U: u, A: a}
	case TyRecord:
		m := make(map[string]any, len(ty.Fields))
		for _, f := range ty.Fields {
			m[f.Name] = meSampleFieldVal(structuredFieldKey(prefix, f.Name), f.Ty, bounds, nextRand)
		}
		return m
	case TyVec:
		ln := pickRange(ty.Min, min(ty.Max, 4))
		arr := make([]any, ln)
		if ty.Elem != nil {
			for i := range arr {
				arr[i] = meSampleFieldVal(prefix, *ty.Elem, bounds, nextRand)
			}
		}
		return arr
	}
	return int64(0)
}

func meEvalAllClauses(u meUnitSpec, env map[string]any) bool {
	// 先確認輸入值域是否滿足 u.resolved
	for _, f := range u.resolved {
		v, ok := env[f.Name]
		if !ok {
			return false
		}
		if !meSampleValInRType(v, f.Ty) {
			return false
		}
	}
	for _, c := range u.clauses {
		val, ok := meEvalExpr(c.Expr, env)
		if !ok {
			return false
		}
		b, isBool := val.(bool)
		if !isBool || !b {
			return false
		}
	}
	return true
}

func meSampleValInRType(v any, ty RType) bool {
	switch ty.Kind {
	case TyInt, TyDecimal:
		n, ok := v.(int64)
		return ok && n >= ty.Min && n <= ty.Max
	case TyDate:
		s, ok := v.(string)
		if !ok || !reIsoDate.MatchString(s) {
			return false
		}
		d := IsoToDay(s)
		return d >= dayMin && d <= dayMax
	case TyBool:
		_, ok := v.(bool)
		return ok
	case TyEnum:
		s, ok := v.(string)
		return ok && slices.Contains(ty.Values, s)
	case TyStr:
		s, ok := v.(string)
		if !ok {
			return false
		}
		ln := int64(utf8.RuneCountInString(s))
		return ln >= ty.Min && ln <= ty.Max
	case TyOpinion:
		ov, ok := v.(OpinionVal)
		return ok && ov.Valid()
	case TyRecord:
		m, ok := v.(map[string]any)
		if !ok {
			return false
		}
		for _, f := range ty.Fields {
			fv, exists := m[f.Name]
			if !exists || !meSampleValInRType(fv, f.Ty) {
				return false
			}
		}
		return true
	case TyVec:
		arr, ok := v.([]any)
		if !ok {
			return false
		}
		ln := int64(len(arr))
		return ln >= ty.Min && ln <= ty.Max
	}
	return true
}

// meEvalExpr 以純 Go 確定性直譯 AST 運算式（數值／定點 decimal 皆以 scaled int64 運算，與 Z3 100% 一致）。
func meEvalExpr(e *Expr, env map[string]any) (any, bool) {
	if e == nil {
		return false, false
	}
	switch e.Kind {
	case ExprInt:
		return e.Int, true
	case ExprDec:
		if e.Ty != nil && e.Ty.Kind == TyDecimal {
			return e.Ty.Min, true
		}
		return int64(0), false
	case ExprStr:
		return e.Str, true
	case ExprBool:
		return e.Bool, true
	case ExprVar:
		v, ok := env[e.Name]
		return v, ok
	case ExprCall:
		switch e.Op {
		case "date":
			if len(e.Args) == 1 && e.Args[0].Kind == ExprStr {
				return e.Args[0].Str, true
			}
			return nil, false
		case "get":
			rec, ok := meEvalExpr(e.Args[0], env)
			if !ok {
				return nil, false
			}
			m, ok := rec.(map[string]any)
			if !ok {
				return nil, false
			}
			v, exists := m[e.Name]
			return v, exists
		case "record_lit":
			m := make(map[string]any, len(e.FieldNames))
			for i, fn := range e.FieldNames {
				v, ok := meEvalExpr(e.Args[i], env)
				if !ok {
					return nil, false
				}
				m[fn] = v
			}
			return m, true
		case "and":
			for _, a := range e.Args {
				v, ok := meEvalExpr(a, env)
				if !ok {
					return nil, false
				}
				b, ok := v.(bool)
				if !ok {
					return nil, false
				}
				if !b {
					return false, true
				}
			}
			return true, true
		case "or":
			for _, a := range e.Args {
				v, ok := meEvalExpr(a, env)
				if !ok {
					return nil, false
				}
				b, ok := v.(bool)
				if !ok {
					return nil, false
				}
				if b {
					return true, true
				}
			}
			return false, true
		case "not":
			v, ok := meEvalExpr(e.Args[0], env)
			if !ok {
				return nil, false
			}
			b, ok := v.(bool)
			if !ok {
				return nil, false
			}
			return !b, true
		case "implies":
			lv, ok1 := meEvalExpr(e.Args[0], env)
			if !ok1 {
				return nil, false
			}
			lb, ok1 := lv.(bool)
			if !ok1 {
				return nil, false
			}
			if !lb {
				return true, true
			}
			rv, ok2 := meEvalExpr(e.Args[1], env)
			if !ok2 {
				return nil, false
			}
			rb, ok2 := rv.(bool)
			return rb, ok2
		case "if":
			cv, ok := meEvalExpr(e.Args[0], env)
			if !ok {
				return nil, false
			}
			cb, ok := cv.(bool)
			if !ok {
				return nil, false
			}
			if cb {
				return meEvalExpr(e.Args[1], env)
			}
			return meEvalExpr(e.Args[2], env)
		case "=", "!=":
			lv, ok1 := meEvalExpr(e.Args[0], env)
			rv, ok2 := meEvalExpr(e.Args[1], env)
			if !ok1 || !ok2 {
				return nil, false
			}
			eq := meValEqual(lv, rv)
			if e.Op == "!=" {
				return !eq, true
			}
			return eq, true
		case "<", "<=", ">", ">=":
			lv, ok1 := meEvalExpr(e.Args[0], env)
			rv, ok2 := meEvalExpr(e.Args[1], env)
			if !ok1 || !ok2 {
				return nil, false
			}
			li, lok := meToOrdInt(lv, e.Args[0].Ty)
			ri, rok := meToOrdInt(rv, e.Args[1].Ty)
			if !lok || !rok {
				return nil, false
			}
			switch e.Op {
			case "<":
				return li < ri, true
			case "<=":
				return li <= ri, true
			case ">":
				return li > ri, true
			case ">=":
				return li >= ri, true
			}
		case "let":
			vv, ok := meEvalExpr(e.Args[0], env)
			if !ok {
				return nil, false
			}
			sub := make(map[string]any, len(env)+1)
			for k, v := range env {
				sub[k] = v
			}
			sub[e.Name] = vv
			return meEvalExpr(e.Args[1], sub)
		case "+":
			var acc int64
			for _, arg := range e.Args {
				v, ok := meEvalExpr(arg, env)
				if !ok {
					return nil, false
				}
				n, nok := v.(int64)
				if !nok {
					return nil, false
				}
				s, err := checkedAddInt64(acc, n)
				if err != nil {
					return nil, false
				}
				acc = s
			}
			return acc, true
		case "-":
			lv, ok1 := meEvalExpr(e.Args[0], env)
			rv, ok2 := meEvalExpr(e.Args[1], env)
			if !ok1 || !ok2 {
				return nil, false
			}
			li, lok := lv.(int64)
			ri, rok := rv.(int64)
			if !lok || !rok {
				return nil, false
			}
			d, err := checkedSubInt64(li, ri)
			if err != nil {
				return nil, false
			}
			return d, true
		case "mul_bounded":
			lv, ok1 := meEvalExpr(e.Args[0], env)
			rv, ok2 := meEvalExpr(e.Args[1], env)
			if !ok1 || !ok2 {
				return nil, false
			}
			li, lok := lv.(int64)
			ri, rok := rv.(int64)
			if !lok || !rok {
				return nil, false
			}
			p, err := checkedMulInt64(li, ri)
			if err != nil {
				return nil, false
			}
			return p, true
		case "min", "max":
			lv, ok1 := meEvalExpr(e.Args[0], env)
			rv, ok2 := meEvalExpr(e.Args[1], env)
			if !ok1 || !ok2 {
				return nil, false
			}
			li, lok := lv.(int64)
			ri, rok := rv.(int64)
			if !lok || !rok {
				return nil, false
			}
			if e.Op == "min" {
				return min(li, ri), true
			}
			return max(li, ri), true
		case "abs":
			v, ok := meEvalExpr(e.Args[0], env)
			if !ok {
				return nil, false
			}
			n, ok := v.(int64)
			if !ok {
				return nil, false
			}
			if n < 0 {
				return -n, true
			}
			return n, true
		case "scale_mul":
			v, ok := meEvalExpr(e.Args[0], env)
			if !ok {
				return nil, false
			}
			n, ok := v.(int64)
			if !ok {
				return nil, false
			}
			return ScaleMulExact(n, e.Args[1].Int, e.Args[2].Int, e.RoundMode), true
		case "len":
			v, ok := meEvalExpr(e.Args[0], env)
			if !ok {
				return nil, false
			}
			if s, isStr := v.(string); isStr {
				return int64(utf8.RuneCountInString(s)), true
			}
			if arr, isArr := v.([]any); isArr {
				return int64(len(arr)), true
			}
			return nil, false
		case "trim":
			v, ok := meEvalExpr(e.Args[0], env)
			if !ok {
				return nil, false
			}
			s, ok := v.(string)
			return strings.TrimSpace(s), ok
		case "upper":
			v, ok := meEvalExpr(e.Args[0], env)
			if !ok {
				return nil, false
			}
			s, ok := v.(string)
			return strings.ToUpper(s), ok
		case "lower":
			v, ok := meEvalExpr(e.Args[0], env)
			if !ok {
				return nil, false
			}
			s, ok := v.(string)
			return strings.ToLower(s), ok
		case "date_diff":
			lv, ok1 := meEvalExpr(e.Args[0], env)
			rv, ok2 := meEvalExpr(e.Args[1], env)
			if !ok1 || !ok2 {
				return nil, false
			}
			ls, lok := lv.(string)
			rs, rok := rv.(string)
			if !lok || !rok {
				return nil, false
			}
			return IsoToDay(ls) - IsoToDay(rs), true
		case "in":
			target, ok := meEvalExpr(e.Args[0], env)
			if !ok {
				return nil, false
			}
			for _, cand := range e.Args[1:] {
				cv, okC := meEvalExpr(cand, env)
				if !okC {
					return nil, false
				}
				if meValEqual(target, cv) {
					return true, true
				}
			}
			return false, true
		case "opinion":
			b, ok0 := meEvalExpr(e.Args[0], env)
			d, ok1 := meEvalExpr(e.Args[1], env)
			u, ok2 := meEvalExpr(e.Args[2], env)
			a, ok3 := meEvalExpr(e.Args[3], env)
			if !ok0 || !ok1 || !ok2 || !ok3 {
				return nil, false
			}
			return OpinionVal{B: b.(int64), D: d.(int64), U: u.(int64), A: a.(int64)}, true
		case "belief", "disbelief", "uncertainty", "expected_prob":
			v, ok := meEvalExpr(e.Args[0], env)
			if !ok {
				return nil, false
			}
			ov, ok := v.(OpinionVal)
			if !ok {
				return nil, false
			}
			switch e.Op {
			case "belief":
				return ov.B, true
			case "disbelief":
				return ov.D, true
			case "uncertainty":
				return ov.U, true
			case "expected_prob":
				return ov.ExpectedProb(), true
			}
		case "decay":
			v, ok := meEvalExpr(e.Args[0], env)
			if !ok {
				return nil, false
			}
			ov, ok := v.(OpinionVal)
			if !ok {
				return nil, false
			}
			return OpinionDecay(ov, e.Args[1].Int), true
		case "consensus":
			v1, ok1 := meEvalExpr(e.Args[0], env)
			v2, ok2 := meEvalExpr(e.Args[1], env)
			if !ok1 || !ok2 {
				return nil, false
			}
			o1, ok1 := v1.(OpinionVal)
			o2, ok2 := v2.(OpinionVal)
			if !ok1 || !ok2 {
				return nil, false
			}
			res, err := OpinionConsensus(o1, o2)
			if err != nil {
				return nil, false
			}
			return res, true
		case "promote_quorum", "promote_verified":
			return meEvalExpr(e.Args[0], env)
		}
	}
	return nil, false
}

func meValEqual(a, b any) bool {
	switch av := a.(type) {
	case int64:
		bv, ok := b.(int64)
		return ok && av == bv
	case string:
		bv, ok := b.(string)
		return ok && av == bv
	case bool:
		bv, ok := b.(bool)
		return ok && av == bv
	case OpinionVal:
		bv, ok := b.(OpinionVal)
		return ok && av.B == bv.B && av.D == bv.D && av.U == bv.U && av.A == bv.A
	default:
		return fmt.Sprintf("%v", a) == fmt.Sprintf("%v", b)
	}
}

func meToOrdInt(v any, ty *RType) (int64, bool) {
	if n, ok := v.(int64); ok {
		return n, true
	}
	if s, ok := v.(string); ok {
		if (ty != nil && ty.Kind == TyDate) || reIsoDate.MatchString(s) {
			return IsoToDay(s), true
		}
	}
	return 0, false
}

// ---------- 型別交集與雙分支記憶半格合併 ----------

func meFormatScaledDecimal(val int64, scale int) string {
	neg := val < 0
	absV := val
	if neg {
		absV = -val
	}
	p := pow10(scale)
	intPart := absV / p
	fracPart := absV % p
	s := fmt.Sprintf("%d.%0*d", intPart, scale, fracPart)
	if neg {
		return "-" + s
	}
	return s
}

func meIntersectRType(a, b RType) (RType, bool) {
	if a.Kind != b.Kind {
		return RType{}, false
	}
	out := a
	out.Epistemic = EpistemicJoin(a.Epistemic, b.Epistemic)
	out.ExplicitEpistemic = a.ExplicitEpistemic || b.ExplicitEpistemic
	switch a.Kind {
	case TyInt:
		out.Min = max(a.Min, b.Min)
		out.Max = min(a.Max, b.Max)
		return out, out.Min <= out.Max
	case TyDecimal:
		if a.Scale != b.Scale {
			return RType{}, false
		}
		out.Min = max(a.Min, b.Min)
		out.Max = min(a.Max, b.Max)
		return out, out.Min <= out.Max
	case TyStr:
		out.Min = max(a.Min, b.Min)
		out.Max = min(a.Max, b.Max)
		return out, out.Min <= out.Max
	case TyBool, TyDate, TyOpinion:
		return out, true
	case TyEnum:
		setB := make(map[string]bool, len(b.Values))
		for _, v := range b.Values {
			setB[v] = true
		}
		var common []string
		for _, v := range a.Values {
			if setB[v] {
				common = append(common, v)
			}
		}
		if len(common) == 0 {
			return RType{}, false
		}
		out.Values = common
		return out, true
	case TyVec:
		out.Min = max(a.Min, b.Min)
		out.Max = min(a.Max, b.Max)
		if out.Min > out.Max || a.Elem == nil || b.Elem == nil {
			return RType{}, false
		}
		elem, ok := meIntersectRType(*a.Elem, *b.Elem)
		if !ok {
			return RType{}, false
		}
		out.Elem = &elem
		return out, true
	case TyRecord:
		bMap := make(map[string]RType, len(b.Fields))
		for _, f := range b.Fields {
			bMap[f.Name] = f.Ty
		}
		var merged []ResolvedField
		seen := map[string]bool{}
		for _, fa := range a.Fields {
			seen[fa.Name] = true
			if fb, ok := bMap[fa.Name]; ok {
				inter, okI := meIntersectRType(fa.Ty, fb)
				if !okI {
					return RType{}, false
				}
				merged = append(merged, ResolvedField{Name: fa.Name, Ty: inter})
			} else {
				merged = append(merged, fa)
			}
		}
		for _, fb := range b.Fields {
			if !seen[fb.Name] {
				merged = append(merged, fb)
			}
		}
		out.Fields = merged
		return out, true
	}
	return out, true
}

func meRTypeToTypeRef(ty RType) TypeRef {
	ref := TypeRef{Epistemic: ty.Epistemic, ExplicitEpistemic: ty.ExplicitEpistemic}
	switch ty.Kind {
	case TyInt:
		ref.Spec = TypeSpec{Kind: TyInt, Min: ty.Min, Max: ty.Max}
	case TyDecimal:
		ref.Spec = TypeSpec{
			Kind:   TyDecimal,
			MinRaw: meFormatScaledDecimal(ty.Min, ty.Scale),
			MaxRaw: meFormatScaledDecimal(ty.Max, ty.Scale),
			Scale:  ty.Scale,
		}
	case TyStr:
		ref.Spec = TypeSpec{Kind: TyStr, Min: ty.Min, Max: ty.Max}
	case TyBool:
		ref.Spec = TypeSpec{Kind: TyBool}
	case TyDate:
		ref.Spec = TypeSpec{Kind: TyDate}
	case TyOpinion:
		ref.Spec = TypeSpec{Kind: TyOpinion}
	case TyEnum:
		ref.Spec = TypeSpec{Kind: TyEnum, Values: slices.Clone(ty.Values)}
	case TyVec:
		var elem *TypeRef
		if ty.Elem != nil {
			e := meRTypeToTypeRef(*ty.Elem)
			elem = &e
		}
		ref.Spec = TypeSpec{Kind: TyVec, Min: ty.Min, Max: ty.Max, Elem: elem}
	case TyRecord:
		fields := make([]RecordFieldSpec, len(ty.Fields))
		for i, f := range ty.Fields {
			fields[i] = RecordFieldSpec{Name: f.Name, Type: meRTypeToTypeRef(f.Ty)}
		}
		ref.Spec = TypeSpec{Kind: TyRecord, Fields: fields}
	}
	return ref
}

func meRTypeIdentical(a, b RType) bool {
	if a.Kind != b.Kind || a.Min != b.Min || a.Max != b.Max || a.Scale != b.Scale ||
		a.Epistemic != b.Epistemic || a.ExplicitEpistemic != b.ExplicitEpistemic {
		return false
	}
	if !slices.Equal(a.Values, b.Values) {
		return false
	}
	if (a.Elem == nil) != (b.Elem == nil) {
		return false
	}
	if a.Elem != nil && !meRTypeIdentical(*a.Elem, *b.Elem) {
		return false
	}
	if len(a.Fields) != len(b.Fields) {
		return false
	}
	for i := range a.Fields {
		if a.Fields[i].Name != b.Fields[i].Name || !meRTypeIdentical(a.Fields[i].Ty, b.Fields[i].Ty) {
			return false
		}
	}
	return true
}

func meMergeInputs(a, b meUnitSpec) ([]InputDecl, []ResolvedField, []string) {
	declA := make(map[string]InputDecl, len(a.inputs))
	for _, in := range a.inputs {
		declA[in.Name] = in
	}
	declB := make(map[string]InputDecl, len(b.inputs))
	for _, in := range b.inputs {
		declB[in.Name] = in
	}
	resB := make(map[string]RType, len(b.resolved))
	for _, rf := range b.resolved {
		resB[rf.Name] = rf.Ty
	}

	var mergedDecls []InputDecl
	var mergedRes []ResolvedField
	var conflicts []string
	seen := map[string]bool{}

	for _, rfa := range a.resolved {
		seen[rfa.Name] = true
		if tyb, ok := resB[rfa.Name]; ok {
			inter, okI := meIntersectRType(rfa.Ty, tyb)
			if !okI {
				conflicts = append(conflicts, "domain_conflict:"+rfa.Name)
				continue
			}
			mergedRes = append(mergedRes, ResolvedField{Name: rfa.Name, Ty: inter})
			inDecl := InputDecl{
				Name:              rfa.Name,
				Type:              meRTypeToTypeRef(inter),
				Epistemic:         inter.Epistemic,
				ExplicitEpistemic: inter.ExplicitEpistemic,
			}
			// 僅在交集與雙側所有內部值域／欄位／列舉完全一致時才沿用具名 TypeRef，防止遺失具名 Record 收緊後的欄位界限
			if orig, has := declA[rfa.Name]; has && orig.Type.IsNamed && meRTypeIdentical(rfa.Ty, inter) && meRTypeIdentical(tyb, inter) {
				inDecl.Type = orig.Type
			}
			mergedDecls = append(mergedDecls, inDecl)
		} else {
			mergedRes = append(mergedRes, rfa)
			if orig, has := declA[rfa.Name]; has {
				mergedDecls = append(mergedDecls, orig)
			} else {
				mergedDecls = append(mergedDecls, InputDecl{Name: rfa.Name, Type: meRTypeToTypeRef(rfa.Ty)})
			}
		}
	}
	for _, rfb := range b.resolved {
		if seen[rfb.Name] {
			continue
		}
		mergedRes = append(mergedRes, rfb)
		if orig, has := declB[rfb.Name]; has {
			mergedDecls = append(mergedDecls, orig)
		} else {
			mergedDecls = append(mergedDecls, InputDecl{Name: rfb.Name, Type: meRTypeToTypeRef(rfb.Ty)})
		}
	}
	return mergedDecls, mergedRes, conflicts
}

// MergeMemoriesSemilattice 以半格語意交集 Φ_A ∧ Φ_B 合併雙分支記憶：
// 1) 聯集並去重不變量，對同欄位輸入型別取範圍／列舉交集
// 2) 以 Z3 驗證可滿足性，衝突時回報 Ok: false + ConflictUnsatCore
// 3) 可滿足時逐條偵測蘊含冗餘（subsumption），剪除被其餘不變量吸收的條件並回填 PrunedRedundant
// 4) 產出合併後的 .alang 與 .alir。
func MergeMemoriesSemilattice(branchASrc, branchBSrc, unitName string) (SemilatticeMergeReport, error) {
	return MergeMemoriesSemilatticeWithBaseDir(branchASrc, "", branchBSrc, "", unitName)
}

// MergeMemoriesSemilatticeWithBaseDir 與 MergeMemoriesSemilattice 相同，並支援對含 (import ...) 之分支傳入 baseDir。
func MergeMemoriesSemilatticeWithBaseDir(branchASrc, branchABaseDir, branchBSrc, branchBBaseDir, unitName string) (report SemilatticeMergeReport, err error) {
	defer catchSmtGiveUp(&err, "E_MEMORY_SMT_UNSUPPORTED: ")
	astA, err := meParseAndCheckWithBaseDir(branchASrc, branchABaseDir)
	if err != nil {
		return SemilatticeMergeReport{}, fmt.Errorf("branch A error: %w", err)
	}
	astB, err := meParseAndCheckWithBaseDir(branchBSrc, branchBBaseDir)
	if err != nil {
		return SemilatticeMergeReport{}, fmt.Errorf("branch B error: %w", err)
	}

	unitA, okA := meFindUnit(astA, unitName)
	if !okA {
		return SemilatticeMergeReport{}, fmt.Errorf("unit %q not found in branch A", unitName)
	}
	targetName := unitName
	if targetName == "" {
		targetName = unitA.name
	}
	unitB, okB := meFindUnit(astB, targetName)
	if !okB && unitName == "" {
		unitB, okB = meFindUnit(astB, "")
	}
	if !okB {
		return SemilatticeMergeReport{}, fmt.Errorf("unit %q not found in branch B", targetName)
	}

	if !defaultZ3Pool.Available() {
		return SemilatticeMergeReport{}, ErrZ3Unavailable
	}

	mergedInDecls, mergedResolved, domConflicts := meMergeInputs(unitA, unitB)
	if len(domConflicts) > 0 {
		return SemilatticeMergeReport{
			Ok:                false,
			Unit:              targetName,
			ConflictUnsatCore: domConflicts,
		}, nil
	}

	// 收集並去重完全相同的條件；若式子相同但錯誤碼不同，將後者視為冗餘剪除
	var combined []RequireClause
	var pruned []string
	seenExpr := map[string]string{} // sexpr -> first code
	addClauses := func(list []RequireClause) {
		for _, c := range list {
			sexpr := FormatExprSExpr(c.Expr)
			if prevCode, exists := seenExpr[sexpr]; exists {
				if prevCode != c.Code {
					pruned = append(pruned, c.Code)
				}
				continue
			}
			seenExpr[sexpr] = c.Code
			combined = append(combined, c)
		}
	}
	addClauses(unitA.clauses)
	addClauses(unitB.clauses)

	// 1. 以無碰撞結構化符號在 Z3 檢查 Φ_A ∧ Φ_B 可滿足性與最小衝突核心（R1）
	declMap := map[string]string{}
	var domConds []string
	for _, f := range mergedResolved {
		if err := meCollectDeclsAndDomain(structuredUserKey(f.Name), f.Ty, nil, false, declMap, &domConds, nil); err != nil {
			return SemilatticeMergeReport{}, err
		}
	}
	declNames := make([]string, 0, len(declMap))
	for k := range declMap {
		declNames = append(declNames, k)
	}
	slices.Sort(declNames)
	baseLines := []string{"(set-option :produce-unsat-cores true)", "(set-logic ALL)"}
	for _, k := range declNames {
		baseLines = append(baseLines, meSmtDeclLine(k, declMap[k]))
	}
	for _, cond := range domConds {
		baseLines = append(baseLines, "(assert "+cond+")")
	}

	type clauseSym struct {
		idx int
		sym string
	}
	var smtClauses []clauseSym
	bySym := map[string]string{}
	var allSyms []string
	for i, c := range combined {
		exprSmt, err := meSmtClause(c.Expr, newMeSmtEnv(nil))
		if err != nil {
			return SemilatticeMergeReport{}, fmt.Errorf("E_MEMORY_SMT_UNSUPPORTED: clause %q in %s cannot be formally encoded for Z3 merge: %w", c.Code, targetName, err)
		}
		sym := fmt.Sprintf("__m%d", i)
		smtClauses = append(smtClauses, clauseSym{idx: i, sym: sym})
		bySym[sym] = c.Code
		allSyms = append(allSyms, sym)
		baseLines = append(baseLines, "(declare-const "+sym+" Bool)", "(assert (= "+sym+" "+exprSmt+"))")
	}

	checkLines := slices.Clone(baseLines)
	assumeAll := "()"
	if len(allSyms) > 0 {
		assumeAll = "(" + strings.Join(allSyms, " ") + ")"
	}
	checkLines = append(checkLines, `(echo "__Q_sat__")`, "(check-sat-assuming "+assumeAll+")", `(echo "__C_sat__")`, "(get-unsat-core)")

	// 同時在同一次 Z3 呼叫中初篩每條子句是否可能被其餘子句吸收
	for _, cs := range smtClauses {
		assump := make([]string, len(allSyms))
		for j, s := range allSyms {
			if s == cs.sym {
				assump[j] = "(not " + s + ")"
			} else {
				assump[j] = s
			}
		}
		checkLines = append(checkLines, fmt.Sprintf(`(echo "__Q_sub_%d__")`, cs.idx), "(check-sat-assuming ("+strings.Join(assump, " ")+"))")
	}

	stdout, _, err := defaultZ3Pool.Query(strings.Join(checkLines, "\n"))
	if err != nil {
		return SemilatticeMergeReport{}, err
	}
	sec := splitSections(stdout)
	if meZ3SectionHasError(sec[""]) || meZ3SectionHasError(sec["__Q_sat__"]) {
		return SemilatticeMergeReport{}, fmt.Errorf("z3 reported solver error during memory merge: %s", strings.TrimSpace(sec[""]+"\n"+sec["__Q_sat__"]))
	}
	for _, cs := range smtClauses {
		if meZ3SectionHasError(sec[fmt.Sprintf("__Q_sub_%d__", cs.idx)]) {
			return SemilatticeMergeReport{}, fmt.Errorf("z3 reported solver error during merge subsumption check: %s", strings.TrimSpace(sec[fmt.Sprintf("__Q_sub_%d__", cs.idx)]))
		}
	}
	satAns := firstWord(sec["__Q_sat__"])
	if satAns == "unsat" {
		var core []string
		if parsed, ok := parseSmtSx(sec["__C_sat__"]); ok && parsed.isLst {
			for _, it := range parsed.items {
				if !it.isLst && !it.isStr {
					if code, exists := bySym[it.atom]; exists {
						core = append(core, code)
					}
				}
			}
		}
		return SemilatticeMergeReport{
			Ok:                false,
			Unit:              targetName,
			ConflictUnsatCore: core,
		}, nil
	}
	if satAns != "sat" {
		return SemilatticeMergeReport{}, fmt.Errorf("z3 merge satisfiability returned %q", satAns)
	}

	// 2. 找出所有候選冗餘子句，並以順序消除確保等價子句對不會兩者同時被誤刪
	var candidates []clauseSym
	for _, cs := range smtClauses {
		if firstWord(sec[fmt.Sprintf("__Q_sub_%d__", cs.idx)]) == "unsat" {
			candidates = append(candidates, cs)
		}
	}

	active := make([]bool, len(combined))
	for i := range active {
		active[i] = true
	}

	if len(candidates) == 1 {
		c := candidates[0]
		active[c.idx] = false
		pruned = append(pruned, combined[c.idx].Code)
	} else if len(candidates) > 1 {
		for _, cand := range candidates {
			var assump []string
			for _, cs := range smtClauses {
				if !active[cs.idx] {
					continue
				}
				if cs.idx == cand.idx {
					assump = append(assump, "(not "+cs.sym+")")
				} else {
					assump = append(assump, cs.sym)
				}
			}
			qLines := slices.Clone(baseLines)
			qLines = append(qLines, `(echo "__Q_sub__")`, "(check-sat-assuming ("+strings.Join(assump, " ")+"))")
			qOut, _, qErr := defaultZ3Pool.Query(strings.Join(qLines, "\n"))
			if qErr != nil {
				return SemilatticeMergeReport{}, qErr
			}
			qSec := splitSections(qOut)
			if firstWord(qSec["__Q_sub__"]) == "unsat" {
				active[cand.idx] = false
				pruned = append(pruned, combined[cand.idx].Code)
			}
		}
	}

	// 3. 整理保留之不變量並確保錯誤碼唯一
	var keptClauses []RequireClause
	var keptCodes []string
	usedCode := map[string]int{}
	for i, c := range combined {
		if !active[i] {
			continue
		}
		code := c.Code
		if cnt := usedCode[code]; cnt > 0 {
			c.Code = fmt.Sprintf("%s_%d", code, cnt+1)
		}
		usedCode[code]++
		keptClauses = append(keptClauses, c)
		keptCodes = append(keptCodes, c.Code)
	}

	// 4. 合併具名型別並組裝目標 ProgramAst
	var mergedTypes []TypeDecl
	seenType := map[string]bool{}
	for _, td := range unitA.types {
		if !seenType[td.Name] {
			seenType[td.Name] = true
			mergedTypes = append(mergedTypes, td)
		}
	}
	for _, td := range unitB.types {
		if !seenType[td.Name] {
			seenType[td.Name] = true
			mergedTypes = append(mergedTypes, td)
		}
	}

	modName := unitA.module
	if modName == "" {
		modName = unitB.module
	}
	mergedAst := ProgramAst{
		Module: modName,
		Types:  mergedTypes,
	}

	if unitA.isMemory || unitB.isMemory {
		h := sha256.Sum256([]byte(branchASrc + "\x00" + branchBSrc))
		parentHash := hex.EncodeToString(h[:8])
		evo := "tighten"
		if unitA.evolution == unitB.evolution && unitA.evolution != "" {
			evo = unitA.evolution
		}
		mergedAst.Memories = []MemoryDecl{{
			Name:       targetName,
			Epoch:      max(unitA.epoch, unitB.epoch) + 1,
			ParentHash: parentHash,
			Evolution:  evo,
			Inputs:     mergedInDecls,
			Invariants: keptClauses,
			Resolved:   mergedResolved,
		}}
	} else {
		mergedAst.Rules = []RuleDecl{{
			Name:     targetName,
			Inputs:   mergedInDecls,
			Requires: keptClauses,
			Resolved: mergedResolved,
		}}
	}

	alirProg, err := CompileToALIR(mergedAst)
	if err != nil {
		return SemilatticeMergeReport{}, err
	}
	return SemilatticeMergeReport{
		Ok:              true,
		Unit:            targetName,
		MergedAlang:     ProjectToAlang(alirProg),
		MergedAlir:      FormatALIR(alirProg),
		KeptInvariants:  keptCodes,
		PrunedRedundant: pruned,
	}, nil
}

// ---------- MemoryIndex：宣告輸入領域多維度索引 ----------

type indexedUnit struct {
	name      string
	fields    map[string]RType
	flatPaths map[string]RType // 支援 record 欄位展開查詢（如 "order.amount"）
}

// MemoryIndex 針對 ProgramAst 中所有 Memory 與 Rule 建立輸入值域索引（整數／小數區間、列舉集合、字串長度、record 欄位），
// 提供 O(k) 決定性適用單元查詢。
type MemoryIndex struct {
	units       []indexedUnit
	byFieldName map[string][]int // field/path -> unit indices
}

func indexFlattenRecord(prefix string, ty RType, out map[string]RType) {
	if ty.Kind != TyRecord {
		return
	}
	for _, f := range ty.Fields {
		p := prefix + "." + f.Name
		out[p] = f.Ty
		if f.Ty.Kind == TyRecord {
			indexFlattenRecord(p, f.Ty, out)
		}
	}
}

// BuildMemoryIndex 為 ProgramAst 內所有 Memories 與 Rules 建立輸入領域索引。
func BuildMemoryIndex(ast ProgramAst) *MemoryIndex {
	// 若尚未經 CheckProgram 解析型別，對淺層複本補跑型別解析以確保 Resolved 完整
	needCheck := false
	for _, m := range ast.Memories {
		if len(m.Inputs) > 0 && len(m.Resolved) == 0 {
			needCheck = true
			break
		}
	}
	if !needCheck {
		for _, r := range ast.Rules {
			if len(r.Inputs) > 0 && len(r.Resolved) == 0 {
				needCheck = true
				break
			}
		}
	}
	if needCheck {
		astCopy := ast
		astCopy.Memories = slices.Clone(ast.Memories)
		astCopy.Rules = slices.Clone(ast.Rules)
		_ = CheckProgram(&astCopy)
		ast = astCopy
	}

	idx := &MemoryIndex{
		byFieldName: map[string][]int{},
	}
	addUnit := func(name string, resolved []ResolvedField) {
		u := indexedUnit{
			name:      name,
			fields:    make(map[string]RType, len(resolved)),
			flatPaths: map[string]RType{},
		}
		uIdx := len(idx.units)
		for _, rf := range resolved {
			u.fields[rf.Name] = rf.Ty
			idx.byFieldName[rf.Name] = append(idx.byFieldName[rf.Name], uIdx)
			if rf.Ty.Kind == TyRecord {
				indexFlattenRecord(rf.Name, rf.Ty, u.flatPaths)
			}
		}
		for p := range u.flatPaths {
			idx.byFieldName[p] = append(idx.byFieldName[p], uIdx)
		}
		idx.units = append(idx.units, u)
	}

	for _, m := range ast.Memories {
		addUnit(m.Name, m.Resolved)
	}
	for _, r := range ast.Rules {
		addUnit(r.Name, r.Resolved)
	}
	return idx
}

func meConvertInt(v any) (int64, bool) {
	switch x := v.(type) {
	case int:
		return int64(x), true
	case int8:
		return int64(x), true
	case int16:
		return int64(x), true
	case int32:
		return int64(x), true
	case int64:
		return x, true
	case uint:
		if uint64(x) <= math.MaxInt64 {
			return int64(x), true
		}
	case uint8:
		return int64(x), true
	case uint16:
		return int64(x), true
	case uint32:
		return int64(x), true
	case uint64:
		if x <= math.MaxInt64 {
			return int64(x), true
		}
	case float64:
		if !math.IsNaN(x) && !math.IsInf(x, 0) && math.Trunc(x) == x {
			return int64(x), true
		}
	case float32:
		f := float64(x)
		if !math.IsNaN(f) && !math.IsInf(f, 0) && math.Trunc(f) == f {
			return int64(f), true
		}
	case json.Number:
		if n, err := x.Int64(); err == nil {
			return n, true
		}
	}
	return 0, false
}

func meConvertScaledDec(v any, scale int) (int64, bool) {
	p := pow10(scale)
	switch x := v.(type) {
	case int:
		return int64(x) * p, true
	case int32:
		return int64(x) * p, true
	case int64:
		return x * p, true
	case float64:
		if math.IsNaN(x) || math.IsInf(x, 0) {
			return 0, false
		}
		return int64(math.Round(x * float64(p))), true
	case float32:
		f := float64(x)
		if math.IsNaN(f) || math.IsInf(f, 0) {
			return 0, false
		}
		return int64(math.Round(f * float64(p))), true
	case string:
		raw := strings.TrimSpace(x)
		if !reInt.MatchString(raw) && !reDecimal.MatchString(raw) {
			return 0, false
		}
		sv, reason := scaleDecimalRaw(raw, scale)
		return sv, reason == ""
	case json.Number:
		raw := strings.TrimSpace(x.String())
		sv, reason := scaleDecimalRaw(raw, scale)
		return sv, reason == ""
	}
	return 0, false
}

func meValueInRType(v any, ty RType) bool {
	switch ty.Kind {
	case TyInt:
		n, ok := meConvertInt(v)
		return ok && n >= ty.Min && n <= ty.Max
	case TyDecimal:
		sv, ok := meConvertScaledDec(v, ty.Scale)
		return ok && sv >= ty.Min && sv <= ty.Max
	case TyEnum:
		s, ok := v.(string)
		return ok && slices.Contains(ty.Values, s)
	case TyStr:
		s, ok := v.(string)
		if !ok {
			return false
		}
		ln := int64(utf8.RuneCountInString(s))
		return ln >= ty.Min && ln <= ty.Max
	case TyBool:
		_, ok := v.(bool)
		return ok
	case TyDate:
		s, ok := v.(string)
		if !ok || !reIsoDate.MatchString(s) {
			return false
		}
		d := IsoToDay(s)
		return d >= dayMin && d <= dayMax
	case TyOpinion:
		if ov, ok := v.(OpinionVal); ok {
			return ov.Valid()
		}
		if m, ok := v.(map[string]any); ok {
			b, okB := meConvertInt(m["b"])
			d, okD := meConvertInt(m["d"])
			u, okU := meConvertInt(m["u"])
			a, okA := meConvertInt(m["a"])
			if !okB || !okD || !okU || !okA {
				return false
			}
			return (OpinionVal{B: b, D: d, U: u, A: a}).Valid()
		}
		return false
	case TyRecord:
		m, ok := v.(map[string]any)
		if !ok {
			return false
		}
		fieldMap := make(map[string]RType, len(ty.Fields))
		for _, f := range ty.Fields {
			fieldMap[f.Name] = f.Ty
		}
		for fk, fv := range m {
			ft, exists := fieldMap[fk]
			if !exists {
				return false
			}
			if !meValueInRType(fv, ft) {
				return false
			}
		}
		return true
	case TyVec:
		arr, ok := v.([]any)
		if !ok {
			return false
		}
		ln := int64(len(arr))
		if ln < ty.Min || ln > ty.Max {
			return false
		}
		if ty.Elem != nil {
			for _, elem := range arr {
				if !meValueInRType(elem, *ty.Elem) {
					return false
				}
			}
		}
		return true
	}
	return false
}

// QueryApplicable 回傳所有宣告輸入領域（區間／列舉／字串長度／record 欄位）完整包含 obs 中每個觀察欄位的單元名稱（字典序排序）。
func (idx *MemoryIndex) QueryApplicable(obs map[string]any) []string {
	if idx == nil || len(idx.units) == 0 {
		return []string{}
	}
	if len(obs) == 0 {
		all := make([]string, len(idx.units))
		for i, u := range idx.units {
			all[i] = u.name
		}
		slices.Sort(all)
		return all
	}

	// 取 obs 中候選數最少的欄位作為索引交集起點，避免全掃描
	var candidates []int
	first := true
	for k := range obs {
		list, exists := idx.byFieldName[k]
		if !exists {
			return []string{}
		}
		if first || len(list) < len(candidates) {
			candidates = list
			first = false
		}
	}

	var matched []string
	seen := map[int]bool{}
	for _, uIdx := range candidates {
		if seen[uIdx] {
			continue
		}
		seen[uIdx] = true
		u := idx.units[uIdx]
		okAll := true
		for k, v := range obs {
			ty, exists := u.fields[k]
			if !exists {
				ty, exists = u.flatPaths[k]
			}
			if !exists || !meValueInRType(v, ty) {
				okAll = false
				break
			}
		}
		if okAll {
			matched = append(matched, u.name)
		}
	}
	slices.Sort(matched)
	if matched == nil {
		return []string{}
	}
	return matched
}
