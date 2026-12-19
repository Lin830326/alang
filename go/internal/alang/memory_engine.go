package alang

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"math"
	"slices"
	"strings"
	"unicode/utf8"
)

// MemoryEvolutionStatus 描述記憶／規則在語意空間上的演化狀態。
type MemoryEvolutionStatus string

const (
	MemEvoSelfUnsat MemoryEvolutionStatus = "SELF_UNSAT"
	MemEvoNoop      MemoryEvolutionStatus = "EQUIVALENT_NOOP"
	MemEvoTighten   MemoryEvolutionStatus = "STRICT_TIGHTENING"
	MemEvoRelax     MemoryEvolutionStatus = "CONTROLLED_RELAXATION"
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

// meLeafSort 回傳單一葉型別對應的 SMT-LIB2 Sort。
func meLeafSort(kind TypeKind) string {
	switch kind {
	case TyInt, TyDecimal, TyDate:
		return "Int"
	case TyStr, TyEnum:
		return "String"
	case TyBool:
		return "Bool"
	default:
		return "Int"
	}
}

// meCollectDeclsAndDomain 將輸入型別拆分為「純變數宣告（無上下界）」與「值域布林公式」，
// 讓舊／新版在同一 Z3 會話中可精確比較值域收緊或放寬。
func meCollectDeclsAndDomain(name string, ty RType, declMap map[string]string, domConds *[]string, leaves *[]smtLeafVar) error {
	regDecl := func(sym, sort string, leafTy RType) error {
		if prev, ok := declMap[sym]; ok {
			if prev != sort {
				return fmt.Errorf("incompatible SMT sort for %s: %s vs %s", sym, prev, sort)
			}
		} else {
			declMap[sym] = sort
		}
		if leaves != nil {
			*leaves = append(*leaves, smtLeafVar{smtName: sym, ty: leafTy})
		}
		return nil
	}

	switch ty.Kind {
	case TyInt, TyDecimal:
		if err := regDecl(name, "Int", ty); err != nil {
			return err
		}
		*domConds = append(*domConds, fmt.Sprintf("(and (>= %s %s) (<= %s %s))", name, smtInt(ty.Min), name, smtInt(ty.Max)))
	case TyStr:
		if err := regDecl(name, "String", ty); err != nil {
			return err
		}
		*domConds = append(*domConds, fmt.Sprintf("(and (>= (str.len %s) %d) (<= (str.len %s) %d))", name, ty.Min, name, ty.Max))
	case TyBool:
		if err := regDecl(name, "Bool", ty); err != nil {
			return err
		}
	case TyDate:
		if err := regDecl(name, "Int", ty); err != nil {
			return err
		}
		*domConds = append(*domConds, fmt.Sprintf("(and (>= %s %d) (<= %s %d))", name, dayMin, name, dayMax))
	case TyEnum:
		if err := regDecl(name, "String", ty); err != nil {
			return err
		}
		parts := make([]string, len(ty.Values))
		for i, v := range ty.Values {
			parts[i] = "(= " + name + " " + smtStr(v) + ")"
		}
		if len(parts) == 1 {
			*domConds = append(*domConds, parts[0])
		} else if len(parts) > 1 {
			*domConds = append(*domConds, "(or "+strings.Join(parts, " ")+")")
		} else {
			*domConds = append(*domConds, "false")
		}
	case TyOpinion:
		for _, c := range []string{"b", "d", "u", "a"} {
			cn := name + "__" + c
			if err := regDecl(cn, "Int", RType{Kind: TyInt, Min: 0, Max: OpinionScale}); err != nil {
				return err
			}
			*domConds = append(*domConds, fmt.Sprintf("(and (>= %s 0) (<= %s %d))", cn, cn, OpinionScale))
		}
		*domConds = append(*domConds, fmt.Sprintf("(= (+ %s__b (+ %s__d %s__u)) %d)", name, name, name, OpinionScale))
	case TyRecord:
		for _, f := range ty.Fields {
			if err := meCollectDeclsAndDomain(name+"__"+f.Name, f.Ty, declMap, domConds, leaves); err != nil {
				return err
			}
		}
	case TyVec:
		ln := name + "__len"
		if err := regDecl(ln, "Int", RType{Kind: TyInt, Min: ty.Min, Max: ty.Max}); err != nil {
			return err
		}
		*domConds = append(*domConds, fmt.Sprintf("(and (>= %s %d) (<= %s %d))", ln, ty.Min, ln, ty.Max))
		if ty.Elem != nil && ty.Max > 0 {
			unrollN := ty.Max
			if unrollN > maxVecUnroll {
				// 超過展開上限時仍檢查首元素型別值域，防元素上下界被靜默放寬
				unrollN = 1
			}
			for i := int64(0); i < unrollN; i++ {
				elemName := fmt.Sprintf("%s__elem_%d", name, i)
				var elemConds []string
				if err := meCollectDeclsAndDomain(elemName, *ty.Elem, declMap, &elemConds, leaves); err != nil {
					return err
				}
				if len(elemConds) > 0 {
					*domConds = append(*domConds, fmt.Sprintf("(=> (< %d %s) %s)", i, ln, meAndExpr(elemConds)))
				}
			}
		}
	}
	return nil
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
	var leaves []smtLeafVar
	lines := []string{"(set-option :produce-unsat-cores true)", "(set-logic ALL)"}
	for _, f := range u.resolved {
		lines = append(lines, smtDeclareLeaves(f.Name, f.Ty, &leaves)...)
	}
	bySym := map[string]string{}
	var syms []string
	for idx, c := range u.clauses {
		if !canSmt(c.Expr) {
			return false, nil, fmt.Errorf("E_MEMORY_SMT_UNSUPPORTED: clause %q in %s cannot be formally encoded for Z3", c.Code, u.name)
		}
		sym := fmt.Sprintf("__p%d", idx)
		bySym[sym] = c.Code
		syms = append(syms, sym)
		lines = append(lines, "(declare-const "+sym+" Bool)", "(assert (= "+sym+" "+smtExpr(c.Expr)+"))")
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
func EvolveMemoryWithBaseDir(oldSrc, oldBaseDir, newSrc, newBaseDir, unitName string, humanAuthorized bool) (MemoryEvolutionReport, error) {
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

	// (b) SAT(new ∧ ¬old) 與 (c) SAT(old ∧ ¬new)
	declMap := map[string]string{}
	var oldDom, newDom []string
	var newLeaves []smtLeafVar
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
		if err := meCollectDeclsAndDomain(f.Name, f.Ty, declMap, &oldDom, nil); err != nil {
			return MemoryEvolutionReport{}, err
		}
	}
	for _, f := range newUnit.resolved {
		if err := meCollectDeclsAndDomain(f.Name, f.Ty, declMap, &newDom, &newLeaves); err != nil {
			return MemoryEvolutionReport{}, err
		}
	}

	var oldParts []string
	oldParts = append(oldParts, oldDom...)
	for _, c := range oldUnit.clauses {
		if !canSmt(c.Expr) {
			return MemoryEvolutionReport{}, fmt.Errorf("E_MEMORY_SMT_UNSUPPORTED: old clause %q in %s cannot be formally encoded for Z3", c.Code, oldUnit.name)
		}
		oldParts = append(oldParts, smtExpr(c.Expr))
	}
	var newParts []string
	newParts = append(newParts, newDom...)
	for _, c := range newUnit.clauses {
		if !canSmt(c.Expr) {
			return MemoryEvolutionReport{}, fmt.Errorf("E_MEMORY_SMT_UNSUPPORTED: new clause %q in %s cannot be formally encoded for Z3", c.Code, newUnit.name)
		}
		newParts = append(newParts, smtExpr(c.Expr))
	}

	declNames := make([]string, 0, len(declMap))
	for k := range declMap {
		declNames = append(declNames, k)
	}
	slices.Sort(declNames)

	lines := []string{"(set-logic ALL)"}
	for _, k := range declNames {
		lines = append(lines, fmt.Sprintf("(declare-const %s %s)", k, declMap[k]))
	}
	lines = append(lines,
		"(declare-const __old_ok Bool)",
		"(assert (= __old_ok "+meAndExpr(oldParts)+"))",
		"(declare-const __new_ok Bool)",
		"(assert (= __new_ok "+meAndExpr(newParts)+"))",
	)

	leafTypes := make(map[string]RType, len(newLeaves))
	varNames := make([]string, 0, len(newLeaves))
	for _, lf := range newLeaves {
		leafTypes[lf.smtName] = lf.ty
		varNames = append(varNames, lf.smtName)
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
			witness = parseGetValueStructured(sec["__V_relax__"], newUnit.resolved, leafTypes)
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

// meZ3OptimizeLeaf 使用確定性二分搜尋在 Z3 互動模式下求單一有界整數葉變數的精確最大或最小值。
func meZ3OptimizeLeaf(baseLines []string, leafName string, lo, hi int64, maximize bool) (int64, bool) {
	if lo > hi {
		return 0, false
	}
	best := lo
	if !maximize {
		best = hi
	}
	found := false

	// 輔助查詢函數
	probe := func(cond string) (int64, bool) {
		script := strings.Join(baseLines, "\n") + "\n(assert " + cond + ")\n(echo \"__Q__\")\n(check-sat)\n(echo \"__V__\")\n(get-value (" + leafName + "))\n"
		out, _, err := defaultZ3Pool.Query(script)
		if err != nil {
			return 0, false
		}
		sec := splitSections(out)
		if firstWord(sec["__Q__"]) != "sat" {
			return 0, false
		}
		vBlock := sec["__V__"]
		idx := strings.IndexByte(vBlock, '(')
		if idx < 0 {
			return 0, false
		}
		sx, ok := parseSmtSx(vBlock[idx:])
		if !ok || !sx.isLst || len(sx.items) == 0 {
			return 0, false
		}
		pair := sx.items[0]
		if !pair.isLst || len(pair.items) != 2 {
			return 0, false
		}
		raw := smtValToGo(pair.items[1], RType{Kind: TyInt})
		if n, ok := raw.(int64); ok {
			return n, true
		}
		return 0, false
	}

	// 先抓任意可行解縮小搜尋區間
	initVal, okInit := probe("true")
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
			mid := lo + (hi-lo+1)/2
			val, sat := probe(fmt.Sprintf("(>= %s %s)", leafName, smtInt(mid)))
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
			mid := lo + (hi-lo)/2
			val, sat := probe(fmt.Sprintf("(<= %s %s)", leafName, smtInt(mid)))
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

// meBuildUnitBaseLines 建構單元之 Z3 基礎宣告與所有可 SMT 化子句斷言。
func meBuildUnitBaseLines(u meUnitSpec) ([]string, []smtLeafVar) {
	var leaves []smtLeafVar
	lines := []string{"(set-logic ALL)"}
	for _, f := range u.resolved {
		lines = append(lines, smtDeclareLeaves(f.Name, f.Ty, &leaves)...)
	}
	for _, c := range u.clauses {
		if canSmt(c.Expr) {
			lines = append(lines, "(assert "+smtExpr(c.Expr)+")")
		}
	}
	return lines, leaves
}

type meNumBound struct {
	name   string
	oldMin int64
	oldMax int64
	newMin int64
	newMax int64
}

// meEstimateDomainSurvivalRatio 透過「Z3 緊界二分探測 + 確定性有界抽樣」估算新版本相對於舊版本的合法輸入空間存活率。
func meEstimateDomainSurvivalRatio(oldUnit, newUnit meUnitSpec) float64 {
	oldLines, oldLeaves := meBuildUnitBaseLines(oldUnit)
	newLines, newLeaves := meBuildUnitBaseLines(newUnit)

	newLeafMap := make(map[string]smtLeafVar, len(newLeaves))
	for _, lf := range newLeaves {
		newLeafMap[lf.smtName] = lf
	}

	var probed []meNumBound
	boxRatio := 1.0
	probedCount := 0

	// 1. 針對數值／日期葉變數以 Z3 二分搜尋求精確緊界 [min, max]
	for _, olf := range oldLeaves {
		if probedCount >= 8 {
			break
		}
		nlf, exists := newLeafMap[olf.smtName]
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
			oldMin, ok1 := meZ3OptimizeLeaf(oldLines, olf.smtName, oLo, oHi, false)
			oldMax, ok2 := meZ3OptimizeLeaf(oldLines, olf.smtName, oLo, oHi, true)
			newMin, ok3 := meZ3OptimizeLeaf(newLines, olf.smtName, nLo, nHi, false)
			newMax, ok4 := meZ3OptimizeLeaf(newLines, olf.smtName, nLo, nHi, true)
			if ok1 && ok2 && ok3 && ok4 && oldMax >= oldMin && newMax >= newMin {
				probed = append(probed, meNumBound{
					name: olf.smtName, oldMin: oldMin, oldMax: oldMax, newMin: newMin, newMax: newMax,
				})
				oldSpan := float64(oldMax-oldMin) + 1.0
				newSpan := float64(newMax-newMin) + 1.0
				if oldSpan > 0 {
					r := newSpan / oldSpan
					if r > 1.0 {
						r = 1.0
					}
					boxRatio *= r
				}
				probedCount++
			}
		case TyEnum:
			if len(olf.ty.Values) > 0 {
				oldFeas := meCountFeasibleEnumValues(oldLines, olf.smtName, olf.ty.Values)
				newFeas := meCountFeasibleEnumValues(newLines, nlf.smtName, nlf.ty.Values)
				if oldFeas > 0 {
					r := float64(newFeas) / float64(oldFeas)
					if r > 1.0 {
						r = 1.0
					}
					boxRatio *= r
				}
			}
		case TyBool:
			oldFeas := meCountFeasibleBoolValues(oldLines, olf.smtName)
			newFeas := meCountFeasibleBoolValues(newLines, nlf.smtName)
			if oldFeas > 0 {
				r := float64(newFeas) / float64(oldFeas)
				if r > 1.0 {
					r = 1.0
				}
				boxRatio *= r
			}
		}
	}

	// 1b. 對新版新增的輸入欄位，以宣告值域為分母、新版 Z3 緊界為分子計入 boxRatio（避免漏算或假 0 崩塌）
	oldLeafSet := make(map[string]bool, len(oldLeaves))
	for _, olf := range oldLeaves {
		oldLeafSet[olf.smtName] = true
	}
	for _, nlf := range newLeaves {
		if oldLeafSet[nlf.smtName] {
			continue
		}
		if probedCount >= 8 {
			break
		}
		switch nlf.ty.Kind {
		case TyInt, TyDecimal, TyDate:
			nLo, nHi := nlf.ty.Min, nlf.ty.Max
			if nlf.ty.Kind == TyDate {
				nLo, nHi = dayMin, dayMax
			}
			newMin, ok3 := meZ3OptimizeLeaf(newLines, nlf.smtName, nLo, nHi, false)
			newMax, ok4 := meZ3OptimizeLeaf(newLines, nlf.smtName, nLo, nHi, true)
			if ok3 && ok4 && nHi >= nLo && newMax >= newMin {
				// 對新欄位在抽樣盒使用完整宣告區間 [nLo, nHi]，以真實反映新約束篩除比例
				probed = append(probed, meNumBound{
					name: nlf.smtName, oldMin: nLo, oldMax: nHi, newMin: newMin, newMax: newMax,
				})
				fullSpan := float64(nHi-nLo) + 1.0
				newSpan := float64(newMax-newMin) + 1.0
				if fullSpan > 0 {
					r := newSpan / fullSpan
					if r > 1.0 {
						r = 1.0
					}
					boxRatio *= r
				}
				probedCount++
			}
		case TyEnum:
			if len(nlf.ty.Values) > 0 {
				newFeas := meCountFeasibleEnumValues(newLines, nlf.smtName, nlf.ty.Values)
				r := float64(newFeas) / float64(len(nlf.ty.Values))
				if r > 1.0 {
					r = 1.0
				}
				boxRatio *= r
			}
		case TyBool:
			newFeas := meCountFeasibleBoolValues(newLines, nlf.smtName)
			r := float64(newFeas) / 2.0
			if r > 1.0 {
				r = 1.0
			}
			boxRatio *= r
		}
	}

	// 2. 在舊版緊界包圍盒內執行確定性抽樣，捕捉對角線或耦合約束崩塌（例如 x = y）
	boundByName := make(map[string]meNumBound, len(probed))
	for _, pb := range probed {
		boundByName[pb.name] = pb
	}

	oldFieldSet := make(map[string]bool, len(oldUnit.resolved))
	for _, f := range oldUnit.resolved {
		oldFieldSet[f.Name] = true
	}
	var newOnlyFields []ResolvedField
	for _, f := range newUnit.resolved {
		if !oldFieldSet[f.Name] {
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
		env := make(map[string]any, len(oldUnit.resolved)+len(newOnlyFields))
		for _, f := range oldUnit.resolved {
			if singleNumeric {
				pb := probed[0]
				span := pb.oldMax - pb.oldMin
				var v int64
				if span <= 0 {
					v = pb.oldMin
				} else {
					v = pb.oldMin + (span*int64(i))/int64(sampleCount-1)
				}
				env[f.Name] = meScalarFromInt(f.Ty, v)
			} else {
				env[f.Name] = meSampleFieldVal(f.Name, f.Ty, boundByName, nextRand)
			}
		}
		for _, nf := range newOnlyFields {
			env[nf.Name] = meSampleFieldVal(nf.Name, nf.Ty, boundByName, nextRand)
		}
		if meEvalAllClauses(oldUnit, env) {
			oldSat++
			if meEvalAllClauses(newUnit, env) {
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

func meCountFeasibleEnumValues(baseLines []string, sym string, values []string) int {
	lines := slices.Clone(baseLines)
	for i, v := range values {
		lines = append(lines,
			fmt.Sprintf(`(echo "__E_%d__")`, i),
			"(push 1)",
			fmt.Sprintf("(assert (= %s %s))", sym, smtStr(v)),
			"(check-sat)",
			"(pop 1)",
		)
	}
	out, _, err := defaultZ3Pool.Query(strings.Join(lines, "\n"))
	if err != nil {
		return len(values)
	}
	sec := splitSections(out)
	cnt := 0
	for i := range values {
		if firstWord(sec[fmt.Sprintf("__E_%d__", i)]) == "sat" {
			cnt++
		}
	}
	return cnt
}

func meCountFeasibleBoolValues(baseLines []string, sym string) int {
	lines := slices.Clone(baseLines)
	lines = append(lines,
		`(echo "__B_0__")`, "(push 1)", "(assert "+sym+")", "(check-sat)", "(pop 1)",
		`(echo "__B_1__")`, "(push 1)", "(assert (not "+sym+"))", "(check-sat)", "(pop 1)",
	)
	out, _, err := defaultZ3Pool.Query(strings.Join(lines, "\n"))
	if err != nil {
		return 2
	}
	sec := splitSections(out)
	cnt := 0
	if firstWord(sec["__B_0__"]) == "sat" {
		cnt++
	}
	if firstWord(sec["__B_1__"]) == "sat" {
		cnt++
	}
	return cnt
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
		lo, hi := dayMin, dayMax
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
			m[f.Name] = meSampleFieldVal(prefix+"__"+f.Name, f.Ty, bounds, nextRand)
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
		case "+", "-":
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
			if e.Op == "+" {
				return li + ri, true
			}
			return li - ri, true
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
func MergeMemoriesSemilatticeWithBaseDir(branchASrc, branchABaseDir, branchBSrc, branchBBaseDir, unitName string) (SemilatticeMergeReport, error) {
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

	// 1. 以 Z3 檢查 Φ_A ∧ Φ_B 可滿足性與最小衝突核心
	var leaves []smtLeafVar
	baseLines := []string{"(set-option :produce-unsat-cores true)", "(set-logic ALL)"}
	for _, f := range mergedResolved {
		baseLines = append(baseLines, smtDeclareLeaves(f.Name, f.Ty, &leaves)...)
	}

	type clauseSym struct {
		idx int
		sym string
	}
	var smtClauses []clauseSym
	bySym := map[string]string{}
	var allSyms []string
	for i, c := range combined {
		if !canSmt(c.Expr) {
			return SemilatticeMergeReport{}, fmt.Errorf("E_MEMORY_SMT_UNSUPPORTED: clause %q in %s cannot be formally encoded for Z3 merge", c.Code, targetName)
		}
		sym := fmt.Sprintf("__m%d", i)
		smtClauses = append(smtClauses, clauseSym{idx: i, sym: sym})
		bySym[sym] = c.Code
		allSyms = append(allSyms, sym)
		baseLines = append(baseLines, "(declare-const "+sym+" Bool)", "(assert (= "+sym+" "+smtExpr(c.Expr)+"))")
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
