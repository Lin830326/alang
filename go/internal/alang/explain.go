package alang

import (
	"encoding/json"
	"fmt"
	"math"
	"sort"
	"strconv"
	"strings"
)

// explainEscapeFences 跳脫 Markdown 程式碼圍欄（``` 與 ~~~），防止規格字串逃逸並注入頂層指令（EMIT-8）。
func explainEscapeFences(s string) string {
	for strings.Contains(s, "```") {
		s = strings.ReplaceAll(s, "```", "\\`\\`\\`")
	}
	for strings.Contains(s, "~~~") {
		s = strings.ReplaceAll(s, "~~~", "\\~\\~\\~")
	}
	return s
}

// explainSanitizeInline 淨化單行 Markdown 動態欄位，移除換行並跳脫圍欄。
func explainSanitizeInline(s string) string {
	s = strings.ReplaceAll(s, "\r\n", " ")
	s = strings.ReplaceAll(s, "\r", " ")
	s = strings.ReplaceAll(s, "\n", " ")
	s = strings.ReplaceAll(s, "\u2028", " ")
	s = strings.ReplaceAll(s, "\u2029", " ")
	return explainEscapeFences(s)
}

func explainEscCell(s string) string {
	s = explainSanitizeInline(s)
	s = strings.ReplaceAll(s, "|", `\|`)
	return s
}

func explainFormatType(ty RType) string {
	var base string
	switch ty.Kind {
	case TyInt:
		if ty.Min <= math.MinInt64/4 && ty.Max >= math.MaxInt64/4 {
			base = "整數"
		} else {
			base = fmt.Sprintf("整數 (%d ~ %d)", ty.Min, ty.Max)
		}
	case TyDecimal:
		div := float64(pow10(ty.Scale))
		base = fmt.Sprintf("定點數 (%s ~ %s，小數 %d 位)",
			strconv.FormatFloat(float64(ty.Min)/div, 'f', -1, 64),
			strconv.FormatFloat(float64(ty.Max)/div, 'f', -1, 64),
			ty.Scale)
	case TyStr:
		base = fmt.Sprintf("字串（長度 %d ~ %d）", ty.Min, ty.Max)
	case TyBool:
		base = "布林值（是 / 否）"
	case TyDate:
		base = "日期 (YYYY-MM-DD)"
	case TyEnum:
		prefix := ""
		if ty.Name != "" {
			prefix = ty.Name + "："
		}
		base = prefix + "列舉（" + strings.Join(ty.Values, " / ") + "）"
	case TyStrLit:
		base = "字串 " + jsonQ(ty.Lit)
	case TyDecLit:
		base = "小數 " + ty.Lit
	case TyOpinion:
		base = "主觀邏輯意見 opinion (b, d, u, a ∈ [0..1000000], b+d+u=1000000)"
	case TyRecord:
		parts := make([]string, len(ty.Fields))
		for i, f := range ty.Fields {
			parts[i] = f.Name + ": " + explainFormatType(f.Ty)
		}
		prefix := "記錄"
		if ty.Name != "" {
			prefix = "記錄 " + ty.Name
		}
		base = prefix + " { " + strings.Join(parts, "; ") + " }"
	case TyVec:
		elem := "any"
		if ty.Elem != nil {
			elem = explainFormatType(*ty.Elem)
		}
		base = fmt.Sprintf("定界陣列 vec<%s>（長度 %d ~ %d）", elem, ty.Min, ty.Max)
	default:
		base = string(ty.Kind)
	}
	if ty.ExplicitEpistemic {
		base += " 〔認知等級：" + ty.Epistemic.String() + "〕"
	}
	return base
}

func explainFormatTypeRef(ref TypeRef) string {
	if ref.IsNamed {
		res := "別名 → `" + ref.Name + "`"
		if ref.ExplicitEpistemic {
			res += " 〔認知等級：" + ref.Epistemic.String() + "〕"
		}
		return res
	}
	s := ref.Spec
	switch s.Kind {
	case TyInt:
		return explainFormatType(RType{Kind: TyInt, Min: s.Min, Max: s.Max, Epistemic: ref.Epistemic, ExplicitEpistemic: ref.ExplicitEpistemic})
	case TyDecimal:
		res := fmt.Sprintf("定點數 (%s ~ %s，小數 %d 位)", s.MinRaw, s.MaxRaw, s.Scale)
		if ref.ExplicitEpistemic {
			res += " 〔認知等級：" + ref.Epistemic.String() + "〕"
		}
		return res
	case TyStr:
		return explainFormatType(RType{Kind: TyStr, Min: s.Min, Max: s.Max, Epistemic: ref.Epistemic, ExplicitEpistemic: ref.ExplicitEpistemic})
	case TyBool:
		return explainFormatType(RType{Kind: TyBool, Epistemic: ref.Epistemic, ExplicitEpistemic: ref.ExplicitEpistemic})
	case TyDate:
		return explainFormatType(RType{Kind: TyDate, Epistemic: ref.Epistemic, ExplicitEpistemic: ref.ExplicitEpistemic})
	case TyOpinion:
		return explainFormatType(RType{Kind: TyOpinion, Epistemic: ref.Epistemic, ExplicitEpistemic: ref.ExplicitEpistemic})
	case TyEnum:
		return "列舉（" + strings.Join(s.Values, " / ") + "）"
	case TyRecord:
		parts := make([]string, len(s.Fields))
		for i, f := range s.Fields {
			parts[i] = f.Name + ": " + explainFormatTypeRef(f.Type)
		}
		return "記錄 { " + strings.Join(parts, "; ") + " }"
	case TyVec:
		elem := "any"
		if s.Elem != nil {
			elem = explainFormatTypeRef(*s.Elem)
		}
		return fmt.Sprintf("定界陣列 vec<%s>（長度 %d ~ %d）", elem, s.Min, s.Max)
	default:
		return string(s.Kind)
	}
}

func explainFormatExpr(e *Expr, wrapComplex bool) string {
	if e == nil {
		return ""
	}
	wrap := func(s string) string {
		if wrapComplex {
			return "(" + s + ")"
		}
		return s
	}
	switch e.Kind {
	case ExprInt:
		return fmt.Sprintf("%d", e.Int)
	case ExprDec:
		return e.Str
	case ExprStr:
		return jsonQ(e.Str)
	case ExprBool:
		if e.Bool {
			return "是"
		}
		return "否"
	case ExprVar:
		return e.Name
	case ExprCall:
		switch e.Op {
		case "=":
			return wrap(explainFormatExpr(e.Args[0], false) + " = " + explainFormatExpr(e.Args[1], false))
		case "!=":
			return wrap(explainFormatExpr(e.Args[0], false) + " ≠ " + explainFormatExpr(e.Args[1], false))
		case "<":
			return wrap(explainFormatExpr(e.Args[0], false) + " < " + explainFormatExpr(e.Args[1], false))
		case "<=":
			return wrap(explainFormatExpr(e.Args[0], false) + " ≤ " + explainFormatExpr(e.Args[1], false))
		case ">":
			return wrap(explainFormatExpr(e.Args[0], false) + " > " + explainFormatExpr(e.Args[1], false))
		case ">=":
			return wrap(explainFormatExpr(e.Args[0], false) + " ≥ " + explainFormatExpr(e.Args[1], false))
		case "+":
			parts := make([]string, len(e.Args))
			for i, a := range e.Args {
				parts[i] = explainFormatExpr(a, true)
			}
			return wrap(strings.Join(parts, " + "))
		case "-":
			return wrap(explainFormatExpr(e.Args[0], true) + " - " + explainFormatExpr(e.Args[1], true))
		case "mul_bounded":
			return wrap(explainFormatExpr(e.Args[0], true) + " × " + explainFormatExpr(e.Args[1], true))
		case "let":
			return fmt.Sprintf("設 %s = %s，則 %s", e.Name, explainFormatExpr(e.Args[0], false), explainFormatExpr(e.Args[1], false))
		case "and":
			parts := make([]string, len(e.Args))
			for i, a := range e.Args {
				parts[i] = explainFormatExpr(a, true)
			}
			return wrap(strings.Join(parts, " 且 "))
		case "or":
			parts := make([]string, len(e.Args))
			for i, a := range e.Args {
				parts[i] = explainFormatExpr(a, true)
			}
			return wrap(strings.Join(parts, " 或 "))
		case "not":
			return "非 " + explainFormatExpr(e.Args[0], true)
		case "implies":
			return wrap("若 " + explainFormatExpr(e.Args[0], true) + " 則 " + explainFormatExpr(e.Args[1], true))
		case "if":
			return wrap("若 " + explainFormatExpr(e.Args[0], false) + " 則 " + explainFormatExpr(e.Args[1], false) + "，否則 " + explainFormatExpr(e.Args[2], false))
		case "len":
			return "長度(" + explainFormatExpr(e.Args[0], false) + ")"
		case "trim":
			return "去空白(" + explainFormatExpr(e.Args[0], false) + ")"
		case "upper":
			return "轉大寫(" + explainFormatExpr(e.Args[0], false) + ")"
		case "lower":
			return "轉小寫(" + explainFormatExpr(e.Args[0], false) + ")"
		case "date":
			if e.Args[0].Kind == ExprStr {
				return e.Args[0].Str
			}
			return "日期(" + explainFormatExpr(e.Args[0], false) + ")"
		case "date_diff":
			return "日期差(" + explainFormatExpr(e.Args[0], false) + ", " + explainFormatExpr(e.Args[1], false) + ")"
		case "in":
			items := make([]string, len(e.Args)-1)
			for i := 1; i < len(e.Args); i++ {
				items[i-1] = explainFormatExpr(e.Args[i], false)
			}
			return wrap(explainFormatExpr(e.Args[0], false) + " 屬於 {" + strings.Join(items, ", ") + "}")
		case "min":
			return "較小值(" + explainFormatExpr(e.Args[0], false) + ", " + explainFormatExpr(e.Args[1], false) + ")"
		case "max":
			return "較大值(" + explainFormatExpr(e.Args[0], false) + ", " + explainFormatExpr(e.Args[1], false) + ")"
		case "abs":
			return "絕對值(" + explainFormatExpr(e.Args[0], false) + ")"
		case "get":
			return explainFormatExpr(e.Args[0], false) + "." + e.Name
		case "record_lit":
			parts := make([]string, len(e.FieldNames))
			for i, fn := range e.FieldNames {
				parts[i] = fn + "=" + explainFormatExpr(e.Args[i], false)
			}
			return e.Name + "{" + strings.Join(parts, ", ") + "}"
		case "scale_mul":
			return fmt.Sprintf("定點比例乘(%s × %s / %s, %s)",
				explainFormatExpr(e.Args[0], false),
				explainFormatExpr(e.Args[1], false),
				explainFormatExpr(e.Args[2], false),
				e.RoundMode)
		case "opinion":
			return fmt.Sprintf("主觀意見(b=%s, d=%s, u=%s, a=%s)",
				explainFormatExpr(e.Args[0], false),
				explainFormatExpr(e.Args[1], false),
				explainFormatExpr(e.Args[2], false),
				explainFormatExpr(e.Args[3], false))
		case "belief":
			return "信任度(" + explainFormatExpr(e.Args[0], false) + ")"
		case "disbelief":
			return "不信任度(" + explainFormatExpr(e.Args[0], false) + ")"
		case "uncertainty":
			return "無知度(" + explainFormatExpr(e.Args[0], false) + ")"
		case "expected_prob":
			return "期望機率(" + explainFormatExpr(e.Args[0], false) + ")"
		case "decay":
			return "信任衰減(" + explainFormatExpr(e.Args[0], false) + ", " + explainFormatExpr(e.Args[1], false) + ")"
		case "consensus":
			return "共識融合(" + explainFormatExpr(e.Args[0], false) + " ⊕ " + explainFormatExpr(e.Args[1], false) + ")"
		case "promote_quorum":
			return fmt.Sprintf("共識晉升(%s; 意見=%s, b≥%s, u≤%s)",
				explainFormatExpr(e.Args[0], false),
				explainFormatExpr(e.Args[1], false),
				explainFormatExpr(e.Args[2], false),
				explainFormatExpr(e.Args[3], false))
		case "promote_verified":
			return fmt.Sprintf("驗證晉升(%s; 條件=%s)",
				explainFormatExpr(e.Args[0], false),
				explainFormatExpr(e.Args[1], false))
		case "vec_lit":
			parts := make([]string, len(e.Args))
			for i, a := range e.Args {
				parts[i] = explainFormatExpr(a, false)
			}
			return "[" + strings.Join(parts, ", ") + "]"
		case "at":
			return explainFormatExpr(e.Args[0], true) + "[" + explainFormatExpr(e.Args[1], false) + "]"
		case "vec_sum":
			return "總和(" + explainFormatExpr(e.Args[0], false) + ")"
		case "vec_map_sum":
			return "欄位總和(" + explainFormatExpr(e.Args[0], false) + "." + e.Name + ")"
		case "forall_vec":
			return wrap("對所有 " + e.Name + " ∈ " + explainFormatExpr(e.Args[0], false) + " 皆滿足 " + explainFormatExpr(e.Args[1], true))
		case "exists_vec":
			return wrap("存在 " + e.Name + " ∈ " + explainFormatExpr(e.Args[0], false) + " 滿足 " + explainFormatExpr(e.Args[1], true))
		}
	}
	return ""
}

func explainFormatInputs(vals map[string]any) string {
	if vals == nil {
		return "（無）"
	}
	if len(vals) == 0 {
		return "（無輸入）"
	}
	keys := make([]string, 0, len(vals))
	for k := range vals {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	parts := make([]string, 0, len(keys))
	for _, k := range keys {
		b, _ := json.Marshal(vals[k])
		parts = append(parts, "`"+explainEscCell(k+"="+string(b))+"`")
	}
	return strings.Join(parts, ", ")
}

func explainFormatProperty(p string) string {
	if p == "all_requires_satisfiable" {
		return "所有規則條件可同時滿足（無互相矛盾）"
	}
	if p == "no_dead_requires" {
		return "無死規則或冗餘條件（每條皆有獨立把關作用）"
	}
	if strings.HasPrefix(p, "output_within_bounds:") {
		field := strings.TrimPrefix(p, "output_within_bounds:")
		return "輸出欄位 `" + field + "` 經數學證明永遠不超出宣告範圍"
	}
	if strings.HasPrefix(p, "postcondition_proven:") || strings.HasPrefix(p, "postcondition_verified:") {
		code := strings.TrimPrefix(strings.TrimPrefix(p, "postcondition_proven:"), "postcondition_verified:")
		return "後置條件 `" + code + "` 經數學證明對所有合法輸入皆成立"
	}
	if strings.HasPrefix(p, "epistemic_promotion_proven:") || strings.HasPrefix(p, "promotion_verified:") {
		kind := strings.TrimPrefix(strings.TrimPrefix(p, "epistemic_promotion_proven:"), "promotion_verified:")
		return "認知晉升閘門（`" + kind + "`）經 Z3 形式化證明必然滿足"
	}
	if p == "index_in_bounds" || strings.HasPrefix(p, "index_in_bounds:") {
		return "所有向量索引存取 (at ...) 經 Z3 數學證明永遠不越界（0 ≤ idx < len(vec)）"
	}
	return p
}

func explainClauseLine(req RequireClause) string {
	line := "- " + explainSanitizeInline(explainFormatExpr(req.Expr, false)) + "（違反時回報 `" + explainSanitizeInline(req.Code) + "`）"
	if req.Note != "" {
		line += " — " + explainSanitizeInline(req.Note)
	}
	if req.Author != "" {
		line += "〔溯源授權：`" + explainSanitizeInline(req.Author) + "`〕"
	}
	return line
}

func explainProofBlock(requires []RequireClause, proof *RuleProof, out *[]string) {
	if proof == nil {
		return
	}
	if len(proof.ProvenProperties) > 0 {
		*out = append(*out, "**數學證明結果（Z3）**", "")
		for _, prop := range proof.ProvenProperties {
			*out = append(*out, "- ✅ "+explainFormatProperty(prop))
		}
		*out = append(*out, "")
	}
	hasCex := false
	for _, req := range requires {
		if _, ok := proof.RequireCounterexamples[req.Code]; ok {
			hasCex = true
			break
		}
	}
	if proof.Witness != nil || hasCex {
		*out = append(*out, "**Z3 實例驗收表（拿來給業務／PM 核對）**", "", "| 情境 | 預期結果 | 具體輸入範例 |", "| --- | --- | --- |")
		if proof.Witness != nil {
			*out = append(*out, "| 正常案例（符合所有規則） | ✅ 應通過 | "+explainFormatInputs(proof.Witness)+" |")
		}
		for _, req := range requires {
			if cex, ok := proof.RequireCounterexamples[req.Code]; ok {
				*out = append(*out, "| 違反 `"+explainEscCell(req.Code)+"` | ❌ 應擋下（`"+explainEscCell(req.Code)+"`） | "+explainFormatInputs(cex)+" |")
			}
		}
		*out = append(*out, "")
	}
}

func explainUnitSection(
	name, kindLabel string,
	inputs []ResolvedField,
	requires []RequireClause,
	outputs []ResolvedField,
	emits []EmitClause,
	ensures []RequireClause,
	proof *RuleProof,
	out *[]string,
) {
	*out = append(*out, "### "+kindLabel+" `"+name+"`", "", "**輸入欄位**", "")
	if len(inputs) == 0 {
		*out = append(*out, "- （無輸入欄位）")
	} else {
		*out = append(*out, "| 欄位 | 型別與合法範圍 |", "| --- | --- |")
		for _, f := range inputs {
			*out = append(*out, "| `"+explainEscCell(f.Name)+"` | "+explainEscCell(explainFormatType(f.Ty))+" |")
		}
	}
	*out = append(*out, "", "**必須滿足的業務規則**", "")
	if len(requires) == 0 {
		*out = append(*out, "- （無額外前置條件）")
	} else {
		for _, req := range requires {
			*out = append(*out, explainClauseLine(req))
		}
	}
	*out = append(*out, "")

	if len(outputs) > 0 {
		emitByField := map[string]*Expr{}
		for _, em := range emits {
			emitByField[em.Field] = em.Expr
		}
		*out = append(*out, "**輸出欄位與計算公式**", "", "| 輸出欄位 | 型別與合法範圍 | 計算／決策邏輯 |", "| --- | --- | --- |")
		for _, f := range outputs {
			formula := "—"
			if ex, ok := emitByField[f.Name]; ok {
				formula = explainFormatExpr(ex, false)
			}
			*out = append(*out, "| `"+explainEscCell(f.Name)+"` | "+explainEscCell(explainFormatType(f.Ty))+" | "+explainEscCell(formula)+" |")
		}
		*out = append(*out, "")
	}

	if len(ensures) > 0 {
		*out = append(*out, "**輸出後置保證（Ensures）**", "")
		for _, ens := range ensures {
			*out = append(*out, explainClauseLine(ens))
		}
		*out = append(*out, "")
	}

	explainProofBlock(requires, proof, out)
}

func explainMemorySection(mem MemoryDecl, proof *RuleProof, out *[]string) {
	*out = append(*out,
		"### 記憶 `"+explainSanitizeInline(mem.Name)+"`", "",
		fmt.Sprintf("- **紀元（epoch）**：`%d`", mem.Epoch),
		"- **父層雜湊（parent_hash）**：`"+explainSanitizeInline(mem.ParentHash)+"`",
		"- **演化策略（evolution）**：`"+explainSanitizeInline(mem.Evolution)+"`",
		"",
		"**輸入欄位**", "",
	)
	if len(mem.Resolved) == 0 {
		*out = append(*out, "- （無輸入欄位）")
	} else {
		*out = append(*out, "| 欄位 | 型別與合法範圍 |", "| --- | --- |")
		for _, f := range mem.Resolved {
			*out = append(*out, "| `"+explainEscCell(f.Name)+"` | "+explainEscCell(explainFormatType(f.Ty))+" |")
		}
	}
	*out = append(*out, "", "**結晶不變量（Invariants 與溯源紀錄）**", "")
	if len(mem.Invariants) == 0 {
		*out = append(*out, "- （無不變量）")
	} else {
		for _, inv := range mem.Invariants {
			*out = append(*out, explainClauseLine(inv))
		}
	}
	*out = append(*out, "")
	explainProofBlock(mem.Invariants, proof, out)
}

func explainFlowSection(flow FlowDecl, out *[]string) {
	wrapList := func(items []string, empty string) string {
		if len(items) == 0 {
			return empty
		}
		parts := make([]string, len(items))
		for i, item := range items {
			parts[i] = "`" + item + "`"
		}
		return strings.Join(parts, "、")
	}

	formatGates := func(gates []string, principals map[string]string) string {
		if len(gates) == 0 {
			return "（無）"
		}
		parts := make([]string, len(gates))
		for i, g := range gates {
			pr := principals[g]
			if pr != "" && pr != "any" {
				parts[i] = "`" + g + "`（主體：`"+pr+"`）"
			} else {
				parts[i] = "`" + g + "`"
			}
		}
		return strings.Join(parts, "、")
	}

	*out = append(*out,
		"### 流程 `"+flow.Name+"`", "",
		"- **起始狀態**：`"+flow.Start+"`",
		"- **終止狀態**："+wrapList(flow.Ends, "（無）"),
		"- **宣告副作用**："+wrapList(flow.Effects, "（無）"),
		"- **人工／安全閘門**："+formatGates(flow.Gates, flow.GatePrincipals),
		"",
		"**安全鐵律（靜態圖論證明）**", "",
		"- ✅ 所有狀態皆從起點可達且無死胡同／孤兒狀態，所有循環路徑皆已設定最大次數上限。",
	)

	var boundGates []string
	for _, g := range flow.Gates {
		pr := flow.GatePrincipals[g]
		if pr != "" && pr != "any" {
			boundGates = append(boundGates, "`"+g+"` → `"+pr+"`")
		}
	}
	if len(boundGates) > 0 {
		*out = append(*out, "- 🔐 主體綁定閘門（Principal-Bound Gates）："+strings.Join(boundGates, "、")+"（僅對應授權主體可簽署放行）。")
	}

	gatesByEffect := map[string][]string{}
	rulesByEffect := map[string][]string{}
	var guardedOrder []string
	seenEff := map[string]bool{}
	addEff := func(eff string) {
		if !seenEff[eff] {
			seenEff[eff] = true
			guardedOrder = append(guardedOrder, eff)
		}
	}
	for _, rg := range flow.RequireGates {
		gatesByEffect[rg.Effect] = append(gatesByEffect[rg.Effect], rg.Gate)
		addEff(rg.Effect)
	}
	for _, rr := range flow.RequireRules {
		rulesByEffect[rr.Effect] = append(rulesByEffect[rr.Effect], rr.Rule)
		addEff(rr.Effect)
	}
	for _, eff := range guardedOrder {
		var parts []string
		if gs := gatesByEffect[eff]; len(gs) > 0 {
			parts = append(parts, "閘門 "+formatGates(gs, flow.GatePrincipals))
		}
		if rs := rulesByEffect[eff]; len(rs) > 0 {
			parts = append(parts, "規則 "+wrapList(rs, ""))
		}
		*out = append(*out, "- 🛡️ 觸發副作用 `"+eff+"` 前，所有執行路徑皆必經："+strings.Join(parts, " 且 ")+"。")
	}

	*out = append(*out, "", "**狀態轉移一覽表**", "",
		"| 來源狀態 | 動作 | 目標狀態 | 檢核規則 | 通過閘門 | 觸發副作用 | 迴圈上限 |",
		"| --- | --- | --- | --- | --- | --- | --- |")
	fmtCellList := func(items []string) string {
		if len(items) == 0 {
			return "—"
		}
		parts := make([]string, len(items))
		for i, x := range items {
			parts[i] = "`" + explainEscCell(x) + "`"
		}
		return strings.Join(parts, ", ")
	}
	fmtPassList := func(items []string) string {
		if len(items) == 0 {
			return "—"
		}
		parts := make([]string, len(items))
		for i, x := range items {
			pr := flow.GatePrincipals[x]
			if pr != "" && pr != "any" {
				parts[i] = "`" + explainEscCell(x) + "` (" + pr + ")"
			} else {
				parts[i] = "`" + explainEscCell(x) + "`"
			}
		}
		return strings.Join(parts, ", ")
	}
	for _, e := range flow.Edges {
		var maxParts []string
		if e.MaxLoops != nil {
			maxParts = append(maxParts, fmt.Sprintf("%d 次", *e.MaxLoops))
		}
		if len(e.UsesBudgets) > 0 {
			maxParts = append(maxParts, "預算 "+fmtCellList(e.UsesBudgets))
		}
		if len(e.ClearsGates) > 0 {
			maxParts = append(maxParts, "清除閘門 "+fmtCellList(e.ClearsGates))
		}
		if len(e.ClearsRules) > 0 {
			maxParts = append(maxParts, "清除規則 "+fmtCellList(e.ClearsRules))
		}
		maxL := "—"
		if len(maxParts) > 0 {
			maxL = strings.Join(maxParts, "；")
		}
		*out = append(*out, fmt.Sprintf("| `%s` | `%s` | `%s` | %s | %s | %s | %s |",
			explainEscCell(e.From), explainEscCell(e.Action), explainEscCell(e.To),
			fmtCellList(e.RequiresRules), fmtPassList(e.Passes), fmtCellList(e.Effects), maxL))
	}
	*out = append(*out, "")

	mmd := explainEscapeFences(strings.TrimSpace(EmitMermaid(ProgramAst{Flows: []FlowDecl{flow}})))
	if mmd != "" {
		*out = append(*out, "```mermaid", mmd, "```", "")
	}
}

// EmitProtocolMermaid 將多方會話協定（ProtocolDecl）轉為 Mermaid sequenceDiagram。
func EmitProtocolMermaid(proto ProtocolDecl) string {
	var out []string
	out = append(out, "sequenceDiagram")
	for _, r := range proto.Roles {
		out = append(out, "  participant "+r)
	}
	firstRole, lastRole := "", ""
	if len(proto.Roles) > 0 {
		firstRole = proto.Roles[0]
		lastRole = proto.Roles[len(proto.Roles)-1]
	}
	var walk func(nodes []ProtoNode, indent string)
	walk = func(nodes []ProtoNode, indent string) {
		for _, n := range nodes {
			switch n.Kind {
			case "step":
				payload := explainSanitizeInline(formatTypeRefSExpr(n.PayloadType))
				label := n.ID + ": " + n.MsgName
				if payload != "" {
					label += " (" + payload + ")"
				}
				if len(n.RequiresRules) > 0 {
					label += " [rule: " + strings.Join(n.RequiresRules, ",") + "]"
				}
				out = append(out, fmt.Sprintf("%s%s->>%s: %s", indent, n.From, n.To, label))
			case "choice":
				for i, br := range n.Branches {
					kw := "else"
					if i == 0 {
						kw = "alt"
					}
					out = append(out, fmt.Sprintf("%s%s %s: %s", indent, kw, n.AtRole, br.Name))
					walk(br.Nodes, indent+"  ")
				}
				out = append(out, indent+"end")
			case "loop_to":
				budgets := strings.Join(n.UsesBudgets, ", ")
				out = append(out, fmt.Sprintf("%sloop back to %s [budget: %s]", indent, n.LoopTarget, budgets))
				if firstRole != "" && lastRole != "" {
					out = append(out, fmt.Sprintf("%s  Note over %s,%s: 回到步驟 %s（預算：%s）", indent, firstRole, lastRole, n.LoopTarget, budgets))
				}
				out = append(out, indent+"end")
			}
		}
	}
	walk(proto.Nodes, "  ")
	return strings.Join(out, "\n")
}

func explainProtocolSection(proto ProtocolDecl, out *[]string) {
	roleParts := make([]string, len(proto.Roles))
	for i, r := range proto.Roles {
		roleParts[i] = "`" + r + "`"
	}
	*out = append(*out,
		"### 協定 `"+proto.Name+"`", "",
		"- **參與角色**："+strings.Join(roleParts, "、"),
	)
	if len(proto.Budgets) > 0 {
		bParts := make([]string, len(proto.Budgets))
		for i, b := range proto.Budgets {
			bParts[i] = fmt.Sprintf("`%s`（上限 %d 次）", b.Name, b.Limit)
		}
		*out = append(*out, "- **協商預算**："+strings.Join(bParts, "、"))
	}
	if proto.DeadlineMs > 0 {
		*out = append(*out, fmt.Sprintf("- **逾時限制（deadline_ms）**：`%d ms`", proto.DeadlineMs))
	}
	*out = append(*out,
		"- **安全保證**：✅ 已通過 MPST 因果可實現性檢查（無分散式死鎖）與有界迴圈驗證。",
		"",
		"```mermaid",
		explainEscapeFences(EmitProtocolMermaid(proto)),
		"```",
		"",
	)
}

// EmitExplain 把通過編譯驗證的 AST 與 Z3 證明轉譯為人類可讀的 Markdown 驗收說明書。
func EmitExplain(res CompileResult, sourceName string) string {
	ast := res.Ast
	safeSource := explainSanitizeInline(sourceName)
	safeModule := explainSanitizeInline(ast.Module)
	title := safeSource
	if safeModule != "" {
		title = safeModule
	}
	proofMap := make(map[string]*RuleProof, len(res.Proofs))
	for i := range res.Proofs {
		p := &res.Proofs[i]
		proofMap[p.Unit] = p
	}

	z3Badge := "⚪ 靜態與圖論檢查通過（加上 `--z3` 可產生實例驗收表）"
	if res.Summary.Z3 == "ok" {
		z3Badge = "✅ 已通過 Z3 數學驗證（含自動實例表）"
	}
	modNote := ""
	if safeModule != "" {
		modNote = "（模組 `" + safeModule + "`）"
	}

	stats := fmt.Sprintf("%d 條檢核規則、%d 條資料轉換、%d 條狀態流程", len(ast.Rules), len(ast.Transforms), len(ast.Flows))
	if len(ast.Memories) > 0 {
		stats += fmt.Sprintf("、%d 條結晶記憶", len(ast.Memories))
	}
	if len(ast.Protocols) > 0 {
		stats += fmt.Sprintf("、%d 條多方協定", len(ast.Protocols))
	}

	out := []string{
		"# 規格驗收說明：" + title, "",
		"- **規格來源**：`" + safeSource + "`" + modNote,
		"- **單元統計**：" + stats,
		"- **驗證狀態**：" + z3Badge,
	}
	if len(ast.Imports) > 0 {
		impParts := make([]string, len(ast.Imports))
		for i, imp := range ast.Imports {
			safeImpPath := explainSanitizeInline(imp.Path)
			if imp.PinSHA256 != "" {
				impParts[i] = fmt.Sprintf("`%s`（SHA-256: `%s…`）", safeImpPath, explainSanitizeInline(imp.PinSHA256[:min(12, len(imp.PinSHA256))]))
			} else {
				impParts[i] = "`" + safeImpPath + "`"
			}
		}
		out = append(out, "- **匯入模組**："+strings.Join(impParts, "、"))
	}
	out = append(out, "")

	secIdx := 1
	if len(ast.Types) > 0 {
		out = append(out, fmt.Sprintf("## %d. 共用型別與值域定義", secIdx), "", "| 型別名稱 | 定義與合法範圍 |", "| --- | --- |")
		secIdx++
		for _, t := range ast.Types {
			out = append(out, "| `"+explainEscCell(t.Name)+"` | "+explainEscCell(explainFormatTypeRef(t.Ref))+" |")
		}
		out = append(out, "")
	}

	if len(ast.Rules) > 0 || len(ast.Transforms) > 0 {
		out = append(out, fmt.Sprintf("## %d. 商業規則與資料轉換", secIdx), "")
		secIdx++
		for _, r := range ast.Rules {
			explainUnitSection(r.Name, "檢核規則", r.Resolved, r.Requires, nil, nil, nil, proofMap[r.Name], &out)
		}
		for _, tr := range ast.Transforms {
			explainUnitSection(tr.Name, "資料轉換", tr.ResolvedInputs, tr.Requires, tr.ResolvedOutputs, tr.Emits, tr.Ensures, proofMap[tr.Name], &out)
		}
	}

	if len(ast.Memories) > 0 {
		out = append(out, fmt.Sprintf("## %d. 結晶記憶帳本（Memories）", secIdx), "")
		secIdx++
		for _, m := range ast.Memories {
			explainMemorySection(m, proofMap[m.Name], &out)
		}
	}

	if len(ast.Flows) > 0 {
		out = append(out, fmt.Sprintf("## %d. 狀態流程與安全保證", secIdx), "")
		secIdx++
		for _, f := range ast.Flows {
			explainFlowSection(f, &out)
		}
	}

	if len(ast.Protocols) > 0 {
		out = append(out, fmt.Sprintf("## %d. 多方會話協定（Protocols）", secIdx), "")
		for _, p := range ast.Protocols {
			explainProtocolSection(p, &out)
		}
	}

	return strings.TrimRight(strings.Join(out, "\n"), "\n") + "\n"
}
