package alang

import (
	"encoding/json"
	"fmt"
	"math"
	"sort"
	"strconv"
	"strings"
)

func explainEscCell(s string) string {
	s = strings.ReplaceAll(s, "|", `\|`)
	return strings.ReplaceAll(s, "\n", " ")
}

func explainFormatType(ty RType) string {
	switch ty.Kind {
	case TyInt:
		if ty.Min <= math.MinInt64/4 && ty.Max >= math.MaxInt64/4 {
			return "整數"
		}
		return fmt.Sprintf("整數 (%d ~ %d)", ty.Min, ty.Max)
	case TyDecimal:
		div := float64(pow10(ty.Scale))
		return fmt.Sprintf("定點數 (%s ~ %s，小數 %d 位)",
			strconv.FormatFloat(float64(ty.Min)/div, 'f', -1, 64),
			strconv.FormatFloat(float64(ty.Max)/div, 'f', -1, 64),
			ty.Scale)
	case TyStr:
		return fmt.Sprintf("字串（長度 %d ~ %d）", ty.Min, ty.Max)
	case TyBool:
		return "布林值（是 / 否）"
	case TyDate:
		return "日期 (YYYY-MM-DD)"
	case TyEnum:
		prefix := ""
		if ty.Name != "" {
			prefix = ty.Name + "："
		}
		return prefix + "列舉（" + strings.Join(ty.Values, " / ") + "）"
	case TyStrLit:
		return "字串 " + jsonQ(ty.Lit)
	case TyDecLit:
		return "小數 " + ty.Lit
	}
	return string(ty.Kind)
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
		case "+", "-":
			return wrap(explainFormatExpr(e.Args[0], true) + " " + e.Op + " " + explainFormatExpr(e.Args[1], true))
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
	return p
}

func explainUnitSection(
	name, kindLabel string,
	inputs []ResolvedField,
	requires []RequireClause,
	outputs []ResolvedField,
	emits []EmitClause,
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
			*out = append(*out, "- "+explainFormatExpr(req.Expr, false)+"（違反時回報 `"+req.Code+"`）")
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

	if proof != nil {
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

	*out = append(*out,
		"### 流程 `"+flow.Name+"`", "",
		"- **起始狀態**：`"+flow.Start+"`",
		"- **終止狀態**："+wrapList(flow.Ends, "（無）"),
		"- **宣告副作用**："+wrapList(flow.Effects, "（無）"),
		"- **人工／安全閘門**："+wrapList(flow.Gates, "（無）"),
		"",
		"**安全鐵律（靜態圖論證明）**", "",
		"- ✅ 所有狀態皆從起點可達且無死胡同／孤兒狀態，所有循環路徑皆已設定最大次數上限。",
	)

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
			parts = append(parts, "閘門 "+wrapList(gs, ""))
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
			fmtCellList(e.RequiresRules), fmtCellList(e.Passes), fmtCellList(e.Effects), maxL))
	}
	*out = append(*out, "")

	mmd := strings.TrimSpace(EmitMermaid(ProgramAst{Flows: []FlowDecl{flow}}))
	if mmd != "" {
		*out = append(*out, "```mermaid", mmd, "```", "")
	}
}

// EmitExplain 把通過編譯驗證的 AST 與 Z3 證明轉譯為人類可讀的 Markdown 驗收說明書。
func EmitExplain(res CompileResult, sourceName string) string {
	ast := res.Ast
	title := sourceName
	if ast.Module != "" {
		title = ast.Module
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
	if ast.Module != "" {
		modNote = "（模組 `" + ast.Module + "`）"
	}

	out := []string{
		"# 規格驗收說明：" + title, "",
		"- **規格來源**：`" + sourceName + "`" + modNote,
		fmt.Sprintf("- **單元統計**：%d 條檢核規則、%d 條資料轉換、%d 條狀態流程", len(ast.Rules), len(ast.Transforms), len(ast.Flows)),
		"- **驗證狀態**：" + z3Badge,
		"",
	}

	if len(ast.Types) > 0 {
		out = append(out, "## 1. 共用型別與值域定義", "", "| 型別名稱 | 定義與合法範圍 |", "| --- | --- |")
		for _, t := range ast.Types {
			desc := ""
			if t.Ref.IsNamed {
				desc = "別名 → `" + t.Ref.Name + "`"
			} else {
				s := t.Ref.Spec
				switch s.Kind {
				case TyInt:
					desc = explainFormatType(RType{Kind: TyInt, Min: s.Min, Max: s.Max})
				case TyDecimal:
					desc = fmt.Sprintf("定點數 (%s ~ %s，小數 %d 位)", s.MinRaw, s.MaxRaw, s.Scale)
				case TyStr:
					desc = explainFormatType(RType{Kind: TyStr, Min: s.Min, Max: s.Max})
				case TyBool:
					desc = explainFormatType(RType{Kind: TyBool})
				case TyDate:
					desc = explainFormatType(RType{Kind: TyDate})
				case TyEnum:
					desc = "列舉（" + strings.Join(s.Values, " / ") + "）"
				}
			}
			out = append(out, "| `"+explainEscCell(t.Name)+"` | "+explainEscCell(desc)+" |")
		}
		out = append(out, "")
	}

	secIdx := 1
	if len(ast.Types) > 0 {
		secIdx = 2
	}
	if len(ast.Rules) > 0 || len(ast.Transforms) > 0 {
		out = append(out, fmt.Sprintf("## %d. 商業規則與資料轉換", secIdx), "")
		secIdx++
		for _, r := range ast.Rules {
			explainUnitSection(r.Name, "檢核規則", r.Resolved, r.Requires, nil, nil, proofMap[r.Name], &out)
		}
		for _, tr := range ast.Transforms {
			explainUnitSection(tr.Name, "資料轉換", tr.ResolvedInputs, tr.Requires, tr.ResolvedOutputs, tr.Emits, proofMap[tr.Name], &out)
		}
	}

	if len(ast.Flows) > 0 {
		out = append(out, fmt.Sprintf("## %d. 狀態流程與安全保證", secIdx), "")
		for _, f := range ast.Flows {
			explainFlowSection(f, &out)
		}
	}

	return strings.TrimRight(strings.Join(out, "\n"), "\n") + "\n"
}
