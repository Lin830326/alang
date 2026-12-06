package alang

import (
	"fmt"
	"math"
	"regexp"
	"strconv"
	"strings"
)

type tokenKind int

const (
	tokLP tokenKind = iota
	tokRP
	tokAtom
	tokStr
	tokNum
	tokDec
)

type token struct {
	k    tokenKind
	v    string
	n    int64
	line int
	col  int
}

var (
	reInt     = regexp.MustCompile(`^-?\d+$`)
	reDecimal = regexp.MustCompile(`^-?\d+\.\d+$`)
	reIsoDate = regexp.MustCompile(`^\d{4}-\d{2}-\d{2}$`)
)

var macroHeads = map[string]bool{
	"macro": true, "defmacro": true, "define-syntax": true,
	"let-syntax": true, "quote": true, "quasiquote": true, "unquote": true,
}

var globalHeads = map[string]bool{
	"var": true, "set!": true, "global": true, "define": true, "setq": true,
}

type aritySpec struct {
	min int
	max int
}

var ops = map[string]aritySpec{
	"=": {2, 2}, "!=": {2, 2}, "<": {2, 2}, "<=": {2, 2}, ">": {2, 2}, ">=": {2, 2},
	"+": {2, 2}, "-": {2, 2}, "len": {1, 1}, "not": {1, 1}, "implies": {2, 2},
	"and": {2, math.MaxInt}, "or": {2, math.MaxInt}, "date": {1, 1},
	"trim": {1, 1}, "upper": {1, 1}, "lower": {1, 1}, "if": {3, 3},
	"date_diff": {2, 2}, "in": {2, math.MaxInt}, "min": {2, 2}, "max": {2, 2}, "abs": {1, 1},
}

func isSep(b byte) bool {
	return b == ' ' || b == '\t' || b == '\n' || b == '\r' ||
		b == '(' || b == ')' || b == '"' || b == ';' ||
		b == '\'' || b == '`' || b == ','
}

func tokenize(source string, diags *[]Diagnostic) []token {
	var tokens []token
	i := 0
	line := 1
	col := 1
	adv := func() byte {
		c := source[i]
		i++
		if c == '\n' {
			line++
			col = 1
		} else {
			col++
		}
		return c
	}

	for i < len(source) {
		c := source[i]
		if c == '\n' || c == ' ' || c == '\t' || c == '\r' {
			adv()
			continue
		}
		if c == ';' {
			for i < len(source) && source[i] != '\n' {
				adv()
			}
			continue
		}
		span := Span{Line: line, Col: col}
		if c == '(' || c == ')' {
			adv()
			k := tokLP
			if c == ')' {
				k = tokRP
			}
			tokens = append(tokens, token{k: k, v: string(c), line: span.Line, col: span.Col})
			continue
		}
		if c == '\'' || c == '`' || c == ',' {
			adv()
			*diags = append(*diags, makeDiag(
				"E_MACRO_FORBIDDEN", "top", span,
				"禁止使用 quote / quasiquote 符號 "+string(c)+"（本語言沒有巨集與程式碼即資料）",
				"刪除該符號；所有值都必須明確寫出", "error", nil,
			))
			continue
		}
		if c == '"' {
			adv()
			var sb strings.Builder
			closed := false
			for i < len(source) {
				ch := adv()
				if ch == '"' {
					closed = true
					break
				}
				if ch == '\\' {
					if i >= len(source) {
						break
					}
					e := adv()
					switch e {
					case 'n':
						sb.WriteByte('\n')
					case 't':
						sb.WriteByte('\t')
					case '"', '\\':
						sb.WriteByte(e)
					default:
						*diags = append(*diags, makeDiag("E_SYNTAX", "top", span, "字串內不支援的跳脫序列 \\"+string(e), `只支援 \n \t \" \\`, "error", nil))
						sb.WriteByte(e)
					}
					continue
				}
				sb.WriteByte(ch)
			}
			if !closed {
				*diags = append(*diags, makeDiag("E_SYNTAX", "top", span, "字串沒有結尾的雙引號", `補上結尾的 "`, "error", nil))
			}
			tokens = append(tokens, token{k: tokStr, v: sb.String(), line: span.Line, col: span.Col})
			continue
		}

		start := i
		for i < len(source) && !isSep(source[i]) {
			adv()
		}
		text := source[start:i]
		if reInt.MatchString(text) {
			n, err := strconv.ParseInt(text, 10, 64)
			if err != nil {
				*diags = append(*diags, makeDiag("E_SYNTAX", "top", span, "整數超出安全範圍："+text, "", "error", nil))
			}
			tokens = append(tokens, token{k: tokNum, v: text, n: n, line: span.Line, col: span.Col})
		} else if reDecimal.MatchString(text) {
			tokens = append(tokens, token{k: tokDec, v: text, line: span.Line, col: span.Col})
		} else {
			tokens = append(tokens, token{k: tokAtom, v: text, line: span.Line, col: span.Col})
		}
	}
	return tokens
}

func parseSExprs(tokens []token, diags *[]Diagnostic) []SExpr {
	pos := 0
	var parseOne func() (SExpr, bool)
	parseOne = func() (SExpr, bool) {
		tok := tokens[pos]
		pos++
		span := Span{Line: tok.line, Col: tok.col}
		switch tok.k {
		case tokAtom:
			return SExpr{Kind: SAtom, Str: tok.v, Span: span}, true
		case tokStr:
			return SExpr{Kind: SStr, Str: tok.v, Span: span}, true
		case tokNum:
			return SExpr{Kind: SNum, Num: tok.n, Span: span}, true
		case tokDec:
			return SExpr{Kind: SDec, Str: tok.v, Span: span}, true
		case tokRP:
			*diags = append(*diags, makeDiag("E_SYNTAX", "top", span, "多餘的右括號 )", "刪除多餘的 )", "error", nil))
			return SExpr{}, false
		default:
			var items []SExpr
			for pos < len(tokens) && tokens[pos].k != tokRP {
				if it, ok := parseOne(); ok {
					items = append(items, it)
				}
			}
			if pos >= len(tokens) {
				*diags = append(*diags, makeDiag("E_SYNTAX", "top", span, "這個左括號沒有對應的右括號", "補上缺少的 )", "error", nil))
			} else {
				pos++
			}
			return SExpr{Kind: SList, Items: items, Span: span}, true
		}
	}

	var out []SExpr
	for pos < len(tokens) {
		if sx, ok := parseOne(); ok {
			out = append(out, sx)
		}
	}
	return out
}

func headOf(sx SExpr) (string, bool) {
	if sx.Kind != SList || len(sx.Items) == 0 {
		return "", false
	}
	if sx.Items[0].Kind != SAtom {
		return "", false
	}
	return sx.Items[0].Str, true
}

func atomList(items []SExpr, unit, what string, diags *[]Diagnostic) []struct {
	name string
	span Span
} {
	var out []struct {
		name string
		span Span
	}
	for _, it := range items {
		if it.Kind != SAtom {
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, it.Span, "("+what+" ...) 內只能放名稱（不加引號的識別字）", "", "error", nil))
			continue
		}
		out = append(out, struct {
			name string
			span Span
		}{it.Str, it.Span})
	}
	return out
}

func parseTypeRef(sx SExpr, unit string, diags *[]Diagnostic) (TypeRef, bool) {
	if sx.Kind == SAtom {
		switch sx.Str {
		case "bool":
			return TypeRef{Spec: TypeSpec{Kind: TyBool}, Span: sx.Span}, true
		case "date":
			return TypeRef{Spec: TypeSpec{Kind: TyDate}, Span: sx.Span}, true
		case "int", "str", "decimal":
			hint := "寫成 (str 最小長度 最大長度)"
			if sx.Str == "int" {
				hint = "寫成 (int 最小值 最大值)"
			} else if sx.Str == "decimal" {
				hint = "寫成 (decimal 最小值 最大值 小數位數)"
			}
			*diags = append(*diags, makeDiag("E_TYPE_RANGE_REQUIRED", unit, sx.Span, sx.Str+" 必須明確寫出範圍", hint, "error", nil))
			return TypeRef{}, false
		default:
			return TypeRef{IsNamed: true, Name: sx.Str, Span: sx.Span}, true
		}
	}
	if sx.Kind == SList {
		h, ok := headOf(sx)
		if ok && (h == "int" || h == "str") {
			if len(sx.Items) != 3 || sx.Items[1].Kind != SNum || sx.Items[2].Kind != SNum {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, sx.Span, "("+h+" 最小 最大) 需要兩個整數", "", "error", nil))
				return TypeRef{}, false
			}
			k := TyInt
			if h == "str" {
				k = TyStr
			}
			return TypeRef{Spec: TypeSpec{Kind: k, Min: sx.Items[1].Num, Max: sx.Items[2].Num}, Span: sx.Span}, true
		}
		if ok && h == "decimal" {
			numRaw := func(x SExpr) (string, bool) {
				if x.Kind == SNum {
					return strconv.FormatInt(x.Num, 10), true
				}
				if x.Kind == SDec {
					return x.Str, true
				}
				return "", false
			}
			if len(sx.Items) != 4 || sx.Items[3].Kind != SNum {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, sx.Span, "(decimal 最小 最大 小數位數) 需要兩個數值與一個整數小數位數", "", "error", nil))
				return TypeRef{}, false
			}
			minRaw, okMin := numRaw(sx.Items[1])
			maxRaw, okMax := numRaw(sx.Items[2])
			if !okMin || !okMax {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, sx.Span, "(decimal 最小 最大 小數位數) 需要兩個數值與一個整數小數位數", "", "error", nil))
				return TypeRef{}, false
			}
			return TypeRef{Spec: TypeSpec{Kind: TyDecimal, MinRaw: minRaw, MaxRaw: maxRaw, Scale: int(sx.Items[3].Num)}, Span: sx.Span}, true
		}
		if ok && h == "enum" {
			var values []string
			for _, it := range sx.Items[1:] {
				if it.Kind != SStr {
					*diags = append(*diags, makeDiag("E_SYNTAX", unit, it.Span, "enum 的成員必須是雙引號字串", "", "error", nil))
					return TypeRef{}, false
				}
				values = append(values, it.Str)
			}
			return TypeRef{Spec: TypeSpec{Kind: TyEnum, Values: values}, Span: sx.Span}, true
		}
	}
	*diags = append(*diags, makeDiag("E_SYNTAX", unit, sx.Span, "無法辨識的型別寫法", `可用：bool、date、(int 最小 最大)、(str 最小長 最大長)、(enum "a" "b")、或已宣告的型別名`, "error", nil))
	return TypeRef{}, false
}

func parseExpr(sx SExpr, unit string, diags *[]Diagnostic) *Expr {
	switch sx.Kind {
	case SNum:
		return &Expr{Kind: ExprInt, Int: sx.Num, Span: sx.Span}
	case SDec:
		return &Expr{Kind: ExprDec, Str: sx.Str, Span: sx.Span}
	case SStr:
		return &Expr{Kind: ExprStr, Str: sx.Str, Span: sx.Span}
	case SAtom:
		if sx.Str == "true" {
			return &Expr{Kind: ExprBool, Bool: true, Span: sx.Span}
		}
		if sx.Str == "false" {
			return &Expr{Kind: ExprBool, Bool: false, Span: sx.Span}
		}
		return &Expr{Kind: ExprVar, Name: sx.Str, Span: sx.Span}
	case SList:
		h, ok := headOf(sx)
		if !ok {
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, sx.Span, "運算式必須是 (運算子 參數...)", "", "error", nil))
			return nil
		}
		if macroHeads[h] {
			*diags = append(*diags, makeDiag("E_MACRO_FORBIDDEN", unit, sx.Span, "禁止巨集："+h, "", "error", nil))
			return nil
		}
		arity, exists := ops[h]
		if !exists {
			*diags = append(*diags, makeDiag("E_UNKNOWN_OPERATOR", unit, sx.Span, "未知的運算子 "+h, "可用運算子：= != < <= > >= + - len trim upper lower if and or not implies date date_diff in min max abs", "error", nil))
			return nil
		}
		rawArgs := sx.Items[1:]
		if len(rawArgs) < arity.min || len(rawArgs) > arity.max {
			var hint string
			if (h == "+" || h == "-") && len(rawArgs) > 2 {
				hint = fmt.Sprintf("本語言的 %s 嚴格為二元，請改用巢狀寫法，例如 (%s a (%s b c))", h, h, h)
			}
			exp := strconv.Itoa(arity.min)
			if arity.min != arity.max {
				exp = fmt.Sprintf("%d 個以上", arity.min)
			}
			*diags = append(*diags, makeDiag("E_ARITY", unit, sx.Span, fmt.Sprintf("%s 需要 %s 個參數，實際 %d 個", h, exp, len(rawArgs)), hint, "error", nil))
			return nil
		}
		var args []*Expr
		bad := false
		for _, a := range rawArgs {
			if e := parseExpr(a, unit, diags); e != nil {
				args = append(args, e)
			} else {
				bad = true
			}
		}
		if bad {
			return nil
		}
		if h == "date" {
			if args[0].Kind != ExprStr || !reIsoDate.MatchString(args[0].Str) {
				*diags = append(*diags, makeDiag("E_BAD_DATE_LITERAL", unit, sx.Span, `(date "YYYY-MM-DD") 需要 ISO 日期字串字面量`, "", "error", nil))
				return nil
			}
		}
		return &Expr{Kind: ExprCall, Op: h, Args: args, Span: sx.Span}
	}
	return nil
}

func parseFieldDecls(item SExpr, what, unit string, diags *[]Diagnostic) []InputDecl {
	var out []InputDecl
	for _, entry := range item.Items[1:] {
		if entry.Kind != SList || len(entry.Items) != 2 || entry.Items[0].Kind != SAtom {
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, entry.Span, what+" 內每項必須是 (名稱 型別)", "", "error", nil))
			continue
		}
		if ref, ok := parseTypeRef(entry.Items[1], unit, diags); ok {
			out = append(out, InputDecl{Name: entry.Items[0].Str, Type: ref, Span: entry.Span})
		}
	}
	return out
}

func parseRequireClause(item SExpr, unit string, diags *[]Diagnostic) (RequireClause, bool) {
	if len(item.Items) != 3 || item.Items[2].Kind != SStr {
		*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, `(require <條件> "<錯誤碼>") 需要一個條件與一個字串錯誤碼`, "", "error", nil))
		return RequireClause{}, false
	}
	expr := parseExpr(item.Items[1], unit, diags)
	if expr == nil {
		return RequireClause{}, false
	}
	return RequireClause{Expr: expr, Code: item.Items[2].Str, Span: item.Span}, true
}

func parseRule(form SExpr, ast *ProgramAst, diags *[]Diagnostic) {
	if len(form.Items) < 2 || form.Items[1].Kind != SAtom {
		*diags = append(*diags, makeDiag("E_SYNTAX", "top", form.Span, "(rule <名稱> ...) 缺少名稱", "", "error", nil))
		return
	}
	unit := form.Items[1].Str
	rule := RuleDecl{Name: unit, Span: form.Span}
	sawInputs := false
	for _, item := range form.Items[2:] {
		h, ok := headOf(item)
		if !ok {
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "rule 內只允許 (inputs ...) 與 (require ...)", "", "error", nil))
			continue
		}
		switch h {
		case "inputs":
			if sawInputs {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "rule 只能有一個 (inputs ...)", "", "error", nil))
			}
			sawInputs = true
			rule.Inputs = append(rule.Inputs, parseFieldDecls(item, "inputs", unit, diags)...)
		case "require":
			if req, ok := parseRequireClause(item, unit, diags); ok {
				rule.Requires = append(rule.Requires, req)
			}
		default:
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "rule 內只允許 (inputs ...) 與 (require ...)，不認得 "+h, "", "error", nil))
		}
	}
	if !sawInputs {
		*diags = append(*diags, makeDiag("E_SYNTAX", unit, form.Span, "rule 必須宣告 (inputs ...)（沒有輸入也要寫 (inputs)）", "", "error", nil))
	}
	ast.Rules = append(ast.Rules, rule)
}

func parseTransform(form SExpr, ast *ProgramAst, diags *[]Diagnostic) {
	if len(form.Items) < 2 || form.Items[1].Kind != SAtom {
		*diags = append(*diags, makeDiag("E_SYNTAX", "top", form.Span, "(transform <名稱> ...) 缺少名稱", "", "error", nil))
		return
	}
	unit := form.Items[1].Str
	tr := TransformDecl{Name: unit, Span: form.Span}
	sawInputs, sawOutputs := false, false
	for _, item := range form.Items[2:] {
		h, ok := headOf(item)
		if !ok {
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "transform 內只允許 (inputs ...) (outputs ...) (require ...) (emit ...)", "", "error", nil))
			continue
		}
		switch h {
		case "inputs":
			if sawInputs {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "transform 只能有一個 (inputs ...)", "", "error", nil))
			}
			sawInputs = true
			tr.Inputs = append(tr.Inputs, parseFieldDecls(item, "inputs", unit, diags)...)
		case "outputs":
			if sawOutputs {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "transform 只能有一個 (outputs ...)", "", "error", nil))
			}
			sawOutputs = true
			tr.Outputs = append(tr.Outputs, parseFieldDecls(item, "outputs", unit, diags)...)
		case "require":
			if req, ok := parseRequireClause(item, unit, diags); ok {
				tr.Requires = append(tr.Requires, req)
			}
		case "emit":
			if len(item.Items) != 3 || item.Items[1].Kind != SAtom {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "(emit <欄位> <運算式>) 需要一個輸出欄位名與一個運算式", "", "error", nil))
				continue
			}
			if expr := parseExpr(item.Items[2], unit, diags); expr != nil {
				tr.Emits = append(tr.Emits, EmitClause{Field: item.Items[1].Str, Expr: expr, Span: item.Span})
			}
		default:
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "transform 內不認得 "+h, "", "error", nil))
		}
	}
	if !sawInputs {
		*diags = append(*diags, makeDiag("E_SYNTAX", unit, form.Span, "transform 必須宣告 (inputs ...)", "", "error", nil))
	}
	if !sawOutputs {
		*diags = append(*diags, makeDiag("E_SYNTAX", unit, form.Span, "transform 必須宣告 (outputs ...)", "", "error", nil))
	}
	ast.Transforms = append(ast.Transforms, tr)
}

func parseEdge(clause SExpr, unit string, diags *[]Diagnostic) (EdgeDecl, bool) {
	if len(clause.Items) < 3 || clause.Items[1].Kind != SAtom || clause.Items[2].Kind != SAtom {
		*diags = append(*diags, makeDiag("E_SYNTAX", unit, clause.Span, "(edge <來源狀態> <目標狀態> ...) 前兩項必須是狀態名", "", "error", nil))
		return EdgeDecl{}, false
	}
	edge := EdgeDecl{From: clause.Items[1].Str, To: clause.Items[2].Str, Span: clause.Span}
	hasAction := false
	for _, c := range clause.Items[3:] {
		h, ok := headOf(c)
		if !ok {
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, c.Span, "edge 內只允許 (action ...) (passes ...) (clears_gates ...) (clears_rules ...) (effects ...) (requires_rule ...) (uses_budget ...) (max_loops N)", "", "error", nil))
			continue
		}
		switch h {
		case "action":
			if len(c.Items) != 2 || c.Items[1].Kind != SStr {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, c.Span, `(action "<名稱>") 需要一個字串`, "", "error", nil))
			} else {
				edge.Action = c.Items[1].Str
				hasAction = true
			}
		case "passes":
			for _, it := range atomList(c.Items[1:], unit, "passes", diags) {
				edge.Passes = append(edge.Passes, it.name)
			}
		case "clears_gates":
			for _, it := range atomList(c.Items[1:], unit, "clears_gates", diags) {
				edge.ClearsGates = append(edge.ClearsGates, it.name)
			}
		case "clears_rules":
			for _, it := range atomList(c.Items[1:], unit, "clears_rules", diags) {
				edge.ClearsRules = append(edge.ClearsRules, it.name)
			}
		case "effects":
			for _, it := range atomList(c.Items[1:], unit, "effects", diags) {
				edge.Effects = append(edge.Effects, it.name)
			}
		case "requires_rule":
			for _, it := range atomList(c.Items[1:], unit, "requires_rule", diags) {
				edge.RequiresRules = append(edge.RequiresRules, it.name)
			}
		case "uses_budget":
			for _, it := range atomList(c.Items[1:], unit, "uses_budget", diags) {
				edge.UsesBudgets = append(edge.UsesBudgets, it.name)
			}
		case "max_loops":
			if len(c.Items) != 2 || c.Items[1].Kind != SNum {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, c.Span, "(max_loops N) 需要一個整數", "", "error", nil))
			} else {
				v := c.Items[1].Num
				edge.MaxLoops = &v
			}
		default:
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, c.Span, "edge 內不認得 "+h, "", "error", nil))
		}
	}
	if !hasAction {
		*diags = append(*diags, makeDiag("E_SYNTAX", unit, clause.Span, `edge 必須有 (action "<名稱>")`, "", "error", nil))
	}
	return edge, true
}

func parseFlow(form SExpr, ast *ProgramAst, diags *[]Diagnostic) {
	if len(form.Items) < 2 || form.Items[1].Kind != SAtom {
		*diags = append(*diags, makeDiag("E_SYNTAX", "top", form.Span, "(flow <名稱> ...) 缺少名稱", "", "error", nil))
		return
	}
	unit := form.Items[1].Str
	flow := FlowDecl{Name: unit, StateSpans: map[string]Span{}, Span: form.Span}
	seen := map[string]bool{}
	for _, clause := range form.Items[2:] {
		h, ok := headOf(clause)
		if !ok {
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, clause.Span, "flow 內每個子句必須是 (關鍵字 ...)", "", "error", nil))
			continue
		}
		if h == "states" || h == "ends" || h == "effects" || h == "gates" || h == "start" {
			if seen[h] {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, clause.Span, "("+h+" ...) 只能出現一次", "", "error", nil))
			}
			seen[h] = true
		}
		args := clause.Items[1:]
		switch h {
		case "states":
			for _, n := range atomList(args, unit, "states", diags) {
				flow.States = append(flow.States, n.name)
				flow.StateSpans[n.name] = n.span
			}
		case "ends":
			for _, n := range atomList(args, unit, "ends", diags) {
				flow.Ends = append(flow.Ends, n.name)
			}
		case "effects":
			for _, n := range atomList(args, unit, "effects", diags) {
				flow.Effects = append(flow.Effects, n.name)
			}
		case "gates":
			for _, n := range atomList(args, unit, "gates", diags) {
				flow.Gates = append(flow.Gates, n.name)
			}
		case "budget":
			if len(clause.Items) != 3 || clause.Items[1].Kind != SAtom || clause.Items[2].Kind != SNum {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, clause.Span, "(budget <名稱> <次數>) 需要一個名稱與一個整數", "", "error", nil))
			} else {
				flow.Budgets = append(flow.Budgets, BudgetDecl{Name: clause.Items[1].Str, Limit: clause.Items[2].Num, Span: clause.Span})
			}
		case "start":
			names := atomList(args, unit, "start", diags)
			if len(names) != 1 {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, clause.Span, "(start <狀態>) 需要剛好一個狀態", "", "error", nil))
			} else {
				flow.Start = names[0].name
			}
		case "require_gate":
			names := atomList(args, unit, "require_gate", diags)
			if len(names) != 2 {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, clause.Span, "(require_gate <副作用> <閘門>) 需要兩個名稱", "", "error", nil))
			} else {
				flow.RequireGates = append(flow.RequireGates, RequireGate{Effect: names[0].name, Gate: names[1].name, Span: clause.Span})
			}
		case "require_rule":
			names := atomList(args, unit, "require_rule", diags)
			if len(names) != 2 {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, clause.Span, "(require_rule <副作用> <規則>) 需要兩個名稱", "", "error", nil))
			} else {
				flow.RequireRules = append(flow.RequireRules, RequireRule{Effect: names[0].name, Rule: names[1].name, Span: clause.Span})
			}
		case "edge":
			if edge, ok := parseEdge(clause, unit, diags); ok {
				flow.Edges = append(flow.Edges, edge)
			}
		default:
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, clause.Span, "flow 內不認得 "+h, "", "error", nil))
		}
	}
	if !seen["states"] {
		*diags = append(*diags, makeDiag("E_SYNTAX", unit, form.Span, "flow 缺少 (states ...)", "", "error", nil))
	}
	if !seen["start"] {
		*diags = append(*diags, makeDiag("E_SYNTAX", unit, form.Span, "flow 缺少 (start ...)", "", "error", nil))
	}
	if !seen["ends"] {
		*diags = append(*diags, makeDiag("E_SYNTAX", unit, form.Span, "flow 缺少 (ends ...)", "", "error", nil))
	}
	ast.Flows = append(ast.Flows, flow)
}

func ParseProgram(source string) (ProgramAst, []Diagnostic) {
	var diags []Diagnostic
	forms := parseSExprs(tokenize(source, &diags), &diags)
	ast := ProgramAst{}

	for _, form := range forms {
		h, ok := headOf(form)
		if !ok {
			diags = append(diags, makeDiag("E_UNKNOWN_TOPLEVEL", "top", form.Span, "頂層只能是 (module ...) (type ...) (rule ...) (transform ...) (flow ...)", "", "error", nil))
			continue
		}
		if macroHeads[h] {
			diags = append(diags, makeDiag("E_MACRO_FORBIDDEN", "top", form.Span, "禁止巨集："+h, "改成明確寫出每一條 rule / transform / flow，不要用程式碼產生程式碼", "error", nil))
			continue
		}
		if globalHeads[h] {
			diags = append(diags, makeDiag("E_GLOBAL_STATE_FORBIDDEN", "top", form.Span, "禁止全域可變狀態："+h, "把值改成 rule / transform 的 (inputs ...) 參數，或 flow 的狀態", "error", nil))
			continue
		}
		switch h {
		case "module":
			if len(form.Items) != 2 || (form.Items[1].Kind != SStr && form.Items[1].Kind != SAtom) {
				diags = append(diags, makeDiag("E_SYNTAX", "top", form.Span, `(module "名稱") 需要一個名稱`, "", "error", nil))
			} else {
				ast.Module = form.Items[1].Str
			}
		case "type":
			if len(form.Items) != 3 || form.Items[1].Kind != SAtom {
				diags = append(diags, makeDiag("E_SYNTAX", "top", form.Span, "(type <名稱> <型別>) 格式錯誤", "", "error", nil))
				continue
			}
			if ref, ok := parseTypeRef(form.Items[2], form.Items[1].Str, &diags); ok {
				ast.Types = append(ast.Types, TypeDecl{Name: form.Items[1].Str, Ref: ref, Span: form.Span})
			}
		case "rule":
			parseRule(form, &ast, &diags)
		case "transform":
			parseTransform(form, &ast, &diags)
		case "flow":
			parseFlow(form, &ast, &diags)
		default:
			diags = append(diags, makeDiag("E_UNKNOWN_TOPLEVEL", "top", form.Span, "未知的頂層形式 "+h, "頂層只能是 module / type / rule / transform / flow", "error", nil))
		}
	}
	return ast, diags
}
