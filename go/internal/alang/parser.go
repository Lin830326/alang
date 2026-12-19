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
	reSha256  = regexp.MustCompile(`^[0-9a-fA-F]{64}$`)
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
	"+": {2, math.MaxInt}, "-": {2, 2}, "len": {1, 1}, "not": {1, 1}, "implies": {2, 2},
	"and": {2, math.MaxInt}, "or": {2, math.MaxInt}, "date": {1, 1},
	"trim": {1, 1}, "upper": {1, 1}, "lower": {1, 1}, "if": {3, 3},
	"date_diff": {2, 2}, "in": {2, math.MaxInt}, "min": {2, 2}, "max": {2, 2}, "abs": {1, 1},
	// A-Lang Ω 擴充算子
	"get": {2, 2}, "record_lit": {2, math.MaxInt}, "scale_mul": {4, 4},
	"let": {2, 3}, "mul_bounded": {2, 2},
	"opinion": {4, 4}, "belief": {1, 1}, "disbelief": {1, 1}, "uncertainty": {1, 1},
	"expected_prob": {1, 1}, "consensus": {2, 2}, "decay": {2, 2},
	"promote_quorum": {4, 4}, "promote_verified": {2, 2},
	// A-Lang Ω v2 向量代數與有界量詞算子
	"vec_lit": {1, math.MaxInt}, "at": {2, 2}, "vec_sum": {1, 1},
	"vec_map_sum": {2, 2}, "forall_vec": {3, 3}, "exists_vec": {3, 3},
}

func isSep(b byte) bool {
	return b == ' ' || b == '\t' || b == '\n' || b == '\r' ||
		b == '(' || b == ')' || b == '"' || b == ';' ||
		b == '\'' || b == '`' || b == ','
}

func tokenize(source string, diags *[]Diagnostic) []token {
	// 容忍 Windows PowerShell Set-Content -Encoding UTF8 預設附帶的 UTF-8 BOM
	source = strings.TrimPrefix(source, "\uFEFF")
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
		if c == 0x1a {
			adv()
			*diags = append(*diags, makeDiag(
				"E_SYNTAX", "top", span,
				"原始碼禁止包含控制字元 Ctrl-Z (0x1a)",
				"移除不可見的控制字元 0x1a", "error", nil,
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
				if ch == 0x1a {
					*diags = append(*diags, makeDiag(
						"E_SYNTAX", "top", span,
						"字串字面量禁止包含控制字元 Ctrl-Z (0x1a)",
						"移除字串中的控制字元 0x1a", "error", nil,
					))
					continue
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

const (
	// MaxParseNestingDepth 為 S-expression 括號最大巢狀深度上限，防止惡意深度括號造成堆疊溢位（CORE-10）。
	MaxParseNestingDepth = 512
)

func parseSExprs(tokens []token, diags *[]Diagnostic) []SExpr {
	pos := 0
	depthExceeded := false
	var parseOne func(depth int) (SExpr, bool)
	parseOne = func(depth int) (SExpr, bool) {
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
			nextDepth := depth + 1
			if nextDepth > MaxParseNestingDepth {
				if !depthExceeded {
					depthExceeded = true
					*diags = append(*diags, makeDiag("E_PARSE_DEPTH_EXCEEDED", "top", span,
						fmt.Sprintf("S-expression 括號巢狀深度超過上限 %d", MaxParseNestingDepth),
						"簡化過深之巢狀運算式或將規格拆分為多個較小單元", "error",
						map[string]any{"max_depth": MaxParseNestingDepth}))
				}
				// 以純迭代跳過過深括號區塊（零遞迴堆疊消耗）
				bal := 1
				for pos < len(tokens) && bal > 0 {
					if tokens[pos].k == tokLP {
						bal++
					} else if tokens[pos].k == tokRP {
						bal--
					}
					pos++
				}
				return SExpr{}, false
			}
			var items []SExpr
			for pos < len(tokens) && tokens[pos].k != tokRP {
				if it, ok := parseOne(nextDepth); ok {
					items = append(items, it)
				}
				if depthExceeded {
					// 跳出剩餘未解析內容避免產生連鎖誤報
					pos = len(tokens)
					return SExpr{}, false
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
	for pos < len(tokens) && !depthExceeded {
		if sx, ok := parseOne(0); ok {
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
			return TypeRef{Spec: TypeSpec{Kind: TyBool}, Epistemic: EpGrounded, Span: sx.Span}, true
		case "date":
			return TypeRef{Spec: TypeSpec{Kind: TyDate}, Epistemic: EpGrounded, Span: sx.Span}, true
		case "opinion":
			return TypeRef{Spec: TypeSpec{Kind: TyOpinion}, Epistemic: EpGrounded, Span: sx.Span}, true
		case "int", "str", "decimal", "vec", "record":
			hint := "寫成 (str 最小長度 最大長度)"
			switch sx.Str {
			case "int":
				hint = "寫成 (int 最小值 最大值)"
			case "decimal":
				hint = "寫成 (decimal 最小值 最大值 小數位數)"
			case "vec":
				hint = "寫成 (vec 元素型別 最小長度 最大長度)"
			case "record":
				hint = "寫成 (record (欄位1 型別1) ...)"
			}
			*diags = append(*diags, makeDiag("E_TYPE_RANGE_REQUIRED", unit, sx.Span, sx.Str+" 必須明確寫出範圍或欄位", hint, "error", nil))
			return TypeRef{}, false
		default:
			return TypeRef{IsNamed: true, Name: sx.Str, Epistemic: EpGrounded, Span: sx.Span}, true
		}
	}
	if sx.Kind == SList {
		h, ok := headOf(sx)
		if ok {
			// 認知等級包裝型別語法：(claim T) / (untrusted T) / (verified T) / (grounded T) / (axiom T)
			if ep, isEp := ParseEpistemicLevel(h); isEp {
				if len(sx.Items) != 2 {
					*diags = append(*diags, makeDiag("E_SYNTAX", unit, sx.Span, "("+h+" <型別>) 需要剛好一個內部型別", "", "error", nil))
					return TypeRef{}, false
				}
				inner, okIn := parseTypeRef(sx.Items[1], unit, diags)
				if !okIn {
					return TypeRef{}, false
				}
				inner.Epistemic = ep
				inner.ExplicitEpistemic = true
				return inner, true
			}
		}
		if ok && (h == "int" || h == "str") {
			if len(sx.Items) != 3 || sx.Items[1].Kind != SNum || sx.Items[2].Kind != SNum {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, sx.Span, "("+h+" 最小 最大) 需要兩個整數", "", "error", nil))
				return TypeRef{}, false
			}
			k := TyInt
			if h == "str" {
				k = TyStr
			}
			return TypeRef{Spec: TypeSpec{Kind: k, Min: sx.Items[1].Num, Max: sx.Items[2].Num}, Epistemic: EpGrounded, Span: sx.Span}, true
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
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, sx.Span, "(decimal 最小 最大 小數位數) 需要兩個數值與一個整數小數位數", "例如：(decimal 0.00 10000.00 2)", "error", nil))
				return TypeRef{}, false
			}
			minRaw, okMin := numRaw(sx.Items[1])
			maxRaw, okMax := numRaw(sx.Items[2])
			if !okMin || !okMax {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, sx.Span, "(decimal 最小 最大 小數位數) 需要兩個數值與一個整數小數位數", "", "error", nil))
				return TypeRef{}, false
			}
			return TypeRef{Spec: TypeSpec{Kind: TyDecimal, MinRaw: minRaw, MaxRaw: maxRaw, Scale: int(sx.Items[3].Num)}, Epistemic: EpGrounded, Span: sx.Span}, true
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
			return TypeRef{Spec: TypeSpec{Kind: TyEnum, Values: values}, Epistemic: EpGrounded, Span: sx.Span}, true
		}
		if ok && h == "record" {
			if len(sx.Items) < 2 {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, sx.Span, "(record (欄位 型別) ...) 至少需要一個欄位", "", "error", nil))
				return TypeRef{}, false
			}
			var fields []RecordFieldSpec
			for _, f := range sx.Items[1:] {
				if f.Kind != SList || len(f.Items) != 2 || f.Items[0].Kind != SAtom {
					*diags = append(*diags, makeDiag("E_SYNTAX", unit, f.Span, "record 內每項必須是 (欄位名 型別)", "", "error", nil))
					return TypeRef{}, false
				}
				ft, okF := parseTypeRef(f.Items[1], unit, diags)
				if !okF {
					return TypeRef{}, false
				}
				fields = append(fields, RecordFieldSpec{Name: f.Items[0].Str, Type: ft, Span: f.Span})
			}
			return TypeRef{Spec: TypeSpec{Kind: TyRecord, Fields: fields}, Epistemic: EpGrounded, Span: sx.Span}, true
		}
		if ok && h == "vec" {
			if len(sx.Items) != 4 || sx.Items[2].Kind != SNum || sx.Items[3].Kind != SNum {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, sx.Span, "(vec 元素型別 最小長 最大長) 需要一個元素型別與兩個整數長度界限", "", "error", nil))
				return TypeRef{}, false
			}
			elemRef, okE := parseTypeRef(sx.Items[1], unit, diags)
			if !okE {
				return TypeRef{}, false
			}
			return TypeRef{Spec: TypeSpec{Kind: TyVec, Elem: &elemRef, Min: sx.Items[2].Num, Max: sx.Items[3].Num}, Epistemic: EpGrounded, Span: sx.Span}, true
		}
	}
	*diags = append(*diags, makeDiag("E_SYNTAX", unit, sx.Span, "無法辨識的型別寫法", `可用：bool、date、opinion、(int 最小 最大)、(decimal 最小 最大 小數位)、(str 最小長 最大長)、(enum "a" "b")、(record ...)、(vec ...)、或已宣告的型別名`, "error", nil))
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
			hint := "可用運算子：= != < <= > >= + - mul_bounded let len trim upper lower if and or not implies date date_diff in min max abs get record_lit scale_mul opinion belief disbelief uncertainty expected_prob consensus decay promote_quorum promote_verified vec_lit at vec_sum vec_map_sum forall_vec exists_vec"
			if h == "*" {
				hint = "不支援無界乘法 (* a b)；有界變數相乘請改寫為 (mul_bounded a b)，變數乘常數比例請改寫為 (scale_mul 變數 分子 分母 round_half_even)"
			}
			*diags = append(*diags, makeDiag("E_UNKNOWN_OPERATOR", unit, sx.Span, "未知的運算子 "+h, hint, "error", nil))
			return nil
		}
		rawArgs := sx.Items[1:]
		if len(rawArgs) < arity.min || len(rawArgs) > arity.max {
			var hint string
			if h == "-" && len(rawArgs) > 2 {
				hint = fmt.Sprintf("本語言的 %s 嚴格為二元，請改用巢狀寫法，例如 (%s a (%s b c))", h, h, h)
			} else if h == "scale_mul" {
				hint = "寫成 (scale_mul 數值 分子整數 分母整數 round_floor|round_ceil|round_half_even)"
			} else if h == "let" {
				hint = "寫成 (let ((x 運算式1) (y 運算式2)) 主體運算式)"
			} else if h == "mul_bounded" {
				hint = "寫成 (mul_bounded 左運算元 右運算元)"
			}
			exp := strconv.Itoa(arity.min)
			if arity.min != arity.max {
				exp = fmt.Sprintf("%d 個以上", arity.min)
			}
			*diags = append(*diags, makeDiag("E_ARITY", unit, sx.Span, fmt.Sprintf("%s 需要 %s 個參數，實際 %d 個", h, exp, len(rawArgs)), hint, "error", nil))
			return nil
		}

		// 特殊語法結構算子
		switch h {
		case "let":
			type letPair struct {
				name string
				val  *Expr
				span Span
			}
			var pairs []letPair
			var bodySx SExpr
			if len(rawArgs) == 3 {
				if rawArgs[0].Kind != SAtom {
					*diags = append(*diags, makeDiag("E_SYNTAX", unit, rawArgs[0].Span, "(let <變數名> <值> <主體>) 第 1 個參數必須是變數名稱識別字", "或使用標準寫法 (let ((x 值)) 主體)", "error", nil))
					return nil
				}
				ve := parseExpr(rawArgs[1], unit, diags)
				if ve == nil {
					return nil
				}
				pairs = append(pairs, letPair{name: rawArgs[0].Str, val: ve, span: sx.Span})
				bodySx = rawArgs[2]
			} else {
				bindList := rawArgs[0]
				bodySx = rawArgs[1]
				if bindList.Kind != SList || len(bindList.Items) == 0 {
					*diags = append(*diags, makeDiag("E_SYNTAX", unit, bindList.Span, "(let ((變數 值) ...) 主體) 至少需要一個區域綁定", "例如：(let ((subtotal (+ a b))) (> subtotal 0))", "error", nil))
					return nil
				}
				if len(bindList.Items) == 2 && bindList.Items[0].Kind == SAtom {
					ve := parseExpr(bindList.Items[1], unit, diags)
					if ve == nil {
						return nil
					}
					pairs = append(pairs, letPair{name: bindList.Items[0].Str, val: ve, span: bindList.Span})
				} else {
					seen := make(map[string]bool, len(bindList.Items))
					bad := false
					for _, item := range bindList.Items {
						if item.Kind != SList || len(item.Items) != 2 || item.Items[0].Kind != SAtom {
							*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "let 每個綁定必須是 (變數名 運算式)", "例如：(let ((x (+ a b)) (y (+ x 1))) (> y 0))", "error", nil))
							bad = true
							continue
						}
						vname := item.Items[0].Str
						if seen[vname] {
							*diags = append(*diags, makeDiag("E_DUPLICATE", unit, item.Span, "let 同一綁定區塊內重複定義變數 "+vname, "為每個綁定使用不同變數名稱，或改用巢狀 (let ...)", "error", nil))
							bad = true
							continue
						}
						seen[vname] = true
						ve := parseExpr(item.Items[1], unit, diags)
						if ve == nil {
							bad = true
							continue
						}
						pairs = append(pairs, letPair{name: vname, val: ve, span: item.Span})
					}
					if bad {
						return nil
					}
				}
			}
			bodyExpr := parseExpr(bodySx, unit, diags)
			if bodyExpr == nil {
				return nil
			}
			cur := bodyExpr
			for i := len(pairs) - 1; i >= 0; i-- {
				sp := pairs[i].span
				if i == 0 {
					sp = sx.Span
				}
				cur = &Expr{Kind: ExprCall, Op: "let", Name: pairs[i].name, Args: []*Expr{pairs[i].val, cur}, Span: sp}
			}
			return cur

		case "get":
			recExpr := parseExpr(rawArgs[0], unit, diags)
			if recExpr == nil {
				return nil
			}
			if rawArgs[1].Kind != SAtom {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, rawArgs[1].Span, "(get <record> <欄位名>) 第 2 個參數必須是欄位名稱識別字", "", "error", nil))
				return nil
			}
			return &Expr{Kind: ExprCall, Op: "get", Name: rawArgs[1].Str, Args: []*Expr{recExpr}, Span: sx.Span}

		case "record_lit":
			if rawArgs[0].Kind != SAtom {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, rawArgs[0].Span, "(record_lit <型別名> (欄位 值)...) 第 1 個參數必須是型別名稱", "", "error", nil))
				return nil
			}
			var fnames []string
			var fargs []*Expr
			bad := false
			for _, pair := range rawArgs[1:] {
				if pair.Kind != SList || len(pair.Items) != 2 || pair.Items[0].Kind != SAtom {
					*diags = append(*diags, makeDiag("E_SYNTAX", unit, pair.Span, "record_lit 每個欄位必須是 (欄位名 運算式)", "", "error", nil))
					bad = true
					continue
				}
				ve := parseExpr(pair.Items[1], unit, diags)
				if ve == nil {
					bad = true
					continue
				}
				fnames = append(fnames, pair.Items[0].Str)
				fargs = append(fargs, ve)
			}
			if bad {
				return nil
			}
			return &Expr{Kind: ExprCall, Op: "record_lit", Name: rawArgs[0].Str, FieldNames: fnames, Args: fargs, Span: sx.Span}

		case "scale_mul":
			v0 := parseExpr(rawArgs[0], unit, diags)
			v1 := parseExpr(rawArgs[1], unit, diags)
			v2 := parseExpr(rawArgs[2], unit, diags)
			if v0 == nil || v1 == nil || v2 == nil {
				return nil
			}
			if rawArgs[3].Kind != SAtom {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, rawArgs[3].Span, "scale_mul 第 4 參數必須是捨入模式（round_floor | round_ceil | round_half_even）", "", "error", nil))
				return nil
			}
			mode := rawArgs[3].Str
			if mode != "round_floor" && mode != "round_ceil" && mode != "round_half_even" {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, rawArgs[3].Span, "不支援的捨入模式 "+mode, "僅允許 round_floor、round_ceil 或 round_half_even", "error", nil))
				return nil
			}
			return &Expr{Kind: ExprCall, Op: "scale_mul", Args: []*Expr{v0, v1, v2}, RoundMode: mode, Span: sx.Span}

		case "vec_lit":
			elemRef, okE := parseTypeRef(rawArgs[0], unit, diags)
			if !okE {
				return nil
			}
			var elemArgs []*Expr
			bad := false
			for _, a := range rawArgs[1:] {
				if e := parseExpr(a, unit, diags); e != nil {
					elemArgs = append(elemArgs, e)
				} else {
					bad = true
				}
			}
			if bad {
				return nil
			}
			return &Expr{Kind: ExprCall, Op: "vec_lit", VecElemRef: &elemRef, Args: elemArgs, Span: sx.Span}

		case "vec_map_sum":
			vecExpr := parseExpr(rawArgs[0], unit, diags)
			if vecExpr == nil {
				return nil
			}
			if rawArgs[1].Kind != SAtom {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, rawArgs[1].Span, "(vec_map_sum <vec> <欄位名>) 第 2 個參數必須是欄位名稱識別字", "", "error", nil))
				return nil
			}
			return &Expr{Kind: ExprCall, Op: "vec_map_sum", Name: rawArgs[1].Str, Args: []*Expr{vecExpr}, Span: sx.Span}

		case "forall_vec", "exists_vec":
			if rawArgs[0].Kind != SAtom {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, rawArgs[0].Span, "("+h+" <變數名> <vec> <布林條件>) 第 1 個參數必須是變數名稱識別字", "", "error", nil))
				return nil
			}
			vecExpr := parseExpr(rawArgs[1], unit, diags)
			bodyExpr := parseExpr(rawArgs[2], unit, diags)
			if vecExpr == nil || bodyExpr == nil {
				return nil
			}
			return &Expr{Kind: ExprCall, Op: h, Name: rawArgs[0].Str, Args: []*Expr{vecExpr, bodyExpr}, Span: sx.Span}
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
			if args[0].Kind != ExprStr {
				*diags = append(*diags, makeDiag("E_BAD_DATE_LITERAL", unit, sx.Span, `(date "YYYY-MM-DD") 需要 ISO 日期字串字面量`, "", "error", nil))
				return nil
			}
			if _, ok := ParseIsoDateDays(args[0].Str); !ok {
				*diags = append(*diags, makeDiag("E_BAD_DATE_LITERAL", unit, sx.Span, `(date "YYYY-MM-DD") 需要合法的 ISO 西曆日期（年份 0001..9999 且為真實存在之月日）`, "", "error", nil))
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
		if entry.Kind != SList || (len(entry.Items) != 2 && len(entry.Items) != 3) || entry.Items[0].Kind != SAtom {
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, entry.Span, what+" 內每項必須是 (名稱 型別) 或 (名稱 型別 (epistemic 等級))", "", "error", nil))
			continue
		}
		ref, ok := parseTypeRef(entry.Items[1], unit, diags)
		if !ok {
			continue
		}
		ep := ref.Epistemic
		explicitEp := ref.ExplicitEpistemic
		if len(entry.Items) == 3 {
			meta := entry.Items[2]
			mh, okM := headOf(meta)
			if !okM || mh != "epistemic" || len(meta.Items) != 2 || meta.Items[1].Kind != SAtom {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, meta.Span, "欄位修飾子只允許 (epistemic axiom|verified|grounded|claim|untrusted)", "", "error", nil))
				continue
			}
			parsedEp, validEp := ParseEpistemicLevel(meta.Items[1].Str)
			if !validEp {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, meta.Items[1].Span, "未知的 epistemic 等級 "+meta.Items[1].Str, "僅允許 axiom、verified、grounded、claim、untrusted", "error", nil))
				continue
			}
			ep = parsedEp
			explicitEp = true
			ref.Epistemic = ep
			ref.ExplicitEpistemic = true
		}
		out = append(out, InputDecl{Name: entry.Items[0].Str, Type: ref, Epistemic: ep, ExplicitEpistemic: explicitEp, Span: entry.Span})
	}
	return out
}

func sanitizeAutoCodeIdent(s string) string {
	var sb strings.Builder
	for i := 0; i < len(s); i++ {
		c := s[i]
		if (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') {
			if c >= 'a' && c <= 'z' {
				c = c - 'a' + 'A'
			}
			sb.WriteByte(c)
		} else {
			sb.WriteByte('_')
		}
	}
	out := strings.Trim(sb.String(), "_")
	if out == "" {
		return "CLAUSE"
	}
	return out
}

func parseRequireClause(item SExpr, keyword, unit string, autoSeq int, diags *[]Diagnostic) (RequireClause, bool) {
	if len(item.Items) < 2 {
		*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, fmt.Sprintf(`(%s <條件> ["<錯誤碼>"] [(note "...")] [(author "...")]) 格式錯誤`, keyword), fmt.Sprintf(`正確寫法：(%s (<= x 100) "E_CAP" (note "說明"))`, keyword), "error", nil))
		return RequireClause{}, false
	}
	expr := parseExpr(item.Items[1], unit, diags)
	if expr == nil {
		return RequireClause{}, false
	}
	var code string
	extraStart := 2
	if len(item.Items) >= 3 && item.Items[2].Kind == SStr {
		code = item.Items[2].Str
		extraStart = 3
	} else if len(item.Items) == 2 || (len(item.Items) >= 3 && item.Items[2].Kind == SList) {
		// 零摩擦推導：省略錯誤碼字串時自動產生確定性錯誤碼，減少 AI 語法摸索輪次
		code = fmt.Sprintf("E_%s_%d", sanitizeAutoCodeIdent(unit), autoSeq)
		extraStart = 2
	} else {
		*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, fmt.Sprintf(`(%s <條件> "<錯誤碼>" [(note "...")] [(author "...")]) 錯誤碼必須是雙引號字串`, keyword), fmt.Sprintf(`請加上雙引號錯誤碼，例如：(%s (<條件>) "E_RULE_%d")`, keyword, autoSeq), "error", nil))
		return RequireClause{}, false
	}
	req := RequireClause{Expr: expr, Code: code, Span: item.Span}
	for _, extra := range item.Items[extraStart:] {
		eh, okE := headOf(extra)
		if !okE || len(extra.Items) != 2 || extra.Items[1].Kind != SStr {
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, extra.Span, keyword+" 附加中繼資訊只允許 (note \"...\") 或 (author \"...\")", "", "error", nil))
			continue
		}
		switch eh {
		case "note":
			req.Note = extra.Items[1].Str
		case "author":
			req.Author = extra.Items[1].Str
		default:
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, extra.Span, "不認得的附加欄位 "+eh, "", "error", nil))
		}
	}
	return req, true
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
		case "inputs", "in":
			if sawInputs {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "rule 只能有一個 (inputs ...)", "", "error", nil))
			}
			sawInputs = true
			rule.Inputs = append(rule.Inputs, parseFieldDecls(item, "inputs", unit, diags)...)
		case "require", "assert", "check":
			if req, ok := parseRequireClause(item, "require", unit, len(rule.Requires)+1, diags); ok {
				rule.Requires = append(rule.Requires, req)
			}
		default:
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "rule 內只允許 (inputs ...) 與 (require ...)，不認得 "+h, `可用子句：(inputs (x (int 0 100))) 與 (require (<= x 50) "E_CAP")`, "error", nil))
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
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "transform 內只允許 (inputs ...) (outputs ...) (require ...) (emit ...) (ensures ...)", "", "error", nil))
			continue
		}
		switch h {
		case "inputs", "in":
			if sawInputs {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "transform 只能有一個 (inputs ...)", "", "error", nil))
			}
			sawInputs = true
			tr.Inputs = append(tr.Inputs, parseFieldDecls(item, "inputs", unit, diags)...)
		case "outputs", "out":
			if sawOutputs {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "transform 只能有一個 (outputs ...)", "", "error", nil))
			}
			sawOutputs = true
			tr.Outputs = append(tr.Outputs, parseFieldDecls(item, "outputs", unit, diags)...)
		case "require", "assert", "check":
			if req, ok := parseRequireClause(item, "require", unit, len(tr.Requires)+1, diags); ok {
				tr.Requires = append(tr.Requires, req)
			}
		case "ensures", "ensure":
			if ens, ok := parseRequireClause(item, "ensures", unit, len(tr.Ensures)+1, diags); ok {
				tr.Ensures = append(tr.Ensures, ens)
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
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "transform 內不認得 "+h, "可用子句：inputs / outputs / require / emit / ensures", "error", nil))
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

func parseMemory(form SExpr, ast *ProgramAst, diags *[]Diagnostic) {
	if len(form.Items) < 2 || form.Items[1].Kind != SAtom {
		*diags = append(*diags, makeDiag("E_SYNTAX", "top", form.Span, "(memory <名稱> ...) 缺少名稱", "", "error", nil))
		return
	}
	unit := form.Items[1].Str
	mem := MemoryDecl{Name: unit, Evolution: "tighten", ParentHash: "genesis", Span: form.Span}
	sawInputs := false
	for _, item := range form.Items[2:] {
		h, ok := headOf(item)
		if !ok {
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "memory 內每個子句必須是 (關鍵字 ...)", "", "error", nil))
			continue
		}
		switch h {
		case "epoch":
			if len(item.Items) != 2 || item.Items[1].Kind != SNum {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "(epoch <非負整數>) 格式錯誤", `例如：(epoch 1)`, "error", nil))
			} else {
				mem.Epoch = item.Items[1].Num
			}
		case "parent_hash", "parent":
			if len(item.Items) != 2 || item.Items[1].Kind != SStr {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, `(parent_hash "<雜湊字串>") 格式錯誤`, `例如：(parent_hash "genesis")`, "error", nil))
			} else {
				mem.ParentHash = item.Items[1].Str
			}
		case "evolution", "evo":
			if len(item.Items) != 2 || item.Items[1].Kind != SAtom {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "(evolution tighten|relax|invariant) 格式錯誤", `例如：(evolution tighten)`, "error", nil))
			} else {
				mem.Evolution = item.Items[1].Str
			}
		case "inputs", "in":
			if sawInputs {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "memory 只能有一個 (inputs ...)", "", "error", nil))
			}
			sawInputs = true
			mem.Inputs = append(mem.Inputs, parseFieldDecls(item, "inputs", unit, diags)...)
		case "invariant", "require", "assert", "check":
			if inv, ok := parseRequireClause(item, "invariant", unit, len(mem.Invariants)+1, diags); ok {
				mem.Invariants = append(mem.Invariants, inv)
			}
		default:
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "memory 內不認得 "+h, `可用子句：(epoch 1) (parent_hash "genesis") (evolution tighten) (inputs ...) (invariant <條件> "<錯誤碼>")`, "error", nil))
		}
	}
	if !sawInputs {
		*diags = append(*diags, makeDiag("E_SYNTAX", unit, form.Span, "memory 必須宣告 (inputs ...)", `例如：(inputs (cap (int 0 100000)))`, "error", nil))
	}
	ast.Memories = append(ast.Memories, mem)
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
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, c.Span, "edge 內只允許 (action ...) (passes ...) (clears_gates ...) (clears_rules ...) (clears_memories ...) (effects ...) (requires_rule ...) (requires_memory ...) (uses_budget ...) (max_loops N)", "", "error", nil))
			continue
		}
		switch h {
		case "action":
			if len(c.Items) != 2 || c.Items[1].Kind != SStr {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, c.Span, `(action "<名稱>") 需要一個字串`, "", "error", nil))
			} else if strings.TrimSpace(c.Items[1].Str) == "" {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, c.Span, `(action "<名稱>") 動作名稱不可為空字串`, "提供非空的動作名稱，例如 (action \"submit\")", "error", nil))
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
		case "clears_rules", "clears_memories":
			for _, it := range atomList(c.Items[1:], unit, h, diags) {
				edge.ClearsRules = append(edge.ClearsRules, it.name)
			}
		case "effects":
			for _, it := range atomList(c.Items[1:], unit, "effects", diags) {
				edge.Effects = append(edge.Effects, it.name)
			}
		case "requires_rule", "requires_memory":
			for _, it := range atomList(c.Items[1:], unit, h, diags) {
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
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, c.Span, "edge 內不認得 "+h, `可用子句：(action "<動作>") (passes gate) (clears_gates ...) (clears_rules ...) (effects ...) (requires_rule ...) (requires_memory ...) (uses_budget ...) (max_loops N)`, "error", nil))
		}
	}
	if !hasAction {
		*diags = append(*diags, makeDiag("E_SYNTAX", unit, clause.Span, `edge 必須有 (action "<名稱>")`, `注意動作名稱須加雙引號，例如：(action "submit")`, "error", nil))
	}
	return edge, true
}

func parseFlow(form SExpr, ast *ProgramAst, diags *[]Diagnostic) {
	if len(form.Items) < 2 || form.Items[1].Kind != SAtom {
		*diags = append(*diags, makeDiag("E_SYNTAX", "top", form.Span, "(flow <名稱> ...) 缺少名稱", "", "error", nil))
		return
	}
	unit := form.Items[1].Str
	flow := FlowDecl{Name: unit, StateSpans: map[string]Span{}, GatePrincipals: map[string]string{}, Span: form.Span}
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
			for _, it := range args {
				if it.Kind == SAtom {
					flow.Gates = append(flow.Gates, it.Str)
					flow.GatePrincipals[it.Str] = "any"
				} else if it.Kind == SList && len(it.Items) == 2 && it.Items[0].Kind == SAtom && it.Items[1].Kind == SAtom {
					gName, principal := it.Items[0].Str, it.Items[1].Str
					if principal != "any" && principal != "human" && principal != "verifier" && principal != "agent" {
						*diags = append(*diags, makeDiag("E_SYNTAX", unit, it.Items[1].Span, "不合法的 gate principal："+principal, "僅允許 any、human、verifier 或 agent", "error", nil))
						continue
					}
					flow.Gates = append(flow.Gates, gName)
					flow.GatePrincipals[gName] = principal
				} else {
					*diags = append(*diags, makeDiag("E_SYNTAX", unit, it.Span, "(gates ...) 項目必須是閘門名或 (閘門名 human|verifier|agent|any)", "", "error", nil))
				}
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
		case "require_rule", "require_memory":
			names := atomList(args, unit, h, diags)
			if len(names) != 2 {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, clause.Span, "("+h+" <副作用> <規則或記憶>) 需要兩個名稱", "", "error", nil))
			} else {
				flow.RequireRules = append(flow.RequireRules, RequireRule{Effect: names[0].name, Rule: names[1].name, Span: clause.Span})
			}
		case "edge":
			if edge, ok := parseEdge(clause, unit, diags); ok {
				flow.Edges = append(flow.Edges, edge)
			}
		default:
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, clause.Span, "flow 內不認得 "+h, "可用子句：states / start / ends / effects / gates / budget / require_gate / require_rule / require_memory / edge", "error", nil))
		}
	}
	if !seen["states"] {
		*diags = append(*diags, makeDiag("E_SYNTAX", unit, form.Span, "flow 缺少 (states ...)", "例如：(states draft submitted approved)", "error", nil))
	}
	if !seen["start"] {
		*diags = append(*diags, makeDiag("E_SYNTAX", unit, form.Span, "flow 缺少 (start ...)", "例如：(start draft)（注意使用 start 而非 initial）", "error", nil))
	}
	if !seen["ends"] {
		*diags = append(*diags, makeDiag("E_SYNTAX", unit, form.Span, "flow 缺少 (ends ...)", "例如：(ends approved rejected)（注意使用 ends 而非 terminal）", "error", nil))
	}
	ast.Flows = append(ast.Flows, flow)
}

func parseProtoNode(clause SExpr, unit string, diags *[]Diagnostic) (ProtoNode, bool) {
	h, ok := headOf(clause)
	if !ok {
		*diags = append(*diags, makeDiag("E_SYNTAX", unit, clause.Span, "protocol 內步驟必須是 (step ...) / (choice ...) / (loop_to ...)", "", "error", nil))
		return ProtoNode{}, false
	}
	switch h {
	case "step":
		if len(clause.Items) < 4 || clause.Items[1].Kind != SAtom {
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, clause.Span, "(step <id> (from R1) (to R2) (msg 名 型別) ...) 格式錯誤", "", "error", nil))
			return ProtoNode{}, false
		}
		node := ProtoNode{Kind: "step", ID: clause.Items[1].Str, Span: clause.Span}
		for _, sub := range clause.Items[2:] {
			sh, okS := headOf(sub)
			if !okS {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, "step 內子句格式錯誤", "", "error", nil))
				continue
			}
			switch sh {
			case "from":
				if len(sub.Items) == 2 && sub.Items[1].Kind == SAtom {
					node.From = sub.Items[1].Str
				} else {
					*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, "(from <角色>) 需要一個角色名", "", "error", nil))
				}
			case "to":
				if len(sub.Items) == 2 && sub.Items[1].Kind == SAtom {
					node.To = sub.Items[1].Str
				} else {
					*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, "(to <角色>) 需要一個角色名", "", "error", nil))
				}
			case "msg":
				if len(sub.Items) != 3 || sub.Items[1].Kind != SAtom {
					*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, "(msg <訊息名> <型別>) 格式錯誤", "", "error", nil))
				} else if ref, okT := parseTypeRef(sub.Items[2], unit, diags); okT {
					node.MsgName = sub.Items[1].Str
					node.PayloadType = ref
				}
			case "requires_rule", "requires_memory":
				for _, it := range atomList(sub.Items[1:], unit, sh, diags) {
					node.RequiresRules = append(node.RequiresRules, it.name)
				}
			default:
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, "step 內不認得 "+sh, "", "error", nil))
			}
		}
		return node, true

	case "choice":
		node := ProtoNode{Kind: "choice", Span: clause.Span}
		for _, sub := range clause.Items[1:] {
			sh, okS := headOf(sub)
			if !okS {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, "choice 內只允許 (at <角色>) 與 (branch <名> ...)", "", "error", nil))
				continue
			}
			switch sh {
			case "at":
				if len(sub.Items) == 2 && sub.Items[1].Kind == SAtom {
					node.AtRole = sub.Items[1].Str
				} else {
					*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, "(at <角色>) 需要一個角色名", "", "error", nil))
				}
			case "branch":
				if len(sub.Items) < 3 || sub.Items[1].Kind != SAtom {
					*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, "(branch <分支名> <步驟>...) 至少需要一個步驟", "", "error", nil))
					continue
				}
				br := ProtoBranch{Name: sub.Items[1].Str, Span: sub.Span}
				for _, bn := range sub.Items[2:] {
					if pn, okP := parseProtoNode(bn, unit, diags); okP {
						br.Nodes = append(br.Nodes, pn)
					}
				}
				node.Branches = append(node.Branches, br)
			default:
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, "choice 內不認得 "+sh, "", "error", nil))
			}
		}
		return node, true

	case "loop_to":
		if len(clause.Items) < 2 || clause.Items[1].Kind != SAtom {
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, clause.Span, "(loop_to <step_id> (uses_budget <預算>)) 格式錯誤", "", "error", nil))
			return ProtoNode{}, false
		}
		node := ProtoNode{Kind: "loop_to", LoopTarget: clause.Items[1].Str, Span: clause.Span}
		for _, sub := range clause.Items[2:] {
			sh, okS := headOf(sub)
			if okS && sh == "uses_budget" {
				for _, it := range atomList(sub.Items[1:], unit, "uses_budget", diags) {
					node.UsesBudgets = append(node.UsesBudgets, it.name)
				}
			} else {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, "loop_to 只允許 (uses_budget <名稱>)", "", "error", nil))
			}
		}
		return node, true

	default:
		*diags = append(*diags, makeDiag("E_SYNTAX", unit, clause.Span, "protocol 內不認得 "+h, "", "error", nil))
		return ProtoNode{}, false
	}
}

func parseProtocol(form SExpr, ast *ProgramAst, diags *[]Diagnostic) {
	if len(form.Items) < 2 || form.Items[1].Kind != SAtom {
		*diags = append(*diags, makeDiag("E_SYNTAX", "top", form.Span, "(protocol <名稱> ...) 缺少名稱", "", "error", nil))
		return
	}
	unit := form.Items[1].Str
	proto := ProtocolDecl{Name: unit, Span: form.Span}
	for _, clause := range form.Items[2:] {
		h, ok := headOf(clause)
		if !ok {
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, clause.Span, "protocol 內每個子句必須是 (關鍵字 ...)", "", "error", nil))
			continue
		}
		switch h {
		case "roles":
			for _, r := range atomList(clause.Items[1:], unit, "roles", diags) {
				proto.Roles = append(proto.Roles, r.name)
			}
		case "budget":
			if len(clause.Items) != 3 || clause.Items[1].Kind != SAtom || clause.Items[2].Kind != SNum {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, clause.Span, "(budget <名稱> <次數>) 需要一個名稱與一個整數", "", "error", nil))
			} else {
				proto.Budgets = append(proto.Budgets, BudgetDecl{Name: clause.Items[1].Str, Limit: clause.Items[2].Num, Span: clause.Span})
			}
		case "deadline_ms":
			if len(clause.Items) != 2 || clause.Items[1].Kind != SNum || clause.Items[1].Num <= 0 {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, clause.Span, "(deadline_ms <正整數>) 格式錯誤", "", "error", nil))
			} else {
				proto.DeadlineMs = clause.Items[1].Num
			}
		case "step", "choice", "loop_to":
			if pn, okP := parseProtoNode(clause, unit, diags); okP {
				proto.Nodes = append(proto.Nodes, pn)
			}
		default:
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, clause.Span, "protocol 內不認得 "+h, "", "error", nil))
		}
	}
	ast.Protocols = append(ast.Protocols, proto)
}

func parseSkill(form SExpr, ast *ProgramAst, diags *[]Diagnostic) {
	if len(form.Items) < 2 || (form.Items[1].Kind != SStr && form.Items[1].Kind != SAtom) {
		*diags = append(*diags, makeDiag("E_SYNTAX", "top", form.Span, `(skill "名稱" (when "觸發條件")) 缺少名稱`, "", "error", nil))
		return
	}
	sk := &SkillDecl{Name: form.Items[1].Str, Span: form.Span}
	for _, sub := range form.Items[2:] {
		sh, ok := headOf(sub)
		if ok && sh == "when" && len(sub.Items) == 2 && sub.Items[1].Kind == SStr {
			sk.When = sub.Items[1].Str
		} else {
			*diags = append(*diags, makeDiag("E_SYNTAX", "skill", sub.Span, `skill 內只允許 (when "觸發說明")`, "", "error", nil))
		}
	}
	ast.Skill = sk
}

var importAliasReserved = map[string]bool{
	"module": true, "import": true, "skill": true, "type": true,
	"rule": true, "transform": true, "memory": true, "flow": true,
	"protocol": true, "world": true, "as": true, "sha256": true,
}

func isValidImportAlias(alias string) bool {
	if !reIdent.MatchString(alias) {
		return false
	}
	if reservedWords[alias] || reservedTypes[alias] || importAliasReserved[alias] {
		return false
	}
	return true
}

func parseImport(form SExpr, ast *ProgramAst, diags *[]Diagnostic) {
	if len(form.Items) < 2 || len(form.Items) > 4 || form.Items[1].Kind != SStr || strings.TrimSpace(form.Items[1].Str) == "" {
		*diags = append(*diags, makeDiag("E_SYNTAX", "import", form.Span, `(import "<路徑>" [(sha256 "<64字元hex>")] [(as <別名>)]) 格式錯誤`, "", "error", nil))
		return
	}
	imp := ImportDecl{Path: form.Items[1].Str, Span: form.Span}
	hasPin := false
	hasAlias := false
	for _, sub := range form.Items[2:] {
		sh, ok := headOf(sub)
		if !ok {
			*diags = append(*diags, makeDiag("E_SYNTAX", "import", sub.Span, `import 選項只允許 (sha256 "<64字元hex>") 或 (as <別名>)`, "", "error", nil))
			return
		}
		switch sh {
		case "sha256":
			if hasPin || len(sub.Items) != 2 || sub.Items[1].Kind != SStr {
				*diags = append(*diags, makeDiag("E_SYNTAX", "import", sub.Span, `import 選項 (sha256 "<64字元hex>") 格式錯誤或重複`, "", "error", nil))
				return
			}
			pin := strings.TrimSpace(sub.Items[1].Str)
			if !reSha256.MatchString(pin) {
				*diags = append(*diags, makeDiag("E_SYNTAX", "import", sub.Items[1].Span, "sha256 釘選值必須為 64 字元的十六進位字串", "", "error", nil))
				return
			}
			imp.PinSHA256 = strings.ToLower(pin)
			hasPin = true
		case "as":
			if hasAlias || len(sub.Items) != 2 || sub.Items[1].Kind != SAtom {
				*diags = append(*diags, makeDiag("E_SYNTAX", "import", sub.Span, `import 選項 (as <小寫別名>) 格式錯誤或重複`, "", "error", nil))
				return
			}
			alias := strings.TrimSpace(sub.Items[1].Str)
			if !isValidImportAlias(alias) {
				*diags = append(*diags, makeDiag("E_BAD_IDENTIFIER", "import", sub.Items[1].Span,
					fmt.Sprintf("命名空間別名 %q 不合法（必須為小寫英數底線且不可為保留字）", alias),
					"改用小寫英數底線識別字，例如 (as finance)", "error", nil))
				return
			}
			imp.Alias = alias
			hasAlias = true
		default:
			*diags = append(*diags, makeDiag("E_SYNTAX", "import", sub.Span, `import 選項只允許 (sha256 "<64字元hex>") 或 (as <別名>)`, "", "error", nil))
			return
		}
	}
	ast.Imports = append(ast.Imports, imp)
}

func ParseProgram(source string) (ProgramAst, []Diagnostic) {
	var diags []Diagnostic
	forms := parseSExprs(tokenize(source, &diags), &diags)
	ast := ProgramAst{}

	for _, form := range forms {
		h, ok := headOf(form)
		if !ok {
			diags = append(diags, makeDiag("E_UNKNOWN_TOPLEVEL", "top", form.Span, "頂層只能是 (module ...) (import ...) (skill ...) (type ...) (rule ...) (transform ...) (memory ...) (flow ...) (protocol ...)", "", "error", nil))
			continue
		}
		if macroHeads[h] {
			diags = append(diags, makeDiag("E_MACRO_FORBIDDEN", "top", form.Span, "禁止巨集："+h, "改成明確寫出每一條 rule / transform / memory / flow / protocol，不要用程式碼產生程式碼", "error", nil))
			continue
		}
		if globalHeads[h] {
			diags = append(diags, makeDiag("E_GLOBAL_STATE_FORBIDDEN", "top", form.Span, "禁止全域可變狀態："+h, "把值改成 rule / transform / memory 的 (inputs ...) 參數，或 flow 的狀態", "error", nil))
			continue
		}
		switch h {
		case "module":
			if len(form.Items) != 2 || (form.Items[1].Kind != SStr && form.Items[1].Kind != SAtom) {
				diags = append(diags, makeDiag("E_SYNTAX", "top", form.Span, `(module "名稱") 需要一個名稱`, "", "error", nil))
			} else {
				ast.Module = form.Items[1].Str
			}
		case "import":
			parseImport(form, &ast, &diags)
		case "skill":
			parseSkill(form, &ast, &diags)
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
		case "memory":
			parseMemory(form, &ast, &diags)
		case "flow":
			parseFlow(form, &ast, &diags)
		case "protocol":
			parseProtocol(form, &ast, &diags)
		case "world":
			parseWorld(form, &ast, &diags)
		default:
			diags = append(diags, makeDiag("E_UNKNOWN_TOPLEVEL", "top", form.Span, "未知的頂層形式 "+h, "頂層只能是 module / import / skill / type / rule / transform / memory / flow / protocol / world", "error", nil))
		}
	}
	return ast, diags
}
