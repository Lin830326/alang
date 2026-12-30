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
	// A-Lang Ω extension operators
	"get": {2, 2}, "record_lit": {2, math.MaxInt}, "scale_mul": {4, 4},
	"let": {2, 3}, "mul_bounded": {2, 2},
	"opinion": {4, 4}, "belief": {1, 1}, "disbelief": {1, 1}, "uncertainty": {1, 1},
	"expected_prob": {1, 1}, "consensus": {2, 2}, "decay": {2, 2},
	"promote_quorum": {4, 4}, "promote_verified": {2, 2},
	// A-Lang Ω v2 vector algebra and bounded quantifier operators
	"vec_lit": {1, math.MaxInt}, "at": {2, 2}, "vec_sum": {1, 1},
	"vec_map_sum": {2, 2}, "forall_vec": {3, 3}, "exists_vec": {3, 3},
}

func isSep(b byte) bool {
	return b == ' ' || b == '\t' || b == '\n' || b == '\r' ||
		b == '(' || b == ')' || b == '"' || b == ';' ||
		b == '\'' || b == '`' || b == ','
}

func tokenize(source string, diags *[]Diagnostic) []token {
	// Tolerate UTF-8 BOM added by Windows PowerShell Set-Content -Encoding UTF8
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
				"quote / quasiquote token "+string(c)+" is forbidden (this language has no macros or code-as-data)",
				"remove this token; all values must be written explicitly", "error", nil,
			))
			continue
		}
		if c == 0x1a {
			adv()
			*diags = append(*diags, makeDiag(
				"E_SYNTAX", "top", span,
				"source code must not contain control character Ctrl-Z (0x1a)",
				"remove the invisible control character 0x1a", "error", nil,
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
						"string literal must not contain control character Ctrl-Z (0x1a)",
						"remove the control character 0x1a from the string", "error", nil,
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
						*diags = append(*diags, makeDiag("E_SYNTAX", "top", span, "unsupported escape sequence \\"+string(e)+" in string", `only \n \t \" \\ are supported`, "error", nil))
						sb.WriteByte(e)
					}
					continue
				}
				sb.WriteByte(ch)
			}
			if !closed {
				*diags = append(*diags, makeDiag("E_SYNTAX", "top", span, "unterminated string literal", `add a closing "`, "error", nil))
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
				*diags = append(*diags, makeDiag("E_SYNTAX", "top", span, "integer out of safe 64-bit range: "+text, "", "error", nil))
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
	// MaxParseNestingDepth caps S-expression parenthesis nesting depth to prevent stack overflow on malicious inputs (CORE-10).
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
			*diags = append(*diags, makeDiag("E_SYNTAX", "top", span, "unexpected closing parenthesis )", "remove the extra )", "error", nil))
			return SExpr{}, false
		default:
			nextDepth := depth + 1
			if nextDepth > MaxParseNestingDepth {
				if !depthExceeded {
					depthExceeded = true
					*diags = append(*diags, makeDiag("E_PARSE_DEPTH_EXCEEDED", "top", span,
						fmt.Sprintf("S-expression parenthesis nesting depth exceeds limit %d", MaxParseNestingDepth),
						"simplify deeply nested expressions or split the spec into smaller units", "error",
						map[string]any{"max_depth": MaxParseNestingDepth}))
				}
				// Skip overly deep parenthesized blocks iteratively (zero recursive stack usage)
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
					// Skip remaining unparsed tokens to avoid cascading false positives
					pos = len(tokens)
					return SExpr{}, false
				}
			}
			if pos >= len(tokens) {
				*diags = append(*diags, makeDiag("E_SYNTAX", "top", span, "unclosed opening parenthesis (", "add the missing )", "error", nil))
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
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, it.Span, "("+what+" ...) may only contain unquoted identifier names", "", "error", nil))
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
			hint := "write as (str min_len max_len)"
			switch sx.Str {
			case "int":
				hint = "write as (int min max)"
			case "decimal":
				hint = "write as (decimal min max scale)"
			case "vec":
				hint = "write as (vec elem_type min_len max_len)"
			case "record":
				hint = "write as (record (field1 type1) ...)"
			}
			*diags = append(*diags, makeDiag("E_TYPE_RANGE_REQUIRED", unit, sx.Span, sx.Str+" must specify explicit bounds or fields", hint, "error", nil))
			return TypeRef{}, false
		default:
			return TypeRef{IsNamed: true, Name: sx.Str, Epistemic: EpGrounded, Span: sx.Span}, true
		}
	}
	if sx.Kind == SList {
		h, ok := headOf(sx)
		if ok {
			// Epistemic wrapper type syntax: (claim T) / (untrusted T) / (verified T) / (grounded T) / (axiom T)
			if ep, isEp := ParseEpistemicLevel(h); isEp {
				if len(sx.Items) != 2 {
					*diags = append(*diags, makeDiag("E_SYNTAX", unit, sx.Span, "("+h+" <type>) requires exactly one inner type", "", "error", nil))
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
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, sx.Span, "("+h+" min max) requires two integers", "", "error", nil))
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
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, sx.Span, "(decimal min max scale) requires two numeric bounds and an integer scale", "e.g., (decimal 0.00 10000.00 2)", "error", nil))
				return TypeRef{}, false
			}
			minRaw, okMin := numRaw(sx.Items[1])
			maxRaw, okMax := numRaw(sx.Items[2])
			if !okMin || !okMax {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, sx.Span, "(decimal min max scale) requires two numeric bounds and an integer scale", "", "error", nil))
				return TypeRef{}, false
			}
			return TypeRef{Spec: TypeSpec{Kind: TyDecimal, MinRaw: minRaw, MaxRaw: maxRaw, Scale: int(sx.Items[3].Num)}, Epistemic: EpGrounded, Span: sx.Span}, true
		}
		if ok && h == "enum" {
			var values []string
			for _, it := range sx.Items[1:] {
				if it.Kind != SStr {
					*diags = append(*diags, makeDiag("E_SYNTAX", unit, it.Span, "enum members must be double-quoted strings", "", "error", nil))
					return TypeRef{}, false
				}
				values = append(values, it.Str)
			}
			return TypeRef{Spec: TypeSpec{Kind: TyEnum, Values: values}, Epistemic: EpGrounded, Span: sx.Span}, true
		}
		if ok && h == "record" {
			if len(sx.Items) < 2 {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, sx.Span, "(record (field type) ...) requires at least one field", "", "error", nil))
				return TypeRef{}, false
			}
			var fields []RecordFieldSpec
			for _, f := range sx.Items[1:] {
				if f.Kind != SList || len(f.Items) != 2 || f.Items[0].Kind != SAtom {
					*diags = append(*diags, makeDiag("E_SYNTAX", unit, f.Span, "each record entry must be (field_name type)", "", "error", nil))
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
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, sx.Span, "(vec elem_type min_len max_len) requires an element type and two integer length bounds", "", "error", nil))
				return TypeRef{}, false
			}
			elemRef, okE := parseTypeRef(sx.Items[1], unit, diags)
			if !okE {
				return TypeRef{}, false
			}
			return TypeRef{Spec: TypeSpec{Kind: TyVec, Elem: &elemRef, Min: sx.Items[2].Num, Max: sx.Items[3].Num}, Epistemic: EpGrounded, Span: sx.Span}, true
		}
	}
	*diags = append(*diags, makeDiag("E_SYNTAX", unit, sx.Span, "unrecognized type syntax", `valid types: bool, date, opinion, (int min max), (decimal min max scale), (str min_len max_len), (enum "a" "b"), (record ...), (vec ...), or a declared type name`, "error", nil))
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
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, sx.Span, "expression must be (operator args...)", "", "error", nil))
			return nil
		}
		if macroHeads[h] {
			*diags = append(*diags, makeDiag("E_MACRO_FORBIDDEN", unit, sx.Span, "macros are forbidden: "+h, "", "error", nil))
			return nil
		}
		arity, exists := ops[h]
		if !exists {
			hint := "available operators: = != < <= > >= + - mul_bounded let len trim upper lower if and or not implies date date_diff in min max abs get record_lit scale_mul opinion belief disbelief uncertainty expected_prob consensus decay promote_quorum promote_verified vec_lit at vec_sum vec_map_sum forall_vec exists_vec"
			if h == "*" {
				hint = "unbounded multiplication (* a b) is not supported; use (mul_bounded a b) for bounded variables or (scale_mul var num den round_half_even) for constant ratios"
			}
			*diags = append(*diags, makeDiag("E_UNKNOWN_OPERATOR", unit, sx.Span, "unknown operator "+h, hint, "error", nil))
			return nil
		}
		rawArgs := sx.Items[1:]
		if len(rawArgs) < arity.min || len(rawArgs) > arity.max {
			var hint string
			if h == "-" && len(rawArgs) > 2 {
				hint = fmt.Sprintf("%s is strictly binary in this language; nest calls instead, e.g., (%s a (%s b c))", h, h, h)
			} else if h == "scale_mul" {
				hint = "write as (scale_mul value num_int den_int round_floor|round_ceil|round_half_even)"
			} else if h == "let" {
				hint = "write as (let ((x expr1) (y expr2)) body_expr)"
			} else if h == "mul_bounded" {
				hint = "write as (mul_bounded lhs rhs)"
			}
			exp := strconv.Itoa(arity.min)
			if arity.min != arity.max {
				exp = fmt.Sprintf("at least %d", arity.min)
			}
			*diags = append(*diags, makeDiag("E_ARITY", unit, sx.Span, fmt.Sprintf("%s expects %s arguments, got %d", h, exp, len(rawArgs)), hint, "error", nil))
			return nil
		}

		// Special syntactic forms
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
					*diags = append(*diags, makeDiag("E_SYNTAX", unit, rawArgs[0].Span, "(let <var> <val> <body>) first argument must be a variable identifier", "or use standard form (let ((x val)) body)", "error", nil))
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
					*diags = append(*diags, makeDiag("E_SYNTAX", unit, bindList.Span, "(let ((var val) ...) body) requires at least one local binding", "e.g., (let ((subtotal (+ a b))) (> subtotal 0))", "error", nil))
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
							*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "each let binding must be (var_name expr)", "e.g., (let ((x (+ a b)) (y (+ x 1))) (> y 0))", "error", nil))
							bad = true
							continue
						}
						vname := item.Items[0].Str
						if seen[vname] {
							*diags = append(*diags, makeDiag("E_DUPLICATE", unit, item.Span, "duplicate variable "+vname+" in the same let binding block", "use distinct variable names or nested (let ...) blocks", "error", nil))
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
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, rawArgs[1].Span, "(get <record> <field>) second argument must be a field identifier", "", "error", nil))
				return nil
			}
			return &Expr{Kind: ExprCall, Op: "get", Name: rawArgs[1].Str, Args: []*Expr{recExpr}, Span: sx.Span}

		case "record_lit":
			if rawArgs[0].Kind != SAtom {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, rawArgs[0].Span, "(record_lit <type_name> (field val)...) first argument must be a type name", "", "error", nil))
				return nil
			}
			var fnames []string
			var fargs []*Expr
			bad := false
			for _, pair := range rawArgs[1:] {
				if pair.Kind != SList || len(pair.Items) != 2 || pair.Items[0].Kind != SAtom {
					*diags = append(*diags, makeDiag("E_SYNTAX", unit, pair.Span, "each record_lit field must be (field_name expr)", "", "error", nil))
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
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, rawArgs[3].Span, "scale_mul 4th argument must be a rounding mode (round_floor | round_ceil | round_half_even)", "", "error", nil))
				return nil
			}
			mode := rawArgs[3].Str
			if mode != "round_floor" && mode != "round_ceil" && mode != "round_half_even" {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, rawArgs[3].Span, "unsupported rounding mode "+mode, "only round_floor, round_ceil, or round_half_even are allowed", "error", nil))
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
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, rawArgs[1].Span, "(vec_map_sum <vec> <field>) second argument must be a field identifier", "", "error", nil))
				return nil
			}
			return &Expr{Kind: ExprCall, Op: "vec_map_sum", Name: rawArgs[1].Str, Args: []*Expr{vecExpr}, Span: sx.Span}

		case "forall_vec", "exists_vec":
			if rawArgs[0].Kind != SAtom {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, rawArgs[0].Span, "("+h+" <var> <vec> <bool_cond>) first argument must be a variable identifier", "", "error", nil))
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
				*diags = append(*diags, makeDiag("E_BAD_DATE_LITERAL", unit, sx.Span, `(date "YYYY-MM-DD") requires an ISO date string literal`, "", "error", nil))
				return nil
			}
			if _, ok := ParseIsoDateDays(args[0].Str); !ok {
				*diags = append(*diags, makeDiag("E_BAD_DATE_LITERAL", unit, sx.Span, `(date "YYYY-MM-DD") requires a valid ISO Gregorian date (year 0001..9999 and valid month/day)`, "", "error", nil))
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
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, entry.Span, "each entry in "+what+" must be (name type) or (name type (epistemic level))", "", "error", nil))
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
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, meta.Span, "field modifier must be (epistemic axiom|verified|grounded|claim|untrusted)", "", "error", nil))
				continue
			}
			parsedEp, validEp := ParseEpistemicLevel(meta.Items[1].Str)
			if !validEp {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, meta.Items[1].Span, "unknown epistemic level "+meta.Items[1].Str, "only axiom, verified, grounded, claim, or untrusted are allowed", "error", nil))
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
		*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, fmt.Sprintf(`invalid (%s <cond> ["<code>"] [(note "...")] [(author "...")]) syntax`, keyword), fmt.Sprintf(`correct form: (%s (<= x 100) "E_CAP" (note "reason"))`, keyword), "error", nil))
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
		// Zero-friction derivation: auto-generate a deterministic error code when omitted
		code = fmt.Sprintf("E_%s_%d", sanitizeAutoCodeIdent(unit), autoSeq)
		extraStart = 2
	} else {
		*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, fmt.Sprintf(`(%s <cond> "<code>" [(note "...")] [(author "...")]) error code must be a double-quoted string`, keyword), fmt.Sprintf(`add a quoted error code, e.g., (%s (<cond>) "E_RULE_%d")`, keyword, autoSeq), "error", nil))
		return RequireClause{}, false
	}
	req := RequireClause{Expr: expr, Code: code, Span: item.Span}
	for _, extra := range item.Items[extraStart:] {
		eh, okE := headOf(extra)
		if !okE || len(extra.Items) != 2 || extra.Items[1].Kind != SStr {
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, extra.Span, keyword+" metadata only allows (note \"...\") or (author \"...\")", "", "error", nil))
			continue
		}
		switch eh {
		case "note":
			req.Note = extra.Items[1].Str
		case "author":
			req.Author = extra.Items[1].Str
		default:
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, extra.Span, "unrecognized metadata clause "+eh, "", "error", nil))
		}
	}
	return req, true
}

func parseRule(form SExpr, ast *ProgramAst, diags *[]Diagnostic) {
	if len(form.Items) < 2 || form.Items[1].Kind != SAtom {
		*diags = append(*diags, makeDiag("E_SYNTAX", "top", form.Span, "(rule <name> ...) is missing a name", "", "error", nil))
		return
	}
	unit := form.Items[1].Str
	rule := RuleDecl{Name: unit, Span: form.Span}
	sawInputs := false
	for _, item := range form.Items[2:] {
		h, ok := headOf(item)
		if !ok {
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "rule only allows (inputs ...) and (require ...)", "", "error", nil))
			continue
		}
		switch h {
		case "inputs", "in":
			if sawInputs {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "rule may only have one (inputs ...) block", "", "error", nil))
			}
			sawInputs = true
			rule.Inputs = append(rule.Inputs, parseFieldDecls(item, "inputs", unit, diags)...)
		case "require", "assert", "check":
			if req, ok := parseRequireClause(item, "require", unit, len(rule.Requires)+1, diags); ok {
				rule.Requires = append(rule.Requires, req)
			}
		default:
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "rule only allows (inputs ...) and (require ...); unrecognized "+h, `valid clauses: (inputs (x (int 0 100))) and (require (<= x 50) "E_CAP")`, "error", nil))
		}
	}
	if !sawInputs {
		*diags = append(*diags, makeDiag("E_SYNTAX", unit, form.Span, "rule must declare (inputs ...) (write (inputs) if there are no inputs)", "", "error", nil))
	}
	ast.Rules = append(ast.Rules, rule)
}

func parseTransform(form SExpr, ast *ProgramAst, diags *[]Diagnostic) {
	if len(form.Items) < 2 || form.Items[1].Kind != SAtom {
		*diags = append(*diags, makeDiag("E_SYNTAX", "top", form.Span, "(transform <name> ...) is missing a name", "", "error", nil))
		return
	}
	unit := form.Items[1].Str
	tr := TransformDecl{Name: unit, Span: form.Span}
	sawInputs, sawOutputs := false, false
	for _, item := range form.Items[2:] {
		h, ok := headOf(item)
		if !ok {
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "transform only allows (inputs ...) (outputs ...) (require ...) (emit ...) (ensures ...)", "", "error", nil))
			continue
		}
		switch h {
		case "inputs", "in":
			if sawInputs {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "transform may only have one (inputs ...) block", "", "error", nil))
			}
			sawInputs = true
			tr.Inputs = append(tr.Inputs, parseFieldDecls(item, "inputs", unit, diags)...)
		case "outputs", "out":
			if sawOutputs {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "transform may only have one (outputs ...) block", "", "error", nil))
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
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "(emit <field> <expr>) requires an output field name and an expression", "", "error", nil))
				continue
			}
			if expr := parseExpr(item.Items[2], unit, diags); expr != nil {
				tr.Emits = append(tr.Emits, EmitClause{Field: item.Items[1].Str, Expr: expr, Span: item.Span})
			}
		default:
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "unrecognized clause in transform: "+h, "valid clauses: inputs / outputs / require / emit / ensures", "error", nil))
		}
	}
	if !sawInputs {
		*diags = append(*diags, makeDiag("E_SYNTAX", unit, form.Span, "transform must declare (inputs ...)", "", "error", nil))
	}
	if !sawOutputs {
		*diags = append(*diags, makeDiag("E_SYNTAX", unit, form.Span, "transform must declare (outputs ...)", "", "error", nil))
	}
	ast.Transforms = append(ast.Transforms, tr)
}

func parseMemory(form SExpr, ast *ProgramAst, diags *[]Diagnostic) {
	if len(form.Items) < 2 || form.Items[1].Kind != SAtom {
		*diags = append(*diags, makeDiag("E_SYNTAX", "top", form.Span, "(memory <name> ...) is missing a name", "", "error", nil))
		return
	}
	unit := form.Items[1].Str
	mem := MemoryDecl{Name: unit, Evolution: "tighten", ParentHash: "genesis", Span: form.Span}
	sawInputs := false
	for _, item := range form.Items[2:] {
		h, ok := headOf(item)
		if !ok {
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "each clause in memory must be (keyword ...)", "", "error", nil))
			continue
		}
		switch h {
		case "epoch":
			if len(item.Items) != 2 || item.Items[1].Kind != SNum {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "invalid (epoch <non_negative_int>) syntax", `e.g., (epoch 1)`, "error", nil))
			} else {
				mem.Epoch = item.Items[1].Num
			}
		case "parent_hash", "parent":
			if len(item.Items) != 2 || item.Items[1].Kind != SStr {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, `invalid (parent_hash "<hash>") syntax`, `e.g., (parent_hash "genesis")`, "error", nil))
			} else {
				mem.ParentHash = item.Items[1].Str
			}
		case "evolution", "evo":
			if len(item.Items) != 2 || item.Items[1].Kind != SAtom {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "invalid (evolution tighten|relax|invariant) syntax", `e.g., (evolution tighten)`, "error", nil))
			} else {
				mem.Evolution = item.Items[1].Str
			}
		case "inputs", "in":
			if sawInputs {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "memory may only have one (inputs ...) block", "", "error", nil))
			}
			sawInputs = true
			mem.Inputs = append(mem.Inputs, parseFieldDecls(item, "inputs", unit, diags)...)
		case "invariant", "require", "assert", "check":
			if inv, ok := parseRequireClause(item, "invariant", unit, len(mem.Invariants)+1, diags); ok {
				mem.Invariants = append(mem.Invariants, inv)
			}
		default:
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "unrecognized clause in memory: "+h, `valid clauses: (epoch 1) (parent_hash "genesis") (evolution tighten) (inputs ...) (invariant <cond> "<code>")`, "error", nil))
		}
	}
	if !sawInputs {
		*diags = append(*diags, makeDiag("E_SYNTAX", unit, form.Span, "memory must declare (inputs ...)", `e.g., (inputs (cap (int 0 100000)))`, "error", nil))
	}
	ast.Memories = append(ast.Memories, mem)
}

func parseEdge(clause SExpr, unit string, diags *[]Diagnostic) (EdgeDecl, bool) {
	if len(clause.Items) < 3 || clause.Items[1].Kind != SAtom || clause.Items[2].Kind != SAtom {
		*diags = append(*diags, makeDiag("E_SYNTAX", unit, clause.Span, "(edge <from_state> <to_state> ...) first two items must be state names", "", "error", nil))
		return EdgeDecl{}, false
	}
	edge := EdgeDecl{From: clause.Items[1].Str, To: clause.Items[2].Str, Span: clause.Span}
	hasAction := false
	for _, c := range clause.Items[3:] {
		h, ok := headOf(c)
		if !ok {
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, c.Span, "edge only allows (action ...) (passes ...) (clears_gates ...) (clears_rules ...) (clears_memories ...) (effects ...) (requires_rule ...) (requires_memory ...) (uses_budget ...) (max_loops N)", "", "error", nil))
			continue
		}
		switch h {
		case "action":
			if len(c.Items) != 2 || c.Items[1].Kind != SStr {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, c.Span, `(action "<name>") requires a string`, "", "error", nil))
			} else if strings.TrimSpace(c.Items[1].Str) == "" {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, c.Span, `(action "<name>") action name must not be empty`, `provide a non-empty action name, e.g., (action "submit")`, "error", nil))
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
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, c.Span, "(max_loops N) requires an integer", "", "error", nil))
			} else {
				v := c.Items[1].Num
				edge.MaxLoops = &v
			}
		default:
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, c.Span, "unrecognized clause in edge: "+h, `valid clauses: (action "<act>") (passes gate) (clears_gates ...) (clears_rules ...) (effects ...) (requires_rule ...) (requires_memory ...) (uses_budget ...) (max_loops N)`, "error", nil))
		}
	}
	if !hasAction {
		*diags = append(*diags, makeDiag("E_SYNTAX", unit, clause.Span, `edge must declare (action "<name>")`, `note that action name must be double-quoted, e.g., (action "submit")`, "error", nil))
	}
	return edge, true
}

func parseFlow(form SExpr, ast *ProgramAst, diags *[]Diagnostic) {
	if len(form.Items) < 2 || form.Items[1].Kind != SAtom {
		*diags = append(*diags, makeDiag("E_SYNTAX", "top", form.Span, "(flow <name> ...) is missing a name", "", "error", nil))
		return
	}
	unit := form.Items[1].Str
	flow := FlowDecl{Name: unit, StateSpans: map[string]Span{}, GatePrincipals: map[string]string{}, Span: form.Span}
	seen := map[string]bool{}
	for _, clause := range form.Items[2:] {
		h, ok := headOf(clause)
		if !ok {
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, clause.Span, "each clause in flow must be (keyword ...)", "", "error", nil))
			continue
		}
		if h == "states" || h == "ends" || h == "effects" || h == "gates" || h == "start" {
			if seen[h] {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, clause.Span, "("+h+" ...) may only appear once", "", "error", nil))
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
						*diags = append(*diags, makeDiag("E_SYNTAX", unit, it.Items[1].Span, "invalid gate principal: "+principal, "only any, human, verifier, or agent are allowed", "error", nil))
						continue
					}
					flow.Gates = append(flow.Gates, gName)
					flow.GatePrincipals[gName] = principal
				} else {
					*diags = append(*diags, makeDiag("E_SYNTAX", unit, it.Span, "(gates ...) entries must be gate_name or (gate_name human|verifier|agent|any)", "", "error", nil))
				}
			}
		case "budget":
			if len(clause.Items) != 3 || clause.Items[1].Kind != SAtom || clause.Items[2].Kind != SNum {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, clause.Span, "(budget <name> <limit>) requires a name and an integer", "", "error", nil))
			} else {
				flow.Budgets = append(flow.Budgets, BudgetDecl{Name: clause.Items[1].Str, Limit: clause.Items[2].Num, Span: clause.Span})
			}
		case "start":
			names := atomList(args, unit, "start", diags)
			if len(names) != 1 {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, clause.Span, "(start <state>) requires exactly one state", "", "error", nil))
			} else {
				flow.Start = names[0].name
			}
		case "require_gate":
			names := atomList(args, unit, "require_gate", diags)
			if len(names) != 2 {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, clause.Span, "(require_gate <effect> <gate>) requires two names", "", "error", nil))
			} else {
				flow.RequireGates = append(flow.RequireGates, RequireGate{Effect: names[0].name, Gate: names[1].name, Span: clause.Span})
			}
		case "require_rule", "require_memory":
			names := atomList(args, unit, h, diags)
			if len(names) != 2 {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, clause.Span, "("+h+" <effect> <rule_or_memory>) requires two names", "", "error", nil))
			} else {
				flow.RequireRules = append(flow.RequireRules, RequireRule{Effect: names[0].name, Rule: names[1].name, Span: clause.Span})
			}
		case "edge":
			if edge, ok := parseEdge(clause, unit, diags); ok {
				flow.Edges = append(flow.Edges, edge)
			}
		default:
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, clause.Span, "unrecognized clause in flow: "+h, "valid clauses: states / start / ends / effects / gates / budget / require_gate / require_rule / require_memory / edge", "error", nil))
		}
	}
	if !seen["states"] {
		*diags = append(*diags, makeDiag("E_SYNTAX", unit, form.Span, "flow is missing (states ...)", "e.g., (states draft submitted approved)", "error", nil))
	}
	if !seen["start"] {
		*diags = append(*diags, makeDiag("E_SYNTAX", unit, form.Span, "flow is missing (start ...)", "e.g., (start draft) (use start, not initial)", "error", nil))
	}
	if !seen["ends"] {
		*diags = append(*diags, makeDiag("E_SYNTAX", unit, form.Span, "flow is missing (ends ...)", "e.g., (ends approved rejected) (use ends, not terminal)", "error", nil))
	}
	ast.Flows = append(ast.Flows, flow)
}

func parseProtoNode(clause SExpr, unit string, diags *[]Diagnostic) (ProtoNode, bool) {
	h, ok := headOf(clause)
	if !ok {
		*diags = append(*diags, makeDiag("E_SYNTAX", unit, clause.Span, "protocol nodes must be (step ...) / (choice ...) / (loop_to ...)", "", "error", nil))
		return ProtoNode{}, false
	}
	switch h {
	case "step":
		if len(clause.Items) < 4 || clause.Items[1].Kind != SAtom {
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, clause.Span, "invalid (step <id> (from R1) (to R2) (msg Name Type) ...) syntax", "", "error", nil))
			return ProtoNode{}, false
		}
		node := ProtoNode{Kind: "step", ID: clause.Items[1].Str, Span: clause.Span}
		for _, sub := range clause.Items[2:] {
			sh, okS := headOf(sub)
			if !okS {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, "invalid subclause inside step", "", "error", nil))
				continue
			}
			switch sh {
			case "from":
				if len(sub.Items) == 2 && sub.Items[1].Kind == SAtom {
					node.From = sub.Items[1].Str
				} else {
					*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, "(from <role>) requires a role name", "", "error", nil))
				}
			case "to":
				if len(sub.Items) == 2 && sub.Items[1].Kind == SAtom {
					node.To = sub.Items[1].Str
				} else {
					*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, "(to <role>) requires a role name", "", "error", nil))
				}
			case "msg":
				if len(sub.Items) != 3 || sub.Items[1].Kind != SAtom {
					*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, "invalid (msg <name> <type>) syntax", "", "error", nil))
				} else if ref, okT := parseTypeRef(sub.Items[2], unit, diags); okT {
					node.MsgName = sub.Items[1].Str
					node.PayloadType = ref
				}
			case "requires_rule", "requires_memory":
				for _, it := range atomList(sub.Items[1:], unit, sh, diags) {
					node.RequiresRules = append(node.RequiresRules, it.name)
				}
			default:
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, "unrecognized clause in step: "+sh, "", "error", nil))
			}
		}
		return node, true

	case "choice":
		node := ProtoNode{Kind: "choice", Span: clause.Span}
		for _, sub := range clause.Items[1:] {
			sh, okS := headOf(sub)
			if !okS {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, "choice only allows (at <role>) and (branch <name> ...)", "", "error", nil))
				continue
			}
			switch sh {
			case "at":
				if len(sub.Items) == 2 && sub.Items[1].Kind == SAtom {
					node.AtRole = sub.Items[1].Str
				} else {
					*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, "(at <role>) requires a role name", "", "error", nil))
				}
			case "branch":
				if len(sub.Items) < 3 || sub.Items[1].Kind != SAtom {
					*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, "(branch <name> <step>...) requires at least one step", "", "error", nil))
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
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, "unrecognized clause in choice: "+sh, "", "error", nil))
			}
		}
		return node, true

	case "loop_to":
		if len(clause.Items) < 2 || clause.Items[1].Kind != SAtom {
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, clause.Span, "invalid (loop_to <step_id> (uses_budget <budget>)) syntax", "", "error", nil))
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
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, "loop_to only allows (uses_budget <name>)", "", "error", nil))
			}
		}
		return node, true

	default:
		*diags = append(*diags, makeDiag("E_SYNTAX", unit, clause.Span, "unrecognized clause in protocol: "+h, "", "error", nil))
		return ProtoNode{}, false
	}
}

func parseProtocol(form SExpr, ast *ProgramAst, diags *[]Diagnostic) {
	if len(form.Items) < 2 || form.Items[1].Kind != SAtom {
		*diags = append(*diags, makeDiag("E_SYNTAX", "top", form.Span, "(protocol <name> ...) is missing a name", "", "error", nil))
		return
	}
	unit := form.Items[1].Str
	proto := ProtocolDecl{Name: unit, Span: form.Span}
	for _, clause := range form.Items[2:] {
		h, ok := headOf(clause)
		if !ok {
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, clause.Span, "each clause in protocol must be (keyword ...)", "", "error", nil))
			continue
		}
		switch h {
		case "roles":
			for _, r := range atomList(clause.Items[1:], unit, "roles", diags) {
				proto.Roles = append(proto.Roles, r.name)
			}
		case "budget":
			if len(clause.Items) != 3 || clause.Items[1].Kind != SAtom || clause.Items[2].Kind != SNum {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, clause.Span, "(budget <name> <limit>) requires a name and an integer", "", "error", nil))
			} else {
				proto.Budgets = append(proto.Budgets, BudgetDecl{Name: clause.Items[1].Str, Limit: clause.Items[2].Num, Span: clause.Span})
			}
		case "deadline_ms":
			if len(clause.Items) != 2 || clause.Items[1].Kind != SNum || clause.Items[1].Num <= 0 {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, clause.Span, "invalid (deadline_ms <positive_int>) syntax", "", "error", nil))
			} else {
				proto.DeadlineMs = clause.Items[1].Num
			}
		case "step", "choice", "loop_to":
			if pn, okP := parseProtoNode(clause, unit, diags); okP {
				proto.Nodes = append(proto.Nodes, pn)
			}
		default:
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, clause.Span, "unrecognized clause in protocol: "+h, "", "error", nil))
		}
	}
	ast.Protocols = append(ast.Protocols, proto)
}

func parseSkill(form SExpr, ast *ProgramAst, diags *[]Diagnostic) {
	if len(form.Items) < 2 || (form.Items[1].Kind != SStr && form.Items[1].Kind != SAtom) {
		*diags = append(*diags, makeDiag("E_SYNTAX", "top", form.Span, `(skill "name" (when "trigger")) is missing a name`, "", "error", nil))
		return
	}
	sk := &SkillDecl{Name: form.Items[1].Str, Span: form.Span}
	for _, sub := range form.Items[2:] {
		sh, ok := headOf(sub)
		if ok && sh == "when" && len(sub.Items) == 2 && sub.Items[1].Kind == SStr {
			sk.When = sub.Items[1].Str
		} else {
			*diags = append(*diags, makeDiag("E_SYNTAX", "skill", sub.Span, `skill only allows (when "description")`, "", "error", nil))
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
		*diags = append(*diags, makeDiag("E_SYNTAX", "import", form.Span, `invalid (import "<path>" [(sha256 "<64-hex>")] [(as <alias>)]) syntax`, "", "error", nil))
		return
	}
	imp := ImportDecl{Path: form.Items[1].Str, Span: form.Span}
	hasPin := false
	hasAlias := false
	for _, sub := range form.Items[2:] {
		sh, ok := headOf(sub)
		if !ok {
			*diags = append(*diags, makeDiag("E_SYNTAX", "import", sub.Span, `import options only allow (sha256 "<64-hex>") or (as <alias>)`, "", "error", nil))
			return
		}
		switch sh {
		case "sha256":
			if hasPin || len(sub.Items) != 2 || sub.Items[1].Kind != SStr {
				*diags = append(*diags, makeDiag("E_SYNTAX", "import", sub.Span, `invalid or duplicate (sha256 "<64-hex>") import option`, "", "error", nil))
				return
			}
			pin := strings.TrimSpace(sub.Items[1].Str)
			if !reSha256.MatchString(pin) {
				*diags = append(*diags, makeDiag("E_SYNTAX", "import", sub.Items[1].Span, "sha256 pin must be a 64-character hexadecimal string", "", "error", nil))
				return
			}
			imp.PinSHA256 = strings.ToLower(pin)
			hasPin = true
		case "as":
			if hasAlias || len(sub.Items) != 2 || sub.Items[1].Kind != SAtom {
				*diags = append(*diags, makeDiag("E_SYNTAX", "import", sub.Span, `invalid or duplicate (as <lowercase_alias>) import option`, "", "error", nil))
				return
			}
			alias := strings.TrimSpace(sub.Items[1].Str)
			if !isValidImportAlias(alias) {
				*diags = append(*diags, makeDiag("E_BAD_IDENTIFIER", "import", sub.Items[1].Span,
					fmt.Sprintf("invalid namespace alias %q (must be lowercase alphanumeric/underscore and not a reserved word)", alias),
					"use a lowercase identifier, e.g., (as finance)", "error", nil))
				return
			}
			imp.Alias = alias
			hasAlias = true
		default:
			*diags = append(*diags, makeDiag("E_SYNTAX", "import", sub.Span, `import options only allow (sha256 "<64-hex>") or (as <alias>)`, "", "error", nil))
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
			diags = append(diags, makeDiag("E_UNKNOWN_TOPLEVEL", "top", form.Span, "top-level forms must be (module ...) (import ...) (skill ...) (type ...) (rule ...) (transform ...) (memory ...) (flow ...) (protocol ...)", "", "error", nil))
			continue
		}
		if macroHeads[h] {
			diags = append(diags, makeDiag("E_MACRO_FORBIDDEN", "top", form.Span, "macros are forbidden: "+h, "write out each rule / transform / memory / flow / protocol explicitly instead of generating code", "error", nil))
			continue
		}
		if globalHeads[h] {
			diags = append(diags, makeDiag("E_GLOBAL_STATE_FORBIDDEN", "top", form.Span, "global mutable state is forbidden: "+h, "pass values via rule / transform / memory (inputs ...) or flow states instead", "error", nil))
			continue
		}
		switch h {
		case "module":
			if len(form.Items) != 2 || (form.Items[1].Kind != SStr && form.Items[1].Kind != SAtom) {
				diags = append(diags, makeDiag("E_SYNTAX", "top", form.Span, `(module "name") requires a name`, "", "error", nil))
			} else {
				ast.Module = form.Items[1].Str
			}
		case "import":
			parseImport(form, &ast, &diags)
		case "skill":
			parseSkill(form, &ast, &diags)
		case "type":
			if len(form.Items) != 3 || form.Items[1].Kind != SAtom {
				diags = append(diags, makeDiag("E_SYNTAX", "top", form.Span, "invalid (type <name> <type>) syntax", "", "error", nil))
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
			diags = append(diags, makeDiag("E_UNKNOWN_TOPLEVEL", "top", form.Span, "unknown top-level form "+h, "valid top-level forms: module / import / skill / type / rule / transform / memory / flow / protocol / world", "error", nil))
		}
	}
	return ast, diags
}
