package alang

// Span 記錄原始碼位置（1-based）。
type Span struct {
	Line int `json:"line"`
	Col  int `json:"col"`
}

// SExprKind 區分 S-expression 節點型態。
type SExprKind string

const (
	SAtom SExprKind = "atom"
	SStr  SExprKind = "str"
	SNum  SExprKind = "num"
	SDec  SExprKind = "dec"
	SList SExprKind = "list"
)

type SExpr struct {
	Kind  SExprKind
	Str   string
	Num   int64
	Items []SExpr
	Span  Span
}

// Diagnostic 為機器可讀的結構化診斷（與 TS 版欄位完全一致）。
type Diagnostic struct {
	Severity       string `json:"severity"`
	Code           string `json:"code"`
	Unit           string `json:"unit"`
	Line           int    `json:"line"`
	Col            int    `json:"col"`
	Message        string `json:"message"`
	Counterexample any    `json:"counterexample,omitempty"`
	FixHint        string `json:"fix_hint,omitempty"`
}

func makeDiag(code, unit string, span Span, message, fixHint, severity string, cex any) Diagnostic {
	if severity == "" {
		severity = "error"
	}
	return Diagnostic{
		Severity:       severity,
		Code:           code,
		Unit:           unit,
		Line:           span.Line,
		Col:            span.Col,
		Message:        message,
		Counterexample: cex,
		FixHint:        fixHint,
	}
}

func HasError(diags []Diagnostic) bool {
	for _, d := range diags {
		if d.Severity == "error" {
			return true
		}
	}
	return false
}

// ---------- 型別 ----------

type TypeKind string

const (
	TyInt     TypeKind = "int"
	TyDecimal TypeKind = "decimal"
	TyStr     TypeKind = "str"
	TyBool    TypeKind = "bool"
	TyDate    TypeKind = "date"
	TyEnum    TypeKind = "enum"
	TyStrLit  TypeKind = "strlit"
	TyDecLit  TypeKind = "declit"
)

type TypeSpec struct {
	Kind   TypeKind
	Min    int64
	Max    int64
	MinRaw string
	MaxRaw string
	Scale  int
	Values []string
}

type TypeRef struct {
	IsNamed bool
	Name    string
	Spec    TypeSpec
	Span    Span
}

type TypeDecl struct {
	Name string
	Ref  TypeRef
	Span Span
}

type RType struct {
	Kind   TypeKind
	Min    int64
	Max    int64
	Scale  int
	Values []string
	Name   string
	Lit    string
}

type ResolvedField struct {
	Name string
	Ty   RType
}

// ---------- 運算式 ----------

type ExprKind string

const (
	ExprVar  ExprKind = "var"
	ExprInt  ExprKind = "int"
	ExprDec  ExprKind = "dec"
	ExprStr  ExprKind = "str"
	ExprBool ExprKind = "bool"
	ExprCall ExprKind = "call"
)

type Expr struct {
	Kind ExprKind
	Name string
	Int  int64
	Str  string
	Bool bool
	Op   string
	Args []*Expr
	Span Span
	Ty   *RType
}

// ---------- rule / transform / flow ----------

type InputDecl struct {
	Name string
	Type TypeRef
	Span Span
}

type RequireClause struct {
	Expr *Expr
	Code string
	Span Span
}

type EmitClause struct {
	Field string
	Expr  *Expr
	Span  Span
}

type RuleDecl struct {
	Name     string
	Inputs   []InputDecl
	Requires []RequireClause
	Span     Span
	Resolved []ResolvedField
}

type TransformDecl struct {
	Name            string
	Inputs          []InputDecl
	Outputs         []InputDecl
	Requires        []RequireClause
	Emits           []EmitClause
	Span            Span
	ResolvedInputs  []ResolvedField
	ResolvedOutputs []ResolvedField
}

type RuleProof struct {
	Unit                   string                    `json:"unit"`
	Kind                   string                    `json:"kind"`
	Witness                map[string]any            `json:"witness,omitempty"`
	RequireCounterexamples map[string]map[string]any `json:"require_counterexamples"`
	ProvenProperties       []string                  `json:"proven_properties"`
}

type EdgeDecl struct {
	From          string
	To            string
	Action        string
	Passes        []string
	ClearsGates   []string
	ClearsRules   []string
	Effects       []string
	RequiresRules []string
	UsesBudgets   []string
	MaxLoops      *int64
	Span          Span
}

type BudgetDecl struct {
	Name  string
	Limit int64
	Span  Span
}

type RequireGate struct {
	Effect string
	Gate   string
	Span   Span
}

type RequireRule struct {
	Effect string
	Rule   string
	Span   Span
}

type FlowDecl struct {
	Name         string
	States       []string
	StateSpans   map[string]Span
	Start        string
	Ends         []string
	Effects      []string
	Gates        []string
	Budgets      []BudgetDecl
	RequireGates []RequireGate
	RequireRules []RequireRule
	Edges        []EdgeDecl
	Span         Span
}

type ProgramAst struct {
	Module     string
	Types      []TypeDecl
	Rules      []RuleDecl
	Transforms []TransformDecl
	Flows      []FlowDecl
}
