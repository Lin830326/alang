package alang

// Span records a 1-based source location.
type Span struct {
	Line int `json:"line"`
	Col  int `json:"col"`
}

// SExprKind distinguishes S-expression node kinds.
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

// Diagnostic is a machine-readable structured diagnostic (fields match the TS implementation).
type Diagnostic struct {
	Severity       string `json:"severity"`
	Code           string `json:"code"`
	Unit           string `json:"unit"`
	File           string `json:"file,omitempty"`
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

// ---------- Types ----------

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
	TyRecord  TypeKind = "record"
	TyVec     TypeKind = "vec"
	TyOpinion TypeKind = "opinion"
)

type RecordFieldSpec struct {
	Name string
	Type TypeRef
	Span Span
}

type TypeSpec struct {
	Kind   TypeKind
	Min    int64
	Max    int64
	MinRaw string
	MaxRaw string
	Scale  int
	Values []string
	Fields []RecordFieldSpec
	Elem   *TypeRef
}

type TypeRef struct {
	IsNamed           bool
	Name              string
	Spec              TypeSpec
	Epistemic         EpistemicLevel
	ExplicitEpistemic bool
	Span              Span
}

type TypeDecl struct {
	Name       string
	Ref        TypeRef
	Span       Span
	SourceFile string
}

type RType struct {
	Kind              TypeKind
	Min               int64
	Max               int64
	Scale             int
	Values            []string
	Name              string
	Lit               string
	Fields            []ResolvedField
	Elem              *RType
	Epistemic         EpistemicLevel
	ExplicitEpistemic bool
	smtLeaves         int64
}

type ResolvedField struct {
	Name string
	Ty   RType
}

// ---------- Expressions ----------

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
	Kind           ExprKind
	Name           string
	Int            int64
	Str            string
	Bool           bool
	Op             string
	Args           []*Expr
	FieldNames     []string // Field names for record_lit (1:1 with Args)
	RoundMode      string   // Rounding mode for scale_mul: round_floor | round_ceil | round_half_even
	VecElemRef     *TypeRef // Element type reference for vec_lit
	Span           Span
	Ty             *RType
	Epistemic      EpistemicLevel
	OpinionSources []string
	decLitOrigin   *Expr
	decLitScope    map[string]RType
}

// PromotionObligation records a cognitive promotion proof obligation in transform / rule / memory (verified by Z3).
type PromotionObligation struct {
	Kind           string // "quorum" | "verified"
	OpExpr         *Expr  // Opinion expression for promote_quorum
	MinBelief      int64
	MaxUncertainty int64
	GuardExpr      *Expr // Boolean guard expression for promote_verified
	Span           Span
	Scope          string // Appears in "require" | "emit" | "ensures"
}

// evidence returns the condition or opinion that must hold for promotion.
func (p PromotionObligation) evidence() *Expr {
	if p.Kind == "quorum" {
		return p.OpExpr
	}
	return p.GuardExpr
}

// PathGuard records a short-circuit control-flow guard (and / or / implies / if) evaluated prior to the current subexpression.
type PathGuard struct {
	Expr    *Expr
	Negated bool
}

// IndexBoundObligation records a vector index access (at vec idx) bounds proof obligation (verified by Z3: 0 <= idx < len(vec)).
type IndexBoundObligation struct {
	VecExpr    *Expr
	IdxExpr    *Expr
	Span       Span
	Scope      string      // "require" | "emit" | "ensures"
	RequireIdx int         // 0-based index of the require/invariant when Scope == "require"; -1 otherwise
	PathGuards []PathGuard // Short-circuit path guards evaluated before (at ...) in the same expression
}

// ScaleMulOverflowObligation records a scale_mul proof obligation whose static endpoints may overflow int64 (verified by Z3 under preconditions).
type ScaleMulOverflowObligation struct {
	Expr       *Expr
	Span       Span
	Scope      string      // "require" | "emit" | "ensures"
	RequireIdx int         // 0-based index of the require/invariant when Scope == "require"; -1 otherwise
	PathGuards []PathGuard // Short-circuit path guards
}

// ---------- skill / rule / transform / memory / flow / protocol ----------

type SkillDecl struct {
	Name string
	When string
	Span Span
}

type InputDecl struct {
	Name              string
	Type              TypeRef
	Epistemic         EpistemicLevel
	ExplicitEpistemic bool
	Span              Span
}

type RequireClause struct {
	Expr   *Expr
	Code   string
	Note   string
	Author string
	Span   Span
}

type EmitClause struct {
	Field string
	Expr  *Expr
	Span  Span
}

type RuleDecl struct {
	Name              string
	Inputs            []InputDecl
	Requires          []RequireClause
	Span              Span
	SourceFile        string
	Resolved          []ResolvedField
	Promotions        []PromotionObligation
	IndexBounds       []IndexBoundObligation
	ScaleMulOverflows []ScaleMulOverflowObligation
}

type TransformDecl struct {
	Name              string
	Inputs            []InputDecl
	Outputs           []InputDecl
	Requires          []RequireClause
	Emits             []EmitClause
	Ensures           []RequireClause
	Span              Span
	SourceFile        string
	ResolvedInputs    []ResolvedField
	ResolvedOutputs   []ResolvedField
	Promotions        []PromotionObligation
	IndexBounds       []IndexBoundObligation
	ScaleMulOverflows []ScaleMulOverflowObligation
}

// MemoryDecl is the crystallized memory ledger primitive supporting epoch, Merkle parent_hash, evolution policy, and provenance-tracked invariants.
type MemoryDecl struct {
	Name              string
	Epoch             int64
	ParentHash        string
	Evolution         string // "tighten" | "relax" | "invariant"
	Inputs            []InputDecl
	Invariants        []RequireClause
	Span              Span
	SourceFile        string
	Resolved          []ResolvedField
	Promotions        []PromotionObligation
	IndexBounds       []IndexBoundObligation
	ScaleMulOverflows []ScaleMulOverflowObligation
}

type RuleProof struct {
	Unit                   string                    `json:"unit"`
	Kind                   string                    `json:"kind"`
	Witness                map[string]any            `json:"witness,omitempty"`
	RequireCounterexamples map[string]map[string]any `json:"require_counterexamples"`
	ProvenProperties       []string                  `json:"proven_properties"`
	RuntimeEnforced        []string                  `json:"runtime_enforced,omitempty"`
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
	Name           string
	States         []string
	StateSpans     map[string]Span
	Start          string
	Ends           []string
	Effects        []string
	Gates          []string
	GatePrincipals map[string]string // gate -> "any" | "human" | "verifier" | "agent"
	Budgets        []BudgetDecl
	RequireGates   []RequireGate
	RequireRules   []RequireRule
	Edges          []EdgeDecl
	Span           Span
	SourceFile     string
}

// ProtocolDecl is the Agent-to-Agent Multiparty Session Types (MPST) primitive.
type ProtoNode struct {
	Kind            string // "step" | "choice" | "loop_to"
	ID              string
	From            string
	To              string
	MsgName         string
	PayloadType     TypeRef
	ResolvedPayload *RType
	RequiresRules   []string
	AtRole          string
	Branches        []ProtoBranch
	LoopTarget      string
	UsesBudgets     []string
	Span            Span
}

type ProtoBranch struct {
	Name  string
	Nodes []ProtoNode
	Span  Span
}

type ProtocolDecl struct {
	Name       string
	Roles      []string
	Budgets    []BudgetDecl
	DeadlineMs int64
	Nodes      []ProtoNode
	Span       Span
	SourceFile string
}

// ImportDecl records a top-level module import declaration: (import "path.alang"), (import "path.alang" (sha256 "...")), or (import "path.alang" (as alias)).
type ImportDecl struct {
	Path      string
	PinSHA256 string
	Alias     string
	Span      Span
}

type ProgramAst struct {
	Module        string
	Imports       []ImportDecl
	ImportAliases map[string]bool `json:"-"`
	Skill         *SkillDecl
	Types         []TypeDecl
	Rules         []RuleDecl
	Transforms    []TransformDecl
	Memories      []MemoryDecl
	Flows         []FlowDecl
	Protocols     []ProtocolDecl
	Worlds        []WorldDecl
}
