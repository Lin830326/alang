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
	Kind           ExprKind
	Name           string
	Int            int64
	Str            string
	Bool           bool
	Op             string
	Args           []*Expr
	FieldNames     []string // record_lit 的欄位名稱對照（與 Args 一一對應）
	RoundMode      string   // scale_mul 的捨入模式：round_floor | round_ceil | round_half_even
	VecElemRef     *TypeRef // vec_lit 的元素型別參考
	Span           Span
	Ty             *RType
	Epistemic      EpistemicLevel
	OpinionSources []string
	decLitOrigin   *Expr
	decLitScope    map[string]RType
}

// PromotionObligation 記錄 transform / rule / memory 內的認知晉升證明義務（由 Z3 驗證）。
type PromotionObligation struct {
	Kind           string // "quorum" | "verified"
	OpExpr         *Expr  // promote_quorum 的 opinion 運算式
	MinBelief      int64
	MaxUncertainty int64
	GuardExpr      *Expr // promote_verified 的布林守衛運算式
	Span           Span
	Scope          string // 出現在 "require" | "emit" | "ensures"
}

// evidence 回傳晉升時要成立的條件或意見。
func (p PromotionObligation) evidence() *Expr {
	if p.Kind == "quorum" {
		return p.OpExpr
	}
	return p.GuardExpr
}

// PathGuard 記錄短路控制流（and / or / implies / if）中先於目前子運算式求值的路徑守衛條件。
type PathGuard struct {
	Expr    *Expr
	Negated bool
}

// IndexBoundObligation 記錄向量索引存取 (at vec idx) 的邊界證明義務（由 Z3 驗證 0 <= idx < len(vec)）。
type IndexBoundObligation struct {
	VecExpr    *Expr
	IdxExpr    *Expr
	Span       Span
	Scope      string      // "require" | "emit" | "ensures"
	RequireIdx int         // 當 Scope == "require" 時為該 require/invariant 的索引（0-based），其餘為 -1
	PathGuards []PathGuard // 同運算式內先於 (at ...) 求值的短路路徑守衛
}

// ScaleMulOverflowObligation 記錄靜態端點可能溢位 int64 之 scale_mul 證明義務（由 Z3 在前置條件下驗證不溢位）。
type ScaleMulOverflowObligation struct {
	Expr       *Expr
	Span       Span
	Scope      string      // "require" | "emit" | "ensures"
	RequireIdx int         // 當 Scope == "require" 時為該 require/invariant 的索引（0-based），其餘為 -1
	PathGuards []PathGuard // 短路路徑守衛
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

// MemoryDecl 為結晶記憶帳本原語：支援 epoch、Merkle parent_hash、演化策略與帶溯源的不變量。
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

// ProtocolDecl 為 Agent-to-Agent 多方會話型別（Multiparty Session Types, MPST）原語。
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

// ImportDecl 記錄頂層模組匯入宣告：(import "path.alang")、(import "path.alang" (sha256 "...")) 或 (import "path.alang" (as alias))。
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
