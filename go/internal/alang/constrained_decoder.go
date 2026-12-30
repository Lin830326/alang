package alang

import (
	"bytes"
	"encoding/json"
	"fmt"
	"sort"
	"strconv"
	"strings"
)

// PrefixValidation holds the live type-stack validation and valid token mask result from the linear SSA (.alir) prefix automaton.
type PrefixValidation struct {
	ValidPrefix      bool     `json:"valid_prefix"`
	CompleteLine     bool     `json:"complete_line"`
	ExpectedCategory string   `json:"expected_category"`
	AllowedTokens    []string `json:"allowed_tokens"`
	Reason           string   `json:"reason,omitempty"`
}

// allALIRValidOpcodes lists all supported ALIR opcodes in fixed logical order for token masking and grammar export.
var allALIRValidOpcodes = []string{
	"var", "int", "dec", "str", "bool",
	"eq", "ne", "lt", "le", "gt", "ge",
	"add", "sub", "mul_bounded", "min", "max", "abs", "scale_mul", "let",
	"and", "or", "not", "imp", "if", "in",
	"len", "trim", "upper", "lower", "date", "date_diff",
	"get", "record_lit",
	"opinion", "belief", "disbelief", "uncertainty", "expected_prob",
	"decay", "consensus", "promote_quorum", "promote_verified",
}

var alirRoundModes = []string{"round_floor", "round_ceil", "round_half_even"}
var alirEpistemicLevels = []string{"axiom", "verified", "grounded", "claim", "untrusted"}

// specializedSymbols extracts all declared identifiers in scope from an existing ProgramAst to specialize constrained decoding grammars.
type specializedSymbols struct {
	Vars         []string // Input variable names without leading '%'
	Types        []string // Declared named types
	Outputs      []string // Transform output field names
	RecordFields []string // Record field names
}

func extractSpecializedSymbols(ast *ProgramAst) specializedSymbols {
	if ast == nil {
		return specializedSymbols{}
	}
	varSet := map[string]bool{}
	typeSet := map[string]bool{}
	outSet := map[string]bool{}
	fieldSet := map[string]bool{}

	var collectFields func(ref TypeRef)
	collectFields = func(ref TypeRef) {
		if ref.IsNamed {
			return
		}
		if ref.Spec.Kind == TyRecord {
			for _, f := range ref.Spec.Fields {
				if f.Name != "" {
					fieldSet[f.Name] = true
				}
				collectFields(f.Type)
			}
		} else if ref.Spec.Kind == TyVec && ref.Spec.Elem != nil {
			collectFields(*ref.Spec.Elem)
		}
	}

	for _, td := range ast.Types {
		if td.Name != "" {
			typeSet[td.Name] = true
		}
		collectFields(td.Ref)
	}
	for _, r := range ast.Rules {
		for _, in := range r.Inputs {
			if in.Name != "" {
				varSet[in.Name] = true
			}
			collectFields(in.Type)
		}
	}
	for _, tr := range ast.Transforms {
		for _, in := range tr.Inputs {
			if in.Name != "" {
				varSet[in.Name] = true
			}
			collectFields(in.Type)
		}
		for _, out := range tr.Outputs {
			if out.Name != "" {
				outSet[out.Name] = true
			}
			collectFields(out.Type)
		}
	}
	for _, m := range ast.Memories {
		for _, in := range m.Inputs {
			if in.Name != "" {
				varSet[in.Name] = true
			}
			collectFields(in.Type)
		}
	}

	toSorted := func(m map[string]bool) []string {
		out := make([]string, 0, len(m))
		for k := range m {
			out = append(out, k)
		}
		sort.Strings(out)
		return out
	}

	return specializedSymbols{
		Vars:         toSorted(varSet),
		Types:        toSorted(typeSet),
		Outputs:      toSorted(outSet),
		RecordFields: toSorted(fieldSet),
	}
}

func quoteGrammarLiteral(s string) string {
	b, _ := json.Marshal(s)
	return string(b)
}

func joinGrammarAlternation(items []string, prefix string) string {
	parts := make([]string, len(items))
	for i, it := range items {
		parts[i] = quoteGrammarLiteral(prefix + it)
	}
	return strings.Join(parts, " | ")
}

// ExportConstrainedGrammar exports the bracket-free linear SSA .alir syntax as a constrained decoding grammar:
//   - "gbnf"        : llama.cpp GBNF grammar
//   - "lark"        : vLLM / Outlines Lark CFG grammar
//   - "json_schema" : structured .alir instruction stream JSON Schema (Draft 2020-12)
//
// When a non-nil ast is provided, the grammar is specialized to only allow variables (%<name>), named types, and output fields declared in that spec.
func ExportConstrainedGrammar(format string, ast *ProgramAst) (string, error) {
	syms := extractSpecializedSymbols(ast)
	switch strings.ToLower(strings.TrimSpace(format)) {
	case "gbnf":
		return exportALIRGBNF(syms), nil
	case "lark":
		return exportALIRLark(syms), nil
	case "json_schema":
		return exportALIRJSONSchema(syms)
	default:
		return "", fmt.Errorf("unsupported constrained decoding grammar format %q (supported: gbnf | lark | json_schema)", format)
	}
}

func exportALIRGBNF(syms specializedSymbols) string {
	varRule := `"%" ident`
	if len(syms.Vars) > 0 {
		varRule = joinGrammarAlternation(syms.Vars, "%")
	}
	namedTypeRule := `"ref:" type-ident`
	typeNameRule := `type-ident`
	if len(syms.Types) > 0 {
		namedTypeRule = joinGrammarAlternation(syms.Types, "ref:")
		typeNameRule = joinGrammarAlternation(syms.Types, "")
	}
	emitFieldRule := `ident`
	if len(syms.Outputs) > 0 {
		emitFieldRule = joinGrammarAlternation(syms.Outputs, "")
	}
	recordFieldRule := `ident`
	if len(syms.RecordFields) > 0 {
		recordFieldRule = joinGrammarAlternation(syms.RecordFields, "")
	}

	var sb strings.Builder
	sb.WriteString("# A-Lang Omega .alir Constrained Decoding Grammar (llama.cpp GBNF)\n")
	if len(syms.Vars) > 0 || len(syms.Types) > 0 {
		fmt.Fprintf(&sb, "# Specialized for %d declared variable(s) and %d declared type(s)\n", len(syms.Vars), len(syms.Types))
	}
	sb.WriteString("\n")
	sb.WriteString(`root ::= header module-decl? skill-decl? type-decl* body-decl+
header ::= "ALIR 1.0" nl
module-decl ::= "MODULE " quoted-str nl
skill-decl ::= "SKILL " quoted-str " " quoted-str nl
type-decl ::= "TYPE " type-ident " " flat-type nl
body-decl ::= unit-decl | flow-decl | proto-decl

unit-decl ::= unit-header in-decl* out-decl* ssa-instr* clause-decl* emit-decl* ens-decl* "ENDUNIT" nl
unit-header ::= ("UNIT rule " ident | "UNIT transform " ident | "UNIT memory " ident " epoch " uint " parent " quoted-str " evo " evo-mode) nl
evo-mode ::= "tighten" | "relax" | "invariant"

in-decl ::= indent "IN " ident " " flat-type (" ep " epistemic)? nl
out-decl ::= indent "OUT " ident " " flat-type (" ep " epistemic)? nl

ssa-instr ::= indent ssa-ref " " ssa-op nl
ssa-op ::= "var " var-ref
         | "int " int-lit
         | "dec " dec-lit
         | "str " quoted-str
         | "bool " bool-lit
         | unary-op " " ssa-ref
         | binary-op " " ssa-ref " " ssa-ref
         | variadic-op " " ssa-ref " " ssa-ref (" " ssa-ref)*
         | "if " ssa-ref " " ssa-ref " " ssa-ref
         | "let " ident " " ssa-ref " " ssa-ref
         | "get " ssa-ref " " field-name
         | "scale_mul " ssa-ref " " ssa-ref " " ssa-ref " " round-mode
         | "record_lit " type-name (" " field-name "=" ssa-ref)+
         | "opinion " ssa-ref " " ssa-ref " " ssa-ref " " ssa-ref
         | "promote_quorum " ssa-ref " " ssa-ref " " ssa-ref " " ssa-ref
         | "promote_verified " ssa-ref " " ssa-ref

unary-op ::= "not" | "len" | "abs" | "trim" | "upper" | "lower" | "date" | "belief" | "disbelief" | "uncertainty" | "expected_prob"
binary-op ::= "eq" | "ne" | "lt" | "le" | "gt" | "ge" | "add" | "sub" | "mul_bounded" | "imp" | "date_diff" | "min" | "max" | "consensus" | "decay"
variadic-op ::= "and" | "or" | "in"
round-mode ::= "round_floor" | "round_ceil" | "round_half_even"

clause-decl ::= indent ("REQ" | "INV") " " ssa-ref " " quoted-str (" NOTE " quoted-str)? (" AUTHOR " quoted-str)? nl
emit-decl ::= indent "EMIT " emit-field " " ssa-ref nl
ens-decl ::= indent "ENS " ssa-ref " " quoted-str nl

flow-decl ::= "FLOW " ident nl flow-line* "ENDFLOW" nl
flow-line ::= indent ("STATES " ident (" " ident)* | "START " ident | "ENDS " ident (" " ident)* | "EFFECTS " ident (" " ident)* | "GATES " gate-spec (" " gate-spec)* | "BUDGET " ident " " uint | "REQ_GATE " ident " " ident | "REQ_RULE " ident " " ident | edge-decl) nl
gate-spec ::= ident (":" ("any" | "human" | "verifier" | "agent"))?
edge-decl ::= "EDGE " ident " " ident " " quoted-str (" PASS " ident-csv)? (" CLEAR_G " ident-csv)? (" CLEAR_R " ident-csv)? (" REQ_R " ident-csv)? (" EFF " ident-csv)? (" BUD " ident-csv)? (" MAX " uint)?

proto-decl ::= "PROTO " ident nl proto-line* "ENDPROTO" nl
proto-line ::= indent ("ROLES " ident (" " ident)* | "BUDGET " ident " " uint | "DEADLINE " uint | "STEP " ident " " ident " " ident " " ident " " flat-type (" REQ_R " ident-csv)? | "CHOICE " ident | "BRANCH " ident | "ENDBRANCH" | "ENDCHOICE" | "LOOP " ident " " ident-csv) nl

flat-type ::= base-type ("@" epistemic)?
base-type ::= named-type
            | "bool" | "date" | "opinion"
            | "int:" int-lit ":" int-lit
            | "dec:" dec-or-int ":" dec-or-int ":" uint
            | "str:" uint ":" uint
            | "enum:" quoted-str ("," quoted-str)*
            | "vec:" uint ":" uint ":" flat-type
            | "rec:" ident "=" flat-type (";" ident "=" flat-type)*

epistemic ::= "axiom" | "verified" | "grounded" | "claim" | "untrusted"
ssa-ref ::= "@" uint
bool-lit ::= "true" | "false"
ident-csv ::= ident ("," ident)*
ident ::= [a-z] [a-z0-9_]*
type-ident ::= [A-Za-z] [A-Za-z0-9_]*
uint ::= [0-9]+
int-lit ::= "-"? [0-9]+
dec-lit ::= "-"? [0-9]+ "." [0-9]+
dec-or-int ::= "-"? [0-9]+ ("." [0-9]+)?
quoted-str ::= "\"" ([^"\\] | "\\" ["\\nt])* "\""
indent ::= "  "
nl ::= "\n"
`)
	sb.WriteString("\n# Specialized identifier productions\n")
	fmt.Fprintf(&sb, "var-ref ::= %s\n", varRule)
	fmt.Fprintf(&sb, "named-type ::= %s\n", namedTypeRule)
	fmt.Fprintf(&sb, "type-name ::= %s\n", typeNameRule)
	fmt.Fprintf(&sb, "emit-field ::= %s\n", emitFieldRule)
	fmt.Fprintf(&sb, "field-name ::= %s\n", recordFieldRule)
	return sb.String()
}

func exportALIRLark(syms specializedSymbols) string {
	varRule := `"%" IDENT`
	if len(syms.Vars) > 0 {
		varRule = joinGrammarAlternation(syms.Vars, "%")
	}
	namedTypeRule := `"ref:" TYPE_IDENT`
	typeNameRule := `TYPE_IDENT`
	if len(syms.Types) > 0 {
		namedTypeRule = joinGrammarAlternation(syms.Types, "ref:")
		typeNameRule = joinGrammarAlternation(syms.Types, "")
	}
	emitFieldRule := `IDENT`
	if len(syms.Outputs) > 0 {
		emitFieldRule = joinGrammarAlternation(syms.Outputs, "")
	}
	recordFieldRule := `IDENT`
	if len(syms.RecordFields) > 0 {
		recordFieldRule = joinGrammarAlternation(syms.RecordFields, "")
	}

	var sb strings.Builder
	sb.WriteString("// A-Lang Omega .alir Constrained Decoding Grammar (vLLM / Outlines Lark CFG)\n")
	if len(syms.Vars) > 0 || len(syms.Types) > 0 {
		fmt.Fprintf(&sb, "// Specialized for %d declared variable(s) and %d declared type(s)\n", len(syms.Vars), len(syms.Types))
	}
	sb.WriteString("\n")
	sb.WriteString(`start: header module_decl? skill_decl? type_decl* body_decl+
header: "ALIR 1.0" NL
module_decl: "MODULE " QUOTED_STR NL
skill_decl: "SKILL " QUOTED_STR " " QUOTED_STR NL
type_decl: "TYPE " TYPE_IDENT " " flat_type NL
body_decl: unit_decl | flow_decl | proto_decl

unit_decl: unit_header in_decl* out_decl* ssa_instr* clause_decl* emit_decl* ens_decl* "ENDUNIT" NL
unit_header: ("UNIT rule " IDENT | "UNIT transform " IDENT | "UNIT memory " IDENT " epoch " UINT " parent " QUOTED_STR " evo " evo_mode) NL
evo_mode: "tighten" | "relax" | "invariant"

in_decl: INDENT "IN " IDENT " " flat_type (" ep " epistemic)? NL
out_decl: INDENT "OUT " IDENT " " flat_type (" ep " epistemic)? NL

ssa_instr: INDENT SSA_REF " " ssa_op NL
ssa_op: "var " var_ref
      | "int " INT_LIT
      | "dec " DEC_LIT
      | "str " QUOTED_STR
      | "bool " BOOL_LIT
      | unary_op " " SSA_REF
      | binary_op " " SSA_REF " " SSA_REF
      | variadic_op " " SSA_REF " " SSA_REF (" " SSA_REF)*
      | "if " SSA_REF " " SSA_REF " " SSA_REF
      | "let " IDENT " " SSA_REF " " SSA_REF
      | "get " SSA_REF " " field_name
      | "scale_mul " SSA_REF " " SSA_REF " " SSA_REF " " round_mode
      | "record_lit " type_name (" " field_name "=" SSA_REF)+
      | "opinion " SSA_REF " " SSA_REF " " SSA_REF " " SSA_REF
      | "promote_quorum " SSA_REF " " SSA_REF " " SSA_REF " " SSA_REF
      | "promote_verified " SSA_REF " " SSA_REF

unary_op: "not" | "len" | "abs" | "trim" | "upper" | "lower" | "date" | "belief" | "disbelief" | "uncertainty" | "expected_prob"
binary_op: "eq" | "ne" | "lt" | "le" | "gt" | "ge" | "add" | "sub" | "mul_bounded" | "imp" | "date_diff" | "min" | "max" | "consensus" | "decay"
variadic_op: "and" | "or" | "in"
round_mode: "round_floor" | "round_ceil" | "round_half_even"

clause_decl: INDENT ("REQ" | "INV") " " SSA_REF " " QUOTED_STR (" NOTE " QUOTED_STR)? (" AUTHOR " QUOTED_STR)? NL
emit_decl: INDENT "EMIT " emit_field " " SSA_REF NL
ens_decl: INDENT "ENS " SSA_REF " " QUOTED_STR NL

flow_decl: "FLOW " IDENT NL flow_line* "ENDFLOW" NL
flow_line: INDENT ("STATES " IDENT (" " IDENT)* | "START " IDENT | "ENDS " IDENT (" " IDENT)* | "EFFECTS " IDENT (" " IDENT)* | "GATES " gate_spec (" " gate_spec)* | "BUDGET " IDENT " " UINT | "REQ_GATE " IDENT " " IDENT | "REQ_RULE " IDENT " " IDENT | edge_decl) NL
gate_spec: IDENT (":" ("any" | "human" | "verifier" | "agent"))?
edge_decl: "EDGE " IDENT " " IDENT " " QUOTED_STR (" PASS " ident_csv)? (" CLEAR_G " ident_csv)? (" CLEAR_R " ident_csv)? (" REQ_R " ident_csv)? (" EFF " ident_csv)? (" BUD " ident_csv)? (" MAX " UINT)?

proto_decl: "PROTO " IDENT NL proto_line* "ENDPROTO" NL
proto_line: INDENT ("ROLES " IDENT (" " IDENT)* | "BUDGET " IDENT " " UINT | "DEADLINE " UINT | "STEP " IDENT " " IDENT " " IDENT " " IDENT " " flat_type (" REQ_R " ident_csv)? | "CHOICE " IDENT | "BRANCH " IDENT | "ENDBRANCH" | "ENDCHOICE" | "LOOP " IDENT " " ident_csv) NL

flat_type: base_type ("@" epistemic)?
base_type: named_type
         | "bool" | "date" | "opinion"
         | "int:" INT_LIT ":" INT_LIT
         | "dec:" DEC_OR_INT ":" DEC_OR_INT ":" UINT
         | "str:" UINT ":" UINT
         | "enum:" QUOTED_STR ("," QUOTED_STR)*
         | "vec:" UINT ":" UINT ":" flat_type
         | "rec:" IDENT "=" flat_type (";" IDENT "=" flat_type)*

epistemic: "axiom" | "verified" | "grounded" | "claim" | "untrusted"
ident_csv: IDENT ("," IDENT)*

// Specialized identifier rules
`)
	fmt.Fprintf(&sb, "var_ref: %s\n", varRule)
	fmt.Fprintf(&sb, "named_type: %s\n", namedTypeRule)
	fmt.Fprintf(&sb, "type_name: %s\n", typeNameRule)
	fmt.Fprintf(&sb, "emit_field: %s\n", emitFieldRule)
	fmt.Fprintf(&sb, "field_name: %s\n", recordFieldRule)
	sb.WriteString(`
SSA_REF: /@[0-9]+/
BOOL_LIT: "true" | "false"
IDENT: /[a-z][a-z0-9_]*/
TYPE_IDENT: /[A-Za-z][A-Za-z0-9_]*/
UINT: /[0-9]+/
INT_LIT: /-?[0-9]+/
DEC_LIT: /-?[0-9]+\.[0-9]+/
DEC_OR_INT: /-?[0-9]+(\.[0-9]+)?/
QUOTED_STR: /"([^"\\]|\\["\\nt])*"/
INDENT: "  "
NL: /\n/
`)
	return sb.String()
}

func exportALIRJSONSchema(syms specializedSymbols) (string, error) {
	varRefSchema := map[string]any{
		"type":    "string",
		"pattern": `^%[a-z][a-z0-9_]*$`,
	}
	if len(syms.Vars) > 0 {
		enumVars := make([]string, len(syms.Vars))
		for i, v := range syms.Vars {
			enumVars[i] = "%" + v
		}
		varRefSchema = map[string]any{
			"type": "string",
			"enum": enumVars,
		}
	}

	typeNameSchema := map[string]any{
		"type":    "string",
		"pattern": `^[A-Za-z][A-Za-z0-9_]*$`,
	}
	namedTypeRefSchema := map[string]any{
		"type":    "string",
		"pattern": `^ref:[A-Za-z][A-Za-z0-9_]*$`,
	}
	if len(syms.Types) > 0 {
		refTypes := make([]string, len(syms.Types))
		for i, t := range syms.Types {
			refTypes[i] = "ref:" + t
		}
		typeNameSchema = map[string]any{
			"type": "string",
			"enum": syms.Types,
		}
		namedTypeRefSchema = map[string]any{
			"type": "string",
			"enum": refTypes,
		}
	}

	emitFieldSchema := map[string]any{
		"type":    "string",
		"pattern": `^[a-z][a-z0-9_]*$`,
	}
	if len(syms.Outputs) > 0 {
		emitFieldSchema = map[string]any{
			"type": "string",
			"enum": syms.Outputs,
		}
	}

	fieldNameSchema := map[string]any{
		"type":    "string",
		"pattern": `^[a-z][a-z0-9_]*$`,
	}
	if len(syms.RecordFields) > 0 {
		fieldNameSchema = map[string]any{
			"type": "string",
			"enum": syms.RecordFields,
		}
	}

	unaryOps := []string{"not", "len", "abs", "trim", "upper", "lower", "date", "belief", "disbelief", "uncertainty", "expected_prob"}
	binaryOps := []string{"eq", "ne", "lt", "le", "gt", "ge", "add", "sub", "mul_bounded", "imp", "date_diff", "min", "max", "consensus", "decay"}
	variadicOps := []string{"and", "or", "in"}

	schema := map[string]any{
		"$schema":     "https://json-schema.org/draft/2020-12/schema",
		"title":       "ALIRInstructionStream",
		"description": "Structured zero-bracket linear SSA instruction stream for A-Lang Omega (.alir 1.0).",
		"type":        "object",
		"required":    []string{"version", "units"},
		"properties": map[string]any{
			"version": map[string]any{"type": "string", "const": "1.0"},
			"module":  map[string]any{"type": "string"},
			"types": map[string]any{
				"type": "array",
				"items": map[string]any{
					"type":     "object",
					"required": []string{"name", "type"},
					"properties": map[string]any{
						"name": map[string]any{"$ref": "#/$defs/type_name"},
						"type": map[string]any{"$ref": "#/$defs/flat_type"},
					},
					"additionalProperties": false,
				},
			},
			"units": map[string]any{
				"type": "array",
				"items": map[string]any{
					"$ref": "#/$defs/unit",
				},
			},
		},
		"additionalProperties": false,
		"$defs": map[string]any{
			"ssa_ref": map[string]any{
				"type":    "string",
				"pattern": `^@[0-9]+$`,
			},
			"var_ref":        varRefSchema,
			"type_name":      typeNameSchema,
			"named_type_ref": namedTypeRefSchema,
			"emit_field":     emitFieldSchema,
			"field_name":     fieldNameSchema,
			"epistemic_level": map[string]any{
				"type": "string",
				"enum": alirEpistemicLevels,
			},
			"round_mode": map[string]any{
				"type": "string",
				"enum": alirRoundModes,
			},
			"flat_type": map[string]any{
				"oneOf": []any{
					map[string]any{"$ref": "#/$defs/named_type_ref"},
					map[string]any{
						"type":    "string",
						"pattern": `^(bool|date|opinion|int:-?[0-9]+:-?[0-9]+|dec:-?[0-9]+(\.[0-9]+)?:-?[0-9]+(\.[0-9]+)?:[0-9]+|str:[0-9]+:[0-9]+|enum:.+|vec:[0-9]+:[0-9]+:.+|rec:.+)(@(axiom|verified|grounded|claim|untrusted))?$`,
					},
				},
			},
			"io_decl": map[string]any{
				"type":     "object",
				"required": []string{"name", "type"},
				"properties": map[string]any{
					"name":      map[string]any{"type": "string", "pattern": `^[a-z][a-z0-9_]*$`},
					"type":      map[string]any{"$ref": "#/$defs/flat_type"},
					"epistemic": map[string]any{"$ref": "#/$defs/epistemic_level"},
				},
				"additionalProperties": false,
			},
			"instruction": map[string]any{
				"oneOf": []any{
					map[string]any{
						"type":     "object",
						"required": []string{"id", "op", "var"},
						"properties": map[string]any{
							"id":  map[string]any{"$ref": "#/$defs/ssa_ref"},
							"op":  map[string]any{"const": "var"},
							"var": map[string]any{"$ref": "#/$defs/var_ref"},
						},
						"additionalProperties": false,
					},
					map[string]any{
						"type":     "object",
						"required": []string{"id", "op", "value"},
						"properties": map[string]any{
							"id":    map[string]any{"$ref": "#/$defs/ssa_ref"},
							"op":    map[string]any{"const": "int"},
							"value": map[string]any{"type": "integer"},
						},
						"additionalProperties": false,
					},
					map[string]any{
						"type":     "object",
						"required": []string{"id", "op", "value"},
						"properties": map[string]any{
							"id":    map[string]any{"$ref": "#/$defs/ssa_ref"},
							"op":    map[string]any{"const": "dec"},
							"value": map[string]any{"type": "string", "pattern": `^-?[0-9]+\.[0-9]+$`},
						},
						"additionalProperties": false,
					},
					map[string]any{
						"type":     "object",
						"required": []string{"id", "op", "value"},
						"properties": map[string]any{
							"id":    map[string]any{"$ref": "#/$defs/ssa_ref"},
							"op":    map[string]any{"const": "str"},
							"value": map[string]any{"type": "string"},
						},
						"additionalProperties": false,
					},
					map[string]any{
						"type":     "object",
						"required": []string{"id", "op", "value"},
						"properties": map[string]any{
							"id":    map[string]any{"$ref": "#/$defs/ssa_ref"},
							"op":    map[string]any{"const": "bool"},
							"value": map[string]any{"type": "boolean"},
						},
						"additionalProperties": false,
					},
					map[string]any{
						"type":     "object",
						"required": []string{"id", "op", "args"},
						"properties": map[string]any{
							"id":   map[string]any{"$ref": "#/$defs/ssa_ref"},
							"op":   map[string]any{"type": "string", "enum": unaryOps},
							"args": map[string]any{"type": "array", "items": map[string]any{"$ref": "#/$defs/ssa_ref"}, "minItems": 1, "maxItems": 1},
						},
						"additionalProperties": false,
					},
					map[string]any{
						"type":     "object",
						"required": []string{"id", "op", "args"},
						"properties": map[string]any{
							"id":   map[string]any{"$ref": "#/$defs/ssa_ref"},
							"op":   map[string]any{"type": "string", "enum": binaryOps},
							"args": map[string]any{"type": "array", "items": map[string]any{"$ref": "#/$defs/ssa_ref"}, "minItems": 2, "maxItems": 2},
						},
						"additionalProperties": false,
					},
					map[string]any{
						"type":     "object",
						"required": []string{"id", "op", "args"},
						"properties": map[string]any{
							"id":   map[string]any{"$ref": "#/$defs/ssa_ref"},
							"op":   map[string]any{"type": "string", "enum": variadicOps},
							"args": map[string]any{"type": "array", "items": map[string]any{"$ref": "#/$defs/ssa_ref"}, "minItems": 2},
						},
						"additionalProperties": false,
					},
					map[string]any{
						"type":     "object",
						"required": []string{"id", "op", "args"},
						"properties": map[string]any{
							"id":   map[string]any{"$ref": "#/$defs/ssa_ref"},
							"op":   map[string]any{"const": "if"},
							"args": map[string]any{"type": "array", "items": map[string]any{"$ref": "#/$defs/ssa_ref"}, "minItems": 3, "maxItems": 3},
						},
						"additionalProperties": false,
					},
					map[string]any{
						"type":     "object",
						"required": []string{"id", "op", "target", "field"},
						"properties": map[string]any{
							"id":     map[string]any{"$ref": "#/$defs/ssa_ref"},
							"op":     map[string]any{"const": "get"},
							"target": map[string]any{"$ref": "#/$defs/ssa_ref"},
							"field":  map[string]any{"$ref": "#/$defs/field_name"},
						},
						"additionalProperties": false,
					},
					map[string]any{
						"type":     "object",
						"required": []string{"id", "op", "args", "round_mode"},
						"properties": map[string]any{
							"id":         map[string]any{"$ref": "#/$defs/ssa_ref"},
							"op":         map[string]any{"const": "scale_mul"},
							"args":       map[string]any{"type": "array", "items": map[string]any{"$ref": "#/$defs/ssa_ref"}, "minItems": 3, "maxItems": 3},
							"round_mode": map[string]any{"$ref": "#/$defs/round_mode"},
						},
						"additionalProperties": false,
					},
					map[string]any{
						"type":     "object",
						"required": []string{"id", "op", "type_name", "fields"},
						"properties": map[string]any{
							"id":        map[string]any{"$ref": "#/$defs/ssa_ref"},
							"op":        map[string]any{"const": "record_lit"},
							"type_name": map[string]any{"$ref": "#/$defs/type_name"},
							"fields": map[string]any{
								"type":                 "object",
								"additionalProperties": map[string]any{"$ref": "#/$defs/ssa_ref"},
							},
						},
						"additionalProperties": false,
					},
					map[string]any{
						"type":     "object",
						"required": []string{"id", "op", "args"},
						"properties": map[string]any{
							"id":   map[string]any{"$ref": "#/$defs/ssa_ref"},
							"op":   map[string]any{"type": "string", "enum": []string{"opinion", "promote_quorum"}},
							"args": map[string]any{"type": "array", "items": map[string]any{"$ref": "#/$defs/ssa_ref"}, "minItems": 4, "maxItems": 4},
						},
						"additionalProperties": false,
					},
					map[string]any{
						"type":     "object",
						"required": []string{"id", "op", "args"},
						"properties": map[string]any{
							"id":   map[string]any{"$ref": "#/$defs/ssa_ref"},
							"op":   map[string]any{"const": "promote_verified"},
							"args": map[string]any{"type": "array", "items": map[string]any{"$ref": "#/$defs/ssa_ref"}, "minItems": 2, "maxItems": 2},
						},
						"additionalProperties": false,
					},
					map[string]any{
						"type":     "object",
						"required": []string{"id", "op", "name", "args"},
						"properties": map[string]any{
							"id":   map[string]any{"$ref": "#/$defs/ssa_ref"},
							"op":   map[string]any{"const": "let"},
							"name": map[string]any{"type": "string", "pattern": `^[a-z][a-z0-9_]*$`},
							"args": map[string]any{"type": "array", "items": map[string]any{"$ref": "#/$defs/ssa_ref"}, "minItems": 2, "maxItems": 2},
						},
						"additionalProperties": false,
					},
				},
			},
			"clause": map[string]any{
				"type":     "object",
				"required": []string{"kind", "ref", "code"},
				"properties": map[string]any{
					"kind":   map[string]any{"type": "string", "enum": []string{"REQ", "INV", "ENS"}},
					"ref":    map[string]any{"$ref": "#/$defs/ssa_ref"},
					"code":   map[string]any{"type": "string"},
					"note":   map[string]any{"type": "string"},
					"author": map[string]any{"type": "string"},
				},
				"additionalProperties": false,
			},
			"emit": map[string]any{
				"type":     "object",
				"required": []string{"field", "ref"},
				"properties": map[string]any{
					"field": map[string]any{"$ref": "#/$defs/emit_field"},
					"ref":   map[string]any{"$ref": "#/$defs/ssa_ref"},
				},
				"additionalProperties": false,
			},
			"unit": map[string]any{
				"type":     "object",
				"required": []string{"kind", "name", "inputs", "instructions"},
				"properties": map[string]any{
					"kind":         map[string]any{"type": "string", "enum": []string{"rule", "transform", "memory"}},
					"name":         map[string]any{"type": "string", "pattern": `^[a-z][a-z0-9_]*$`},
					"epoch":        map[string]any{"type": "integer", "minimum": 0},
					"parent_hash":  map[string]any{"type": "string"},
					"evolution":    map[string]any{"type": "string", "enum": []string{"tighten", "relax", "invariant"}},
					"inputs":       map[string]any{"type": "array", "items": map[string]any{"$ref": "#/$defs/io_decl"}},
					"outputs":      map[string]any{"type": "array", "items": map[string]any{"$ref": "#/$defs/io_decl"}},
					"instructions": map[string]any{"type": "array", "items": map[string]any{"$ref": "#/$defs/instruction"}},
					"clauses":      map[string]any{"type": "array", "items": map[string]any{"$ref": "#/$defs/clause"}},
					"emits":        map[string]any{"type": "array", "items": map[string]any{"$ref": "#/$defs/emit"}},
				},
				"additionalProperties": false,
			},
		},
	}

	var buf bytes.Buffer
	enc := json.NewEncoder(&buf)
	enc.SetEscapeHTML(false)
	enc.SetIndent("", "  ")
	if err := enc.Encode(schema); err != nil {
		return "", err
	}
	return strings.TrimRight(buf.String(), "\n"), nil
}

// ---------- Type-Stack Prefix Automaton ----------

type alirAutomatonState struct {
	seenHeader     bool
	inUnit         bool
	unitKind       string
	unitName       string
	inFlow         bool
	inProto        bool
	typeDecls      map[string]TypeRef
	typeNames      []string
	typeNamesDirty bool
	varTypes       map[string]TypeKind
	varFullTypes   map[string]TypeRef
	varEpistemic   map[string]EpistemicLevel
	inNames        []string
	outTypes       map[string]TypeKind
	outFullTypes   map[string]TypeRef
	outNames       []string
	ssaTypes       map[int]TypeKind
	ssaFullTypes   map[int]TypeRef
	ssaEpistemic   map[int]EpistemicLevel
	ssaIDs         []int
	ssaDirty       bool
	nextID         int
}

func newALIRAutomatonState() *alirAutomatonState {
	return &alirAutomatonState{
		typeDecls:    map[string]TypeRef{},
		varTypes:     map[string]TypeKind{},
		varFullTypes: map[string]TypeRef{},
		varEpistemic: map[string]EpistemicLevel{},
		outTypes:     map[string]TypeKind{},
		outFullTypes: map[string]TypeRef{},
		ssaTypes:     map[int]TypeKind{},
		ssaFullTypes: map[int]TypeRef{},
		ssaEpistemic: map[int]EpistemicLevel{},
	}
}

func (st *alirAutomatonState) resetUnit(kind, name string) {
	st.inUnit = true
	st.unitKind = kind
	st.unitName = name
	st.varTypes = map[string]TypeKind{}
	st.varFullTypes = map[string]TypeRef{}
	st.varEpistemic = map[string]EpistemicLevel{}
	st.inNames = nil
	st.outTypes = map[string]TypeKind{}
	st.outFullTypes = map[string]TypeRef{}
	st.outNames = nil
	st.ssaTypes = map[int]TypeKind{}
	st.ssaFullTypes = map[int]TypeRef{}
	st.ssaEpistemic = map[int]EpistemicLevel{}
	st.ssaIDs = nil
	st.ssaDirty = false
	st.nextID = 0
}

func (st *alirAutomatonState) resolveTypeRef(ref TypeRef) TypeRef {
	visited := map[string]bool{}
	cur := ref
	ep := ref.Epistemic
	explicitEp := ref.ExplicitEpistemic
	for cur.IsNamed {
		if visited[cur.Name] {
			break
		}
		visited[cur.Name] = true
		decl, ok := st.typeDecls[cur.Name]
		if !ok {
			break
		}
		cur = decl
		if !explicitEp && decl.ExplicitEpistemic {
			ep = decl.Epistemic
			explicitEp = true
		}
	}
	cur.Epistemic = ep
	cur.ExplicitEpistemic = explicitEp
	return cur
}

func (st *alirAutomatonState) parseSSAID(tok string) (int, bool) {
	if !strings.HasPrefix(tok, "@") || len(tok) < 2 {
		return 0, false
	}
	v, err := strconv.Atoi(tok[1:])
	if err != nil || v < 0 {
		return 0, false
	}
	return v, true
}

func (st *alirAutomatonState) addSSANode(id int, tk TypeKind, full TypeRef, ep EpistemicLevel) {
	if _, exists := st.ssaTypes[id]; !exists {
		st.ssaIDs = append(st.ssaIDs, id)
		st.ssaDirty = true
	}
	st.ssaTypes[id] = tk
	st.ssaFullTypes[id] = full
	st.ssaEpistemic[id] = ep
	if id+1 > st.nextID {
		st.nextID = id + 1
	}
}

func (st *alirAutomatonState) ensureSortedSSA() {
	if st.ssaDirty {
		sort.Ints(st.ssaIDs)
		st.ssaDirty = false
	}
}

func (st *alirAutomatonState) ensureSortedTypes() {
	if st.typeNamesDirty {
		sort.Strings(st.typeNames)
		st.typeNamesDirty = false
	}
}

func (st *alirAutomatonState) recordFieldsOf(id int) map[string]TypeRef {
	full, ok := st.ssaFullTypes[id]
	if !ok {
		return nil
	}
	resolved := st.resolveTypeRef(full)
	if resolved.Spec.Kind != TyRecord {
		return nil
	}
	m := make(map[string]TypeRef, len(resolved.Spec.Fields))
	for _, f := range resolved.Spec.Fields {
		m[f.Name] = st.resolveTypeRef(f.Type)
	}
	return m
}

func (st *alirAutomatonState) consumeCompletedLine(rawLine string) {
	line := strings.TrimSpace(rawLine)
	if line == "" || strings.HasPrefix(line, "#") || strings.HasPrefix(line, ";") {
		return
	}
	f := splitALIRFields(line)
	if len(f) == 0 {
		return
	}
	kw := f[0]
	switch {
	case kw == "ALIR":
		st.seenHeader = true
	case kw == "TYPE" && len(f) >= 3:
		ref := parseTypeRefFlat(f[2], Span{})
		if _, exists := st.typeDecls[f[1]]; !exists {
			st.typeNames = append(st.typeNames, f[1])
			st.typeNamesDirty = true
		}
		st.typeDecls[f[1]] = ref
	case kw == "UNIT" && len(f) >= 3:
		st.resetUnit(f[1], f[2])
	case kw == "ENDUNIT":
		st.inUnit = false
	case kw == "FLOW" && len(f) >= 2:
		st.inFlow = true
	case kw == "ENDFLOW":
		st.inFlow = false
	case kw == "PROTO" && len(f) >= 2:
		st.inProto = true
	case kw == "ENDPROTO":
		st.inProto = false
	case st.inUnit && (kw == "IN" || kw == "OUT") && len(f) >= 3:
		ref := parseTypeRefFlat(f[2], Span{})
		if len(f) >= 5 && f[3] == "ep" {
			if ep, ok := ParseEpistemicLevel(f[4]); ok {
				ref.Epistemic = ep
				ref.ExplicitEpistemic = true
			}
		}
		resolved := st.resolveTypeRef(ref)
		tk := resolved.Spec.Kind
		if kw == "IN" {
			if _, exists := st.varTypes[f[1]]; !exists {
				st.inNames = append(st.inNames, f[1])
			}
			st.varTypes[f[1]] = tk
			st.varFullTypes[f[1]] = resolved
			st.varEpistemic[f[1]] = resolved.Epistemic
		} else {
			if _, exists := st.outTypes[f[1]]; !exists {
				st.outNames = append(st.outNames, f[1])
			}
			st.outTypes[f[1]] = tk
			st.outFullTypes[f[1]] = resolved
		}
	case st.inUnit && strings.HasPrefix(kw, "@") && len(f) >= 3:
		id, okID := st.parseSSAID(kw)
		if !okID {
			return
		}
		opName := f[1]
		joinedEp := EpAxiom
		argIDs := make([]int, 0, len(f)-2)
		for _, tok := range f[2:] {
			if aid, ok := st.parseSSAID(tok); ok {
				argIDs = append(argIDs, aid)
				if ep, has := st.ssaEpistemic[aid]; has {
					joinedEp = EpistemicJoin(joinedEp, ep)
				}
			}
		}
		switch opName {
		case "int":
			st.addSSANode(id, TyInt, TypeRef{Spec: TypeSpec{Kind: TyInt}, Epistemic: EpAxiom}, EpAxiom)
		case "dec":
			// Decimal literals can align to higher-scale decimal variables, so keep Scale 0 to allow valid same-type pairing.
			st.addSSANode(id, TyDecimal, TypeRef{Spec: TypeSpec{Kind: TyDecimal, Scale: 0}, Epistemic: EpAxiom}, EpAxiom)
		case "str":
			st.addSSANode(id, TyStr, TypeRef{Spec: TypeSpec{Kind: TyStr}, Epistemic: EpAxiom}, EpAxiom)
		case "bool":
			st.addSSANode(id, TyBool, TypeRef{Spec: TypeSpec{Kind: TyBool}, Epistemic: EpAxiom}, EpAxiom)
		case "var":
			vn := strings.TrimPrefix(f[2], "%")
			tk := st.varTypes[vn]
			full := st.varFullTypes[vn]
			ep := st.varEpistemic[vn]
			st.addSSANode(id, tk, full, ep)
		case "eq", "ne", "lt", "le", "gt", "ge", "and", "or", "not", "imp", "in":
			st.addSSANode(id, TyBool, TypeRef{Spec: TypeSpec{Kind: TyBool}, Epistemic: joinedEp}, joinedEp)
		case "add", "sub", "min", "max", "abs", "scale_mul":
			tk := TyInt
			var full TypeRef
			if len(argIDs) > 0 {
				if t, ok := st.ssaTypes[argIDs[0]]; ok && t != "" {
					tk = t
				}
				full = st.ssaFullTypes[argIDs[0]]
			}
			full.Epistemic = joinedEp
			st.addSSANode(id, tk, full, joinedEp)
		case "mul_bounded":
			tk := TyInt
			var full TypeRef
			for _, aid := range argIDs {
				if t, ok := st.ssaTypes[aid]; ok && t == TyDecimal {
					tk = t
					full = st.ssaFullTypes[aid]
					break
				}
			}
			if full.Spec.Kind == "" && len(argIDs) > 0 {
				if t, ok := st.ssaTypes[argIDs[0]]; ok && t != "" {
					tk = t
				}
				full = st.ssaFullTypes[argIDs[0]]
			}
			full.Epistemic = joinedEp
			st.addSSANode(id, tk, full, joinedEp)
		case "let":
			tk := TyInt
			var full TypeRef
			if len(argIDs) >= 2 {
				if t, ok := st.ssaTypes[argIDs[1]]; ok && t != "" {
					tk = t
				}
				full = st.ssaFullTypes[argIDs[1]]
			}
			full.Epistemic = joinedEp
			st.addSSANode(id, tk, full, joinedEp)
		case "len", "date_diff", "belief", "disbelief", "uncertainty", "expected_prob":
			st.addSSANode(id, TyInt, TypeRef{Spec: TypeSpec{Kind: TyInt}, Epistemic: joinedEp}, joinedEp)
		case "date":
			st.addSSANode(id, TyDate, TypeRef{Spec: TypeSpec{Kind: TyDate}, Epistemic: EpAxiom}, EpAxiom)
		case "trim", "upper", "lower":
			st.addSSANode(id, TyStr, TypeRef{Spec: TypeSpec{Kind: TyStr}, Epistemic: joinedEp}, joinedEp)
		case "if":
			tk := TyBool
			var full TypeRef
			if len(argIDs) >= 2 {
				if t, ok := st.ssaTypes[argIDs[1]]; ok && t != "" {
					tk = t
				}
				full = st.ssaFullTypes[argIDs[1]]
			}
			full.Epistemic = joinedEp
			st.addSSANode(id, tk, full, joinedEp)
		case "get":
			tk := TyInt
			var full TypeRef
			ep := joinedEp
			if len(argIDs) >= 1 && len(f) >= 4 {
				fields := st.recordFieldsOf(argIDs[0])
				if fref, ok := fields[f[3]]; ok {
					tk = fref.Spec.Kind
					full = fref
					ep = EpistemicJoin(ep, fref.Epistemic)
				}
			}
			full.Epistemic = ep
			st.addSSANode(id, tk, full, ep)
		case "record_lit":
			full := TypeRef{Spec: TypeSpec{Kind: TyRecord}, Epistemic: joinedEp}
			if decl, ok := st.typeDecls[f[2]]; ok {
				full = st.resolveTypeRef(decl)
				full.Epistemic = joinedEp
			}
			st.addSSANode(id, TyRecord, full, joinedEp)
		case "opinion", "consensus", "decay":
			st.addSSANode(id, TyOpinion, TypeRef{Spec: TypeSpec{Kind: TyOpinion}, Epistemic: joinedEp}, joinedEp)
		case "promote_quorum":
			tk := TyInt
			var full TypeRef
			if len(argIDs) > 0 {
				if t, ok := st.ssaTypes[argIDs[0]]; ok && t != "" {
					tk = t
				}
				full = st.ssaFullTypes[argIDs[0]]
			}
			full.Epistemic = EpGrounded
			st.addSSANode(id, tk, full, EpGrounded)
		case "promote_verified":
			tk := TyInt
			var full TypeRef
			if len(argIDs) > 0 {
				if t, ok := st.ssaTypes[argIDs[0]]; ok && t != "" {
					tk = t
				}
				full = st.ssaFullTypes[argIDs[0]]
			}
			full.Epistemic = EpVerified
			st.addSSANode(id, tk, full, EpVerified)
		}
	}
}

func analyzeALIRPrefixState(alirPrefix string) (*alirAutomatonState, string) {
	clean := strings.ReplaceAll(strings.TrimPrefix(alirPrefix, "\uFEFF"), "\r\n", "\n")
	lines := strings.Split(clean, "\n")
	st := newALIRAutomatonState()
	for i := 0; i < len(lines)-1; i++ {
		st.consumeCompletedLine(lines[i])
	}
	st.ensureSortedSSA()
	st.ensureSortedTypes()
	return st, lines[len(lines)-1]
}

func (st *alirAutomatonState) filterSSAByPredicate(pred func(id int, tk TypeKind) bool) []string {
	st.ensureSortedSSA()
	out := make([]string, 0, len(st.ssaIDs))
	for _, id := range st.ssaIDs {
		if pred(id, st.ssaTypes[id]) {
			out = append(out, fmt.Sprintf("@%d", id))
		}
	}
	return out
}

func (st *alirAutomatonState) allSSATokens() []string {
	return st.filterSSAByPredicate(func(_ int, _ TypeKind) bool { return true })
}

func (st *alirAutomatonState) boolSSATokens() []string {
	return st.filterSSAByPredicate(func(_ int, tk TypeKind) bool { return tk == TyBool })
}

func (st *alirAutomatonState) intSSATokens() []string {
	return st.filterSSAByPredicate(func(_ int, tk TypeKind) bool { return tk == TyInt })
}

func (st *alirAutomatonState) opinionSSATokens() []string {
	return st.filterSSAByPredicate(func(_ int, tk TypeKind) bool { return tk == TyOpinion })
}

func (st *alirAutomatonState) dateSSATokens() []string {
	return st.filterSSAByPredicate(func(_ int, tk TypeKind) bool { return tk == TyDate })
}

func (st *alirAutomatonState) strSSATokens() []string {
	return st.filterSSAByPredicate(func(_ int, tk TypeKind) bool { return tk == TyStr })
}

func (st *alirAutomatonState) strOrVecSSATokens() []string {
	return st.filterSSAByPredicate(func(_ int, tk TypeKind) bool { return tk == TyStr || tk == TyVec })
}

func (st *alirAutomatonState) recordSSATokens() []string {
	return st.filterSSAByPredicate(func(_ int, tk TypeKind) bool { return tk == TyRecord })
}

func (st *alirAutomatonState) numericSSATokens(allowDate bool) []string {
	return st.filterSSAByPredicate(func(_ int, tk TypeKind) bool {
		if tk == TyInt || tk == TyDecimal {
			return true
		}
		return allowDate && tk == TyDate
	})
}

func (st *alirAutomatonState) matchingTypeSSATokens(refID int, allowStrEnum bool) []string {
	targetKind := st.ssaTypes[refID]
	targetFull := st.ssaFullTypes[refID]
	return st.filterSSAByPredicate(func(id int, tk TypeKind) bool {
		if tk == targetKind {
			if targetKind == TyDecimal && targetFull.Spec.Scale > 0 {
				candFull := st.ssaFullTypes[id]
				if candFull.Spec.Scale > 0 && candFull.Spec.Scale != targetFull.Spec.Scale {
					return false
				}
			}
			return true
		}
		if allowStrEnum && ((targetKind == TyEnum && tk == TyStr) || (targetKind == TyStr && tk == TyEnum)) {
			return true
		}
		return false
	})
}

func (st *alirAutomatonState) declaredVarTokens() []string {
	out := make([]string, len(st.inNames))
	for i, n := range st.inNames {
		out[i] = "%" + n
	}
	return out
}

func (st *alirAutomatonState) flatTypeHints() []string {
	st.ensureSortedTypes()
	hints := []string{"bool", "date", "opinion", "int:", "dec:", "str:", "enum:", "vec:", "rec:"}
	for _, tn := range st.typeNames {
		hints = append(hints, "ref:"+tn)
	}
	return hints
}

func filterByPrefix(candidates []string, prefix string) []string {
	if prefix == "" {
		cp := make([]string, len(candidates))
		copy(cp, candidates)
		return cp
	}
	var out []string
	for _, c := range candidates {
		if strings.HasPrefix(c, prefix) {
			out = append(out, c)
		}
	}
	return out
}

func containsStr(slice []string, target string) bool {
	for _, s := range slice {
		if s == target {
			return true
		}
	}
	return false
}

// validateSSASlot checks the slotIdx-th SSA operand token, returning a clear error and valid candidate mask on type mismatch.
func (st *alirAutomatonState) validateSSASlot(
	tok string,
	trailingSpace bool,
	isLastToken bool,
	allowed []string,
	expectedDesc string,
	category string,
) (ok bool, partialResult *PrefixValidation) {
	if containsStr(allowed, tok) {
		return true, nil
	}
	// If this is an incomplete trailing token with no trailing space, check whether it is a prefix of any valid candidate
	if isLastToken && !trailingSpace {
		// If tok is already a complete @id in the symbol table with the wrong type (e.g. @0 is int when bool is expected),
		// allow it only if it is also a prefix of another longer valid @id and not yet terminated; otherwise reject immediately.
		if id, isID := st.parseSSAID(tok); isID {
			if actualKind, exists := st.ssaTypes[id]; exists {
				longerMatches := filterByPrefix(allowed, tok)
				if len(longerMatches) == 0 {
					return false, &PrefixValidation{
						ValidPrefix:      false,
						CompleteLine:     false,
						ExpectedCategory: category,
						AllowedTokens:    allowed,
						Reason:           fmt.Sprintf("operand %s has type %s, expected %s", tok, actualKind, expectedDesc),
					}
				}
				return false, &PrefixValidation{
					ValidPrefix:      true,
					CompleteLine:     false,
					ExpectedCategory: category,
					AllowedTokens:    longerMatches,
				}
			}
		}
		if matches := filterByPrefix(allowed, tok); len(matches) > 0 {
			return false, &PrefixValidation{
				ValidPrefix:      true,
				CompleteLine:     false,
				ExpectedCategory: category,
				AllowedTokens:    matches,
			}
		}
	}

	reason := fmt.Sprintf("invalid operand %q, expected %s", tok, expectedDesc)
	if id, isID := st.parseSSAID(tok); isID {
		if actualKind, exists := st.ssaTypes[id]; exists {
			reason = fmt.Sprintf("operand %s has type %s, expected %s", tok, actualKind, expectedDesc)
		} else {
			reason = fmt.Sprintf("undefined SSA reference %s, expected %s", tok, expectedDesc)
		}
	}
	return false, &PrefixValidation{
		ValidPrefix:      false,
		CompleteLine:     false,
		ExpectedCategory: category,
		AllowedTokens:    allowed,
		Reason:           reason,
	}
}

func isQuotedLiteralComplete(s string) bool {
	if len(s) < 2 || s[0] != '"' || s[len(s)-1] != '"' {
		return false
	}
	escaped := false
	for i := 1; i < len(s)-1; i++ {
		if escaped {
			escaped = false
			continue
		}
		if s[i] == '\\' {
			escaped = true
		} else if s[i] == '"' {
			return false
		}
	}
	return !escaped
}

// ValidateAndCompleteALIRPrefix implements a stateful .alir Type-Stack Prefix Automaton.
// It scans all completed lines to build a live symbol table (varTypes, ssaTypes, ssaEpistemic, nextID),
// then parses the last active line token by token and returns validity plus strictly type-filtered AllowedTokens.
func ValidateAndCompleteALIRPrefix(alirPrefix string) PrefixValidation {
	st, activeLine := analyzeALIRPrefixState(alirPrefix)
	trailingSpace := len(activeLine) > 0 && (activeLine[len(activeLine)-1] == ' ' || activeLine[len(activeLine)-1] == '\t')
	trimmed := strings.TrimSpace(activeLine)

	// Case 1: active line is blank or whitespace-only
	if trimmed == "" {
		if st.inUnit {
			return PrefixValidation{
				ValidPrefix:      true,
				CompleteLine:     false,
				ExpectedCategory: "unit_statement",
				AllowedTokens:    []string{fmt.Sprintf("@%d", st.nextID), "IN", "OUT", "REQ", "INV", "EMIT", "ENS", "ENDUNIT"},
			}
		}
		if st.inFlow {
			return PrefixValidation{
				ValidPrefix:      true,
				CompleteLine:     false,
				ExpectedCategory: "flow_statement",
				AllowedTokens:    []string{"STATES", "START", "ENDS", "EFFECTS", "GATES", "BUDGET", "REQ_GATE", "REQ_RULE", "EDGE", "ENDFLOW"},
			}
		}
		if st.inProto {
			return PrefixValidation{
				ValidPrefix:      true,
				CompleteLine:     false,
				ExpectedCategory: "proto_statement",
				AllowedTokens:    []string{"ROLES", "BUDGET", "DEADLINE", "STEP", "CHOICE", "BRANCH", "ENDBRANCH", "ENDCHOICE", "LOOP", "ENDPROTO"},
			}
		}
		if !st.seenHeader {
			return PrefixValidation{
				ValidPrefix:      true,
				CompleteLine:     false,
				ExpectedCategory: "header",
				AllowedTokens:    []string{"ALIR 1.0"},
			}
		}
		return PrefixValidation{
			ValidPrefix:      true,
			CompleteLine:     false,
			ExpectedCategory: "top_level",
			AllowedTokens:    []string{"MODULE", "SKILL", "TYPE", "UNIT", "FLOW", "PROTO"},
		}
	}

	// Comment lines are always valid
	if strings.HasPrefix(trimmed, "#") || strings.HasPrefix(trimmed, ";") {
		return PrefixValidation{
			ValidPrefix:      true,
			CompleteLine:     true,
			ExpectedCategory: "comment",
			AllowedTokens:    []string{},
		}
	}

	toks := splitALIRFields(trimmed)
	if len(toks) == 0 {
		return PrefixValidation{ValidPrefix: true, ExpectedCategory: "top_level", AllowedTokens: []string{}}
	}

	// Case 2: token-by-token validation of statements inside UNIT
	if st.inUnit {
		return st.validateUnitActiveLine(toks, trailingSpace)
	}

	// Case 3: statements inside FLOW
	if st.inFlow {
		flowKws := []string{"STATES", "START", "ENDS", "EFFECTS", "GATES", "BUDGET", "REQ_GATE", "REQ_RULE", "EDGE", "ENDFLOW"}
		if len(toks) == 1 {
			if toks[0] == "ENDFLOW" {
				return PrefixValidation{ValidPrefix: true, CompleteLine: true, ExpectedCategory: "eol", AllowedTokens: []string{}}
			}
			if containsStr(flowKws, toks[0]) {
				return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "flow_operand", AllowedTokens: []string{}}
			}
			if !trailingSpace {
				if m := filterByPrefix(flowKws, toks[0]); len(m) > 0 {
					return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "flow_statement", AllowedTokens: m}
				}
			}
			return PrefixValidation{ValidPrefix: false, ExpectedCategory: "flow_statement", AllowedTokens: flowKws, Reason: fmt.Sprintf("unknown FLOW keyword %q", toks[0])}
		}
		if !containsStr(flowKws, toks[0]) {
			return PrefixValidation{ValidPrefix: false, ExpectedCategory: "flow_statement", AllowedTokens: flowKws, Reason: fmt.Sprintf("unknown FLOW keyword %q", toks[0])}
		}
		return PrefixValidation{ValidPrefix: true, CompleteLine: true, ExpectedCategory: "flow_operand", AllowedTokens: []string{}}
	}

	// Case 4: statements inside PROTO
	if st.inProto {
		protoKws := []string{"ROLES", "BUDGET", "DEADLINE", "STEP", "CHOICE", "BRANCH", "ENDBRANCH", "ENDCHOICE", "LOOP", "ENDPROTO"}
		if len(toks) == 1 {
			if toks[0] == "ENDPROTO" || toks[0] == "ENDBRANCH" || toks[0] == "ENDCHOICE" {
				return PrefixValidation{ValidPrefix: true, CompleteLine: true, ExpectedCategory: "eol", AllowedTokens: []string{}}
			}
			if containsStr(protoKws, toks[0]) {
				return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "proto_operand", AllowedTokens: []string{}}
			}
			if !trailingSpace {
				if m := filterByPrefix(protoKws, toks[0]); len(m) > 0 {
					return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "proto_statement", AllowedTokens: m}
				}
			}
			return PrefixValidation{ValidPrefix: false, ExpectedCategory: "proto_statement", AllowedTokens: protoKws, Reason: fmt.Sprintf("unknown PROTO keyword %q", toks[0])}
		}
		if !containsStr(protoKws, toks[0]) {
			return PrefixValidation{ValidPrefix: false, ExpectedCategory: "proto_statement", AllowedTokens: protoKws, Reason: fmt.Sprintf("unknown PROTO keyword %q", toks[0])}
		}
		return PrefixValidation{ValidPrefix: true, CompleteLine: true, ExpectedCategory: "proto_operand", AllowedTokens: []string{}}
	}

	// Case 5: top-level statements
	return st.validateTopLevelActiveLine(toks, trailingSpace)
}

func (st *alirAutomatonState) validateTopLevelActiveLine(toks []string, trailingSpace bool) PrefixValidation {
	topKws := []string{"ALIR", "MODULE", "SKILL", "TYPE", "UNIT", "FLOW", "PROTO"}
	kw := toks[0]
	if len(toks) == 1 {
		switch kw {
		case "ALIR":
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "alir_version", AllowedTokens: []string{"1.0"}}
		case "UNIT":
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "unit_kind", AllowedTokens: []string{"rule", "transform", "memory"}}
		case "MODULE", "SKILL":
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "string_literal", AllowedTokens: []string{}}
		case "TYPE", "FLOW", "PROTO":
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "identifier", AllowedTokens: []string{}}
		}
		if !trailingSpace {
			if m := filterByPrefix(topKws, kw); len(m) > 0 {
				return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "top_level", AllowedTokens: m}
			}
		}
		return PrefixValidation{
			ValidPrefix:      false,
			CompleteLine:     false,
			ExpectedCategory: "top_level",
			AllowedTokens:    topKws,
			Reason:           fmt.Sprintf("unknown top-level keyword %q", kw),
		}
	}

	switch kw {
	case "ALIR":
		if toks[1] == "1.0" {
			return PrefixValidation{ValidPrefix: true, CompleteLine: true, ExpectedCategory: "eol", AllowedTokens: []string{}}
		}
		if !trailingSpace && strings.HasPrefix("1.0", toks[1]) {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "alir_version", AllowedTokens: []string{"1.0"}}
		}
		return PrefixValidation{ValidPrefix: false, ExpectedCategory: "alir_version", AllowedTokens: []string{"1.0"}, Reason: fmt.Sprintf("unsupported ALIR version %q", toks[1])}
	case "UNIT":
		kinds := []string{"rule", "transform", "memory"}
		if len(toks) == 2 {
			if containsStr(kinds, toks[1]) {
				return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "identifier", AllowedTokens: []string{}}
			}
			if !trailingSpace {
				if m := filterByPrefix(kinds, toks[1]); len(m) > 0 {
					return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "unit_kind", AllowedTokens: m}
				}
			}
			return PrefixValidation{ValidPrefix: false, ExpectedCategory: "unit_kind", AllowedTokens: kinds, Reason: fmt.Sprintf("invalid UNIT kind %q", toks[1])}
		}
		if !containsStr(kinds, toks[1]) {
			return PrefixValidation{ValidPrefix: false, ExpectedCategory: "unit_kind", AllowedTokens: kinds, Reason: fmt.Sprintf("invalid UNIT kind %q", toks[1])}
		}
		if toks[1] == "memory" && len(toks) == 3 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: true, ExpectedCategory: "memory_meta", AllowedTokens: []string{"epoch", "parent", "evo"}}
		}
		return PrefixValidation{ValidPrefix: true, CompleteLine: true, ExpectedCategory: "eol", AllowedTokens: []string{}}
	case "TYPE":
		if len(toks) == 2 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "flat_type", AllowedTokens: st.flatTypeHints()}
		}
		return PrefixValidation{ValidPrefix: true, CompleteLine: true, ExpectedCategory: "eol", AllowedTokens: []string{}}
	case "MODULE", "FLOW", "PROTO":
		return PrefixValidation{ValidPrefix: true, CompleteLine: true, ExpectedCategory: "eol", AllowedTokens: []string{}}
	case "SKILL":
		if len(toks) == 2 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "string_literal", AllowedTokens: []string{}}
		}
		return PrefixValidation{ValidPrefix: true, CompleteLine: true, ExpectedCategory: "eol", AllowedTokens: []string{}}
	default:
		return PrefixValidation{ValidPrefix: false, ExpectedCategory: "top_level", AllowedTokens: topKws, Reason: fmt.Sprintf("unknown top-level keyword %q", kw)}
	}
}

func (st *alirAutomatonState) validateUnitActiveLine(toks []string, trailingSpace bool) PrefixValidation {
	expectedSSA := fmt.Sprintf("@%d", st.nextID)
	unitStmts := []string{expectedSSA, "IN", "OUT", "REQ", "INV", "EMIT", "ENS", "ENDUNIT"}
	kw := toks[0]

	// When only the first token is present
	if len(toks) == 1 {
		if kw == expectedSSA {
			opcodes := make([]string, len(allALIRValidOpcodes))
			copy(opcodes, allALIRValidOpcodes)
			return PrefixValidation{
				ValidPrefix:      true,
				CompleteLine:     false,
				ExpectedCategory: "opcode",
				AllowedTokens:    opcodes,
			}
		}
		if strings.HasPrefix(kw, "@") {
			if !trailingSpace && strings.HasPrefix(expectedSSA, kw) {
				return PrefixValidation{
					ValidPrefix:      true,
					CompleteLine:     false,
					ExpectedCategory: "ssa_target",
					AllowedTokens:    []string{expectedSSA},
				}
			}
			return PrefixValidation{
				ValidPrefix:      false,
				CompleteLine:     false,
				ExpectedCategory: "ssa_target",
				AllowedTokens:    []string{expectedSSA},
				Reason:           fmt.Sprintf("SSA definitions must be sequential: expected %s, got %s", expectedSSA, kw),
			}
		}
		switch kw {
		case "ENDUNIT":
			return PrefixValidation{ValidPrefix: true, CompleteLine: true, ExpectedCategory: "eol", AllowedTokens: []string{}}
		case "IN", "OUT":
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "identifier", AllowedTokens: []string{}}
		case "REQ", "INV", "ENS":
			return PrefixValidation{
				ValidPrefix:      true,
				CompleteLine:     false,
				ExpectedCategory: "bool_ssa_ref",
				AllowedTokens:    st.boolSSATokens(),
			}
		case "EMIT":
			outs := make([]string, len(st.outNames))
			copy(outs, st.outNames)
			return PrefixValidation{
				ValidPrefix:      true,
				CompleteLine:     false,
				ExpectedCategory: "output_field",
				AllowedTokens:    outs,
			}
		}
		if !trailingSpace {
			if m := filterByPrefix(unitStmts, kw); len(m) > 0 {
				return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "unit_statement", AllowedTokens: m}
			}
		}
		return PrefixValidation{
			ValidPrefix:      false,
			CompleteLine:     false,
			ExpectedCategory: "unit_statement",
			AllowedTokens:    unitStmts,
			Reason:           fmt.Sprintf("unknown UNIT statement %q", kw),
		}
	}

	// Multiple tokens: dispatch by statement category
	switch {
	case kw == expectedSSA:
		return st.validateSSAInstruction(toks, trailingSpace)
	case strings.HasPrefix(kw, "@"):
		return PrefixValidation{
			ValidPrefix:      false,
			CompleteLine:     false,
			ExpectedCategory: "ssa_target",
			AllowedTokens:    []string{expectedSSA},
			Reason:           fmt.Sprintf("SSA definitions must be sequential: expected %s, got %s", expectedSSA, kw),
		}
	case kw == "IN" || kw == "OUT":
		return st.validateIODecl(toks, trailingSpace)
	case kw == "REQ" || kw == "INV" || kw == "ENS":
		return st.validateClauseLine(toks, trailingSpace)
	case kw == "EMIT":
		return st.validateEmitLine(toks, trailingSpace)
	case kw == "ENDUNIT":
		return PrefixValidation{ValidPrefix: false, ExpectedCategory: "eol", AllowedTokens: []string{}, Reason: "ENDUNIT takes no arguments"}
	default:
		return PrefixValidation{
			ValidPrefix:      false,
			CompleteLine:     false,
			ExpectedCategory: "unit_statement",
			AllowedTokens:    unitStmts,
			Reason:           fmt.Sprintf("unknown UNIT statement %q", kw),
		}
	}
}

func (st *alirAutomatonState) validateIODecl(toks []string, trailingSpace bool) PrefixValidation {
	if len(toks) == 2 {
		return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "flat_type", AllowedTokens: st.flatTypeHints()}
	}
	if len(toks) == 3 {
		return PrefixValidation{ValidPrefix: true, CompleteLine: true, ExpectedCategory: "epistemic_opt", AllowedTokens: []string{"ep"}}
	}
	if len(toks) == 4 {
		if toks[3] == "ep" {
			eps := make([]string, len(alirEpistemicLevels))
			copy(eps, alirEpistemicLevels)
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "epistemic_level", AllowedTokens: eps}
		}
		if !trailingSpace && strings.HasPrefix("ep", toks[3]) {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "epistemic_opt", AllowedTokens: []string{"ep"}}
		}
		return PrefixValidation{ValidPrefix: false, ExpectedCategory: "epistemic_opt", AllowedTokens: []string{"ep"}, Reason: fmt.Sprintf("expected optional \"ep\", got %q", toks[3])}
	}
	if len(toks) == 5 && toks[3] == "ep" {
		if containsStr(alirEpistemicLevels, toks[4]) {
			return PrefixValidation{ValidPrefix: true, CompleteLine: true, ExpectedCategory: "eol", AllowedTokens: []string{}}
		}
		if !trailingSpace {
			if m := filterByPrefix(alirEpistemicLevels, toks[4]); len(m) > 0 {
				return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "epistemic_level", AllowedTokens: m}
			}
		}
		eps := make([]string, len(alirEpistemicLevels))
		copy(eps, alirEpistemicLevels)
		return PrefixValidation{ValidPrefix: false, ExpectedCategory: "epistemic_level", AllowedTokens: eps, Reason: fmt.Sprintf("invalid epistemic level %q", toks[4])}
	}
	return PrefixValidation{ValidPrefix: false, ExpectedCategory: "eol", AllowedTokens: []string{}, Reason: "too many tokens in IN/OUT declaration"}
}

func (st *alirAutomatonState) validateClauseLine(toks []string, trailingSpace bool) PrefixValidation {
	kw := toks[0]
	boolAllowed := st.boolSSATokens()
	ok, partial := st.validateSSASlot(toks[1], trailingSpace, len(toks) == 2, boolAllowed, fmt.Sprintf("bool SSA ref for %s", kw), "bool_ssa_ref")
	if !ok {
		return *partial
	}
	if len(toks) == 2 {
		return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "string_literal", AllowedTokens: []string{}}
	}
	// toks[2] is the error code string literal
	if len(toks) == 3 {
		if isQuotedLiteralComplete(toks[2]) {
			if kw == "ENS" {
				return PrefixValidation{ValidPrefix: true, CompleteLine: true, ExpectedCategory: "eol", AllowedTokens: []string{}}
			}
			return PrefixValidation{ValidPrefix: true, CompleteLine: true, ExpectedCategory: "clause_meta", AllowedTokens: []string{"NOTE", "AUTHOR"}}
		}
		if !trailingSpace && strings.HasPrefix(toks[2], "\"") {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "string_literal", AllowedTokens: []string{}}
		}
		return PrefixValidation{ValidPrefix: false, ExpectedCategory: "string_literal", AllowedTokens: []string{}, Reason: fmt.Sprintf("%s code must be a quoted string literal, got %q", kw, toks[2])}
	}
	if kw == "ENS" {
		return PrefixValidation{ValidPrefix: false, ExpectedCategory: "eol", AllowedTokens: []string{}, Reason: "ENS takes only <@bool> \"<code_str>\""}
	}
	// Validate optional paired NOTE / AUTHOR arguments
	metaKws := []string{"NOTE", "AUTHOR"}
	for i := 3; i < len(toks); i++ {
		if (i-3)%2 == 0 {
			if containsStr(metaKws, toks[i]) {
				if i == len(toks)-1 {
					return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "string_literal", AllowedTokens: []string{}}
				}
				continue
			}
			if i == len(toks)-1 && !trailingSpace {
				if m := filterByPrefix(metaKws, toks[i]); len(m) > 0 {
					return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "clause_meta", AllowedTokens: m}
				}
			}
			return PrefixValidation{ValidPrefix: false, ExpectedCategory: "clause_meta", AllowedTokens: metaKws, Reason: fmt.Sprintf("expected NOTE or AUTHOR, got %q", toks[i])}
		}
		if i == len(toks)-1 {
			if isQuotedLiteralComplete(toks[i]) {
				return PrefixValidation{ValidPrefix: true, CompleteLine: true, ExpectedCategory: "clause_meta", AllowedTokens: metaKws}
			}
			if !trailingSpace && strings.HasPrefix(toks[i], "\"") {
				return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "string_literal", AllowedTokens: []string{}}
			}
			return PrefixValidation{ValidPrefix: false, ExpectedCategory: "string_literal", AllowedTokens: []string{}, Reason: fmt.Sprintf("expected quoted string after %s, got %q", toks[i-1], toks[i])}
		}
	}
	return PrefixValidation{ValidPrefix: true, CompleteLine: true, ExpectedCategory: "eol", AllowedTokens: []string{}}
}

func (st *alirAutomatonState) validateEmitLine(toks []string, trailingSpace bool) PrefixValidation {
	field := toks[1]
	if len(st.outNames) > 0 && !containsStr(st.outNames, field) {
		if len(toks) == 2 && !trailingSpace {
			if m := filterByPrefix(st.outNames, field); len(m) > 0 {
				return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "output_field", AllowedTokens: m}
			}
		}
		outs := make([]string, len(st.outNames))
		copy(outs, st.outNames)
		return PrefixValidation{
			ValidPrefix:      false,
			CompleteLine:     false,
			ExpectedCategory: "output_field",
			AllowedTokens:    outs,
			Reason:           fmt.Sprintf("undeclared output field %q in EMIT", field),
		}
	}

	var allowed []string
	expectedDesc := "any SSA ref"
	if targetKind, has := st.outTypes[field]; has && targetKind != "" {
		targetFull := st.outFullTypes[field]
		allowed = st.filterSSAByPredicate(func(id int, tk TypeKind) bool {
			if tk == targetKind {
				if targetKind == TyDecimal && targetFull.Spec.Scale > 0 {
					candFull := st.ssaFullTypes[id]
					if candFull.Spec.Scale > 0 && candFull.Spec.Scale != targetFull.Spec.Scale {
						return false
					}
				}
				return true
			}
			return targetKind == TyEnum && tk == TyStr
		})
		expectedDesc = fmt.Sprintf("%s SSA ref matching OUT %s", targetKind, field)
	} else {
		allowed = st.allSSATokens()
	}

	if len(toks) == 2 {
		return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "ssa_ref", AllowedTokens: allowed}
	}
	ok, partial := st.validateSSASlot(toks[2], trailingSpace, len(toks) == 3, allowed, expectedDesc, "ssa_ref")
	if !ok {
		return *partial
	}
	if len(toks) == 3 {
		return PrefixValidation{ValidPrefix: true, CompleteLine: true, ExpectedCategory: "eol", AllowedTokens: []string{}}
	}
	return PrefixValidation{ValidPrefix: false, ExpectedCategory: "eol", AllowedTokens: []string{}, Reason: "too many arguments for EMIT"}
}

func (st *alirAutomatonState) validateSSAInstruction(toks []string, trailingSpace bool) PrefixValidation {
	op := toks[1]
	_, validOp := nameToOp[op]
	if !validOp {
		if len(toks) == 2 && !trailingSpace {
			if m := filterByPrefix(allALIRValidOpcodes, op); len(m) > 0 {
				return PrefixValidation{
					ValidPrefix:      true,
					CompleteLine:     false,
					ExpectedCategory: "opcode",
					AllowedTokens:    m,
				}
			}
		}
		opcodes := make([]string, len(allALIRValidOpcodes))
		copy(opcodes, allALIRValidOpcodes)
		return PrefixValidation{
			ValidPrefix:      false,
			CompleteLine:     false,
			ExpectedCategory: "opcode",
			AllowedTokens:    opcodes,
			Reason:           fmt.Sprintf("unknown ALIR opcode %q", op),
		}
	}

	args := toks[2:]
	switch op {
	case "var":
		vars := st.declaredVarTokens()
		if len(args) == 0 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "var_ref", AllowedTokens: vars}
		}
		if len(args) > 1 {
			return PrefixValidation{ValidPrefix: false, ExpectedCategory: "eol", AllowedTokens: []string{}, Reason: "var takes exactly 1 argument"}
		}
		if containsStr(vars, args[0]) {
			return PrefixValidation{ValidPrefix: true, CompleteLine: true, ExpectedCategory: "eol", AllowedTokens: []string{}}
		}
		if !trailingSpace {
			if m := filterByPrefix(vars, args[0]); len(m) > 0 {
				return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "var_ref", AllowedTokens: m}
			}
		}
		return PrefixValidation{
			ValidPrefix:      false,
			CompleteLine:     false,
			ExpectedCategory: "var_ref",
			AllowedTokens:    vars,
			Reason:           fmt.Sprintf("undeclared variable %q (not in unit IN declarations)", args[0]),
		}

	case "int":
		if len(args) == 0 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "int_literal", AllowedTokens: []string{}}
		}
		if len(args) > 1 {
			return PrefixValidation{ValidPrefix: false, ExpectedCategory: "eol", AllowedTokens: []string{}, Reason: "int takes exactly 1 integer literal"}
		}
		if _, err := strconv.ParseInt(args[0], 10, 64); err == nil {
			return PrefixValidation{ValidPrefix: true, CompleteLine: true, ExpectedCategory: "eol", AllowedTokens: []string{}}
		}
		if !trailingSpace && args[0] == "-" {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "int_literal", AllowedTokens: []string{}}
		}
		return PrefixValidation{ValidPrefix: false, ExpectedCategory: "int_literal", AllowedTokens: []string{}, Reason: fmt.Sprintf("invalid integer literal %q", args[0])}

	case "dec":
		if len(args) == 0 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "dec_literal", AllowedTokens: []string{}}
		}
		if len(args) > 1 {
			return PrefixValidation{ValidPrefix: false, ExpectedCategory: "eol", AllowedTokens: []string{}, Reason: "dec takes exactly 1 decimal literal"}
		}
		if reDecimal.MatchString(args[0]) {
			return PrefixValidation{ValidPrefix: true, CompleteLine: true, ExpectedCategory: "eol", AllowedTokens: []string{}}
		}
		if !trailingSpace && (args[0] == "-" || reInt.MatchString(args[0]) || strings.HasSuffix(args[0], ".")) {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "dec_literal", AllowedTokens: []string{}}
		}
		return PrefixValidation{ValidPrefix: false, ExpectedCategory: "dec_literal", AllowedTokens: []string{}, Reason: fmt.Sprintf("invalid decimal literal %q", args[0])}

	case "str":
		if len(args) == 0 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "string_literal", AllowedTokens: []string{}}
		}
		if len(args) > 1 {
			return PrefixValidation{ValidPrefix: false, ExpectedCategory: "eol", AllowedTokens: []string{}, Reason: "str takes exactly 1 quoted string"}
		}
		if isQuotedLiteralComplete(args[0]) {
			return PrefixValidation{ValidPrefix: true, CompleteLine: true, ExpectedCategory: "eol", AllowedTokens: []string{}}
		}
		if !trailingSpace && strings.HasPrefix(args[0], "\"") {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "string_literal", AllowedTokens: []string{}}
		}
		return PrefixValidation{ValidPrefix: false, ExpectedCategory: "string_literal", AllowedTokens: []string{}, Reason: fmt.Sprintf("invalid string literal %q", args[0])}

	case "bool":
		bools := []string{"true", "false"}
		if len(args) == 0 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "bool_literal", AllowedTokens: bools}
		}
		if len(args) > 1 {
			return PrefixValidation{ValidPrefix: false, ExpectedCategory: "eol", AllowedTokens: []string{}, Reason: "bool takes exactly 1 boolean literal"}
		}
		if containsStr(bools, args[0]) {
			return PrefixValidation{ValidPrefix: true, CompleteLine: true, ExpectedCategory: "eol", AllowedTokens: []string{}}
		}
		if !trailingSpace {
			if m := filterByPrefix(bools, args[0]); len(m) > 0 {
				return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "bool_literal", AllowedTokens: m}
			}
		}
		return PrefixValidation{ValidPrefix: false, ExpectedCategory: "bool_literal", AllowedTokens: bools, Reason: fmt.Sprintf("invalid bool literal %q", args[0])}

	case "not":
		allowed := st.boolSSATokens()
		if len(args) == 0 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "bool_ssa_ref", AllowedTokens: allowed}
		}
		ok, partial := st.validateSSASlot(args[0], trailingSpace, len(args) == 1, allowed, "bool SSA ref for not", "bool_ssa_ref")
		if !ok {
			return *partial
		}
		if len(args) > 1 {
			return PrefixValidation{ValidPrefix: false, ExpectedCategory: "eol", AllowedTokens: []string{}, Reason: "not takes exactly 1 operand"}
		}
		return PrefixValidation{ValidPrefix: true, CompleteLine: true, ExpectedCategory: "eol", AllowedTokens: []string{}}

	case "imp":
		allowed := st.boolSSATokens()
		if len(args) == 0 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "bool_ssa_ref", AllowedTokens: allowed}
		}
		for i, a := range args {
			if i >= 2 {
				return PrefixValidation{ValidPrefix: false, ExpectedCategory: "eol", AllowedTokens: []string{}, Reason: "imp takes exactly 2 bool operands"}
			}
			ok, partial := st.validateSSASlot(a, trailingSpace, i == len(args)-1, allowed, "bool SSA ref for imp", "bool_ssa_ref")
			if !ok {
				return *partial
			}
		}
		if len(args) == 1 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "bool_ssa_ref", AllowedTokens: allowed}
		}
		return PrefixValidation{ValidPrefix: true, CompleteLine: true, ExpectedCategory: "eol", AllowedTokens: []string{}}

	case "and", "or":
		allowed := st.boolSSATokens()
		if len(args) == 0 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "bool_ssa_ref", AllowedTokens: allowed}
		}
		for i, a := range args {
			ok, partial := st.validateSSASlot(a, trailingSpace, i == len(args)-1, allowed, fmt.Sprintf("bool SSA ref for %s", op), "bool_ssa_ref")
			if !ok {
				return *partial
			}
		}
		return PrefixValidation{
			ValidPrefix:      true,
			CompleteLine:     len(args) >= 2,
			ExpectedCategory: "bool_ssa_ref",
			AllowedTokens:    allowed,
		}

	case "if":
		boolAllowed := st.boolSSATokens()
		if len(args) == 0 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "bool_ssa_ref", AllowedTokens: boolAllowed}
		}
		ok0, partial0 := st.validateSSASlot(args[0], trailingSpace, len(args) == 1, boolAllowed, "bool condition SSA ref for if", "bool_ssa_ref")
		if !ok0 {
			return *partial0
		}
		allRefs := st.allSSATokens()
		if len(args) == 1 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "ssa_ref", AllowedTokens: allRefs}
		}
		ok1, partial1 := st.validateSSASlot(args[1], trailingSpace, len(args) == 2, allRefs, "then-branch SSA ref for if", "ssa_ref")
		if !ok1 {
			return *partial1
		}
		id1, _ := st.parseSSAID(args[1])
		matchAllowed := st.matchingTypeSSATokens(id1, true)
		if len(args) == 2 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "typed_ssa_ref", AllowedTokens: matchAllowed}
		}
		ok2, partial2 := st.validateSSASlot(args[2], trailingSpace, len(args) == 3, matchAllowed, fmt.Sprintf("%s SSA ref matching if then-branch %s", st.ssaTypes[id1], args[1]), "typed_ssa_ref")
		if !ok2 {
			return *partial2
		}
		if len(args) > 3 {
			return PrefixValidation{ValidPrefix: false, ExpectedCategory: "eol", AllowedTokens: []string{}, Reason: "if takes exactly 3 operands"}
		}
		return PrefixValidation{ValidPrefix: true, CompleteLine: true, ExpectedCategory: "eol", AllowedTokens: []string{}}

	case "mul_bounded":
		numAllowed := st.numericSSATokens(false)
		if len(args) == 0 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "numeric_ssa_ref", AllowedTokens: numAllowed}
		}
		ok0, partial0 := st.validateSSASlot(args[0], trailingSpace, len(args) == 1, numAllowed, "numeric (int/decimal) SSA ref for mul_bounded", "numeric_ssa_ref")
		if !ok0 {
			return *partial0
		}
		id0, _ := st.parseSSAID(args[0])
		secondAllowed := numAllowed
		desc1 := "numeric (int/decimal) SSA ref for mul_bounded"
		cat1 := "numeric_ssa_ref"
		if st.ssaTypes[id0] == TyDecimal {
			secondAllowed = st.intSSATokens()
			desc1 = "int SSA ref for decimal mul_bounded"
			cat1 = "int_ssa_ref"
		}
		if len(args) == 1 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: cat1, AllowedTokens: secondAllowed}
		}
		ok1, partial1 := st.validateSSASlot(args[1], trailingSpace, len(args) == 2, secondAllowed, desc1, cat1)
		if !ok1 {
			return *partial1
		}
		if len(args) > 2 {
			return PrefixValidation{ValidPrefix: false, ExpectedCategory: "eol", AllowedTokens: []string{}, Reason: "mul_bounded takes exactly 2 operands"}
		}
		return PrefixValidation{ValidPrefix: true, CompleteLine: true, ExpectedCategory: "eol", AllowedTokens: []string{}}

	case "let":
		if len(args) == 0 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "identifier", AllowedTokens: []string{}}
		}
		if !reIdent.MatchString(args[0]) || reservedWords[args[0]] {
			return PrefixValidation{ValidPrefix: false, ExpectedCategory: "identifier", AllowedTokens: []string{}, Reason: fmt.Sprintf("invalid let variable name %q", args[0])}
		}
		allRefs := st.allSSATokens()
		if len(args) == 1 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "ssa_ref", AllowedTokens: allRefs}
		}
		ok1, partial1 := st.validateSSASlot(args[1], trailingSpace, len(args) == 2, allRefs, "value SSA ref for let", "ssa_ref")
		if !ok1 {
			return *partial1
		}
		if len(args) == 2 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "ssa_ref", AllowedTokens: allRefs}
		}
		ok2, partial2 := st.validateSSASlot(args[2], trailingSpace, len(args) == 3, allRefs, "body SSA ref for let", "ssa_ref")
		if !ok2 {
			return *partial2
		}
		if len(args) > 3 {
			return PrefixValidation{ValidPrefix: false, ExpectedCategory: "eol", AllowedTokens: []string{}, Reason: "let takes 3 arguments (<ident> <val_ssa> <body_ssa>)"}
		}
		return PrefixValidation{ValidPrefix: true, CompleteLine: true, ExpectedCategory: "eol", AllowedTokens: []string{}}

	case "add", "sub", "min", "max", "lt", "le", "gt", "ge":
		allowDate := op == "lt" || op == "le" || op == "gt" || op == "ge"
		numAllowed := st.numericSSATokens(allowDate)
		desc0 := "numeric (int/decimal) SSA ref for " + op
		if allowDate {
			desc0 = "numeric/date (int/decimal/date) SSA ref for " + op
		}
		if len(args) == 0 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "numeric_ssa_ref", AllowedTokens: numAllowed}
		}
		ok0, partial0 := st.validateSSASlot(args[0], trailingSpace, len(args) == 1, numAllowed, desc0, "numeric_ssa_ref")
		if !ok0 {
			return *partial0
		}
		id0, _ := st.parseSSAID(args[0])
		matchAllowed := st.matchingTypeSSATokens(id0, false)
		if len(args) == 1 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "typed_ssa_ref", AllowedTokens: matchAllowed}
		}
		ok1, partial1 := st.validateSSASlot(args[1], trailingSpace, len(args) == 2, matchAllowed, fmt.Sprintf("%s SSA ref matching arg0 %s (no implicit cast)", st.ssaTypes[id0], args[0]), "typed_ssa_ref")
		if !ok1 {
			return *partial1
		}
		if len(args) > 2 {
			return PrefixValidation{ValidPrefix: false, ExpectedCategory: "eol", AllowedTokens: []string{}, Reason: op + " takes exactly 2 operands"}
		}
		return PrefixValidation{ValidPrefix: true, CompleteLine: true, ExpectedCategory: "eol", AllowedTokens: []string{}}

	case "abs":
		numAllowed := st.numericSSATokens(false)
		if len(args) == 0 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "numeric_ssa_ref", AllowedTokens: numAllowed}
		}
		ok0, partial0 := st.validateSSASlot(args[0], trailingSpace, len(args) == 1, numAllowed, "numeric (int/decimal) SSA ref for abs", "numeric_ssa_ref")
		if !ok0 {
			return *partial0
		}
		if len(args) > 1 {
			return PrefixValidation{ValidPrefix: false, ExpectedCategory: "eol", AllowedTokens: []string{}, Reason: "abs takes exactly 1 operand"}
		}
		return PrefixValidation{ValidPrefix: true, CompleteLine: true, ExpectedCategory: "eol", AllowedTokens: []string{}}

	case "eq", "ne":
		allRefs := st.allSSATokens()
		if len(args) == 0 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "ssa_ref", AllowedTokens: allRefs}
		}
		ok0, partial0 := st.validateSSASlot(args[0], trailingSpace, len(args) == 1, allRefs, "SSA ref for "+op, "ssa_ref")
		if !ok0 {
			return *partial0
		}
		id0, _ := st.parseSSAID(args[0])
		matchAllowed := st.matchingTypeSSATokens(id0, true)
		if len(args) == 1 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "typed_ssa_ref", AllowedTokens: matchAllowed}
		}
		ok1, partial1 := st.validateSSASlot(args[1], trailingSpace, len(args) == 2, matchAllowed, fmt.Sprintf("%s SSA ref matching %s", st.ssaTypes[id0], args[0]), "typed_ssa_ref")
		if !ok1 {
			return *partial1
		}
		if len(args) > 2 {
			return PrefixValidation{ValidPrefix: false, ExpectedCategory: "eol", AllowedTokens: []string{}, Reason: op + " takes exactly 2 operands"}
		}
		return PrefixValidation{ValidPrefix: true, CompleteLine: true, ExpectedCategory: "eol", AllowedTokens: []string{}}

	case "in":
		allRefs := st.allSSATokens()
		if len(args) == 0 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "ssa_ref", AllowedTokens: allRefs}
		}
		ok0, partial0 := st.validateSSASlot(args[0], trailingSpace, len(args) == 1, allRefs, "SSA ref for in", "ssa_ref")
		if !ok0 {
			return *partial0
		}
		id0, _ := st.parseSSAID(args[0])
		matchAllowed := st.matchingTypeSSATokens(id0, true)
		for i := 1; i < len(args); i++ {
			ok, partial := st.validateSSASlot(args[i], trailingSpace, i == len(args)-1, matchAllowed, fmt.Sprintf("%s SSA ref matching %s", st.ssaTypes[id0], args[0]), "typed_ssa_ref")
			if !ok {
				return *partial
			}
		}
		return PrefixValidation{ValidPrefix: true, CompleteLine: len(args) >= 2, ExpectedCategory: "typed_ssa_ref", AllowedTokens: matchAllowed}

	case "len":
		allowed := st.strOrVecSSATokens()
		if len(args) == 0 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "str_or_vec_ssa_ref", AllowedTokens: allowed}
		}
		ok0, partial0 := st.validateSSASlot(args[0], trailingSpace, len(args) == 1, allowed, "str or vec SSA ref for len", "str_or_vec_ssa_ref")
		if !ok0 {
			return *partial0
		}
		if len(args) > 1 {
			return PrefixValidation{ValidPrefix: false, ExpectedCategory: "eol", AllowedTokens: []string{}, Reason: "len takes exactly 1 operand"}
		}
		return PrefixValidation{ValidPrefix: true, CompleteLine: true, ExpectedCategory: "eol", AllowedTokens: []string{}}

	case "trim", "upper", "lower", "date":
		allowed := st.strSSATokens()
		if len(args) == 0 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "str_ssa_ref", AllowedTokens: allowed}
		}
		ok0, partial0 := st.validateSSASlot(args[0], trailingSpace, len(args) == 1, allowed, "str SSA ref for "+op, "str_ssa_ref")
		if !ok0 {
			return *partial0
		}
		if len(args) > 1 {
			return PrefixValidation{ValidPrefix: false, ExpectedCategory: "eol", AllowedTokens: []string{}, Reason: op + " takes exactly 1 operand"}
		}
		return PrefixValidation{ValidPrefix: true, CompleteLine: true, ExpectedCategory: "eol", AllowedTokens: []string{}}

	case "date_diff":
		allowed := st.dateSSATokens()
		if len(args) == 0 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "date_ssa_ref", AllowedTokens: allowed}
		}
		for i, a := range args {
			if i >= 2 {
				return PrefixValidation{ValidPrefix: false, ExpectedCategory: "eol", AllowedTokens: []string{}, Reason: "date_diff takes exactly 2 date operands"}
			}
			ok, partial := st.validateSSASlot(a, trailingSpace, i == len(args)-1, allowed, "date SSA ref for date_diff", "date_ssa_ref")
			if !ok {
				return *partial
			}
		}
		if len(args) == 1 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "date_ssa_ref", AllowedTokens: allowed}
		}
		return PrefixValidation{ValidPrefix: true, CompleteLine: true, ExpectedCategory: "eol", AllowedTokens: []string{}}

	case "get":
		recAllowed := st.recordSSATokens()
		if len(args) == 0 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "record_ssa_ref", AllowedTokens: recAllowed}
		}
		ok0, partial0 := st.validateSSASlot(args[0], trailingSpace, len(args) == 1, recAllowed, "record SSA ref for get", "record_ssa_ref")
		if !ok0 {
			return *partial0
		}
		id0, _ := st.parseSSAID(args[0])
		fmap := st.recordFieldsOf(id0)
		fieldNames := make([]string, 0, len(fmap))
		for fn := range fmap {
			fieldNames = append(fieldNames, fn)
		}
		sort.Strings(fieldNames)
		if len(args) == 1 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "record_field", AllowedTokens: fieldNames}
		}
		if len(args) > 2 {
			return PrefixValidation{ValidPrefix: false, ExpectedCategory: "eol", AllowedTokens: []string{}, Reason: "get takes exactly 2 arguments (<@record> <field>)"}
		}
		if len(fieldNames) > 0 {
			if containsStr(fieldNames, args[1]) {
				return PrefixValidation{ValidPrefix: true, CompleteLine: true, ExpectedCategory: "eol", AllowedTokens: []string{}}
			}
			if !trailingSpace {
				if m := filterByPrefix(fieldNames, args[1]); len(m) > 0 {
					return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "record_field", AllowedTokens: m}
				}
			}
			return PrefixValidation{ValidPrefix: false, ExpectedCategory: "record_field", AllowedTokens: fieldNames, Reason: fmt.Sprintf("record %s has no field %q", args[0], args[1])}
		}
		return PrefixValidation{ValidPrefix: true, CompleteLine: true, ExpectedCategory: "eol", AllowedTokens: []string{}}

	case "record_lit":
		var recTypes []string
		for _, tn := range st.typeNames {
			if resolved := st.resolveTypeRef(st.typeDecls[tn]); resolved.Spec.Kind == TyRecord {
				recTypes = append(recTypes, tn)
			}
		}
		if len(args) == 0 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "record_type_name", AllowedTokens: recTypes}
		}
		if len(recTypes) > 0 && !containsStr(recTypes, args[0]) {
			if len(args) == 1 && !trailingSpace {
				if m := filterByPrefix(recTypes, args[0]); len(m) > 0 {
					return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "record_type_name", AllowedTokens: m}
				}
			}
			return PrefixValidation{ValidPrefix: false, ExpectedCategory: "record_type_name", AllowedTokens: recTypes, Reason: fmt.Sprintf("unknown record type %q", args[0])}
		}
		if len(args) == 1 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "record_field_assignment", AllowedTokens: st.allSSATokens()}
		}
		return PrefixValidation{ValidPrefix: true, CompleteLine: true, ExpectedCategory: "record_field_assignment", AllowedTokens: st.allSSATokens()}

	case "scale_mul":
		numAllowed := st.numericSSATokens(false)
		if len(args) == 0 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "numeric_ssa_ref", AllowedTokens: numAllowed}
		}
		ok0, partial0 := st.validateSSASlot(args[0], trailingSpace, len(args) == 1, numAllowed, "int/decimal SSA ref for scale_mul", "numeric_ssa_ref")
		if !ok0 {
			return *partial0
		}
		intAllowed := st.intSSATokens()
		if len(args) == 1 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "int_ssa_ref", AllowedTokens: intAllowed}
		}
		ok1, partial1 := st.validateSSASlot(args[1], trailingSpace, len(args) == 2, intAllowed, "int numerator SSA ref for scale_mul", "int_ssa_ref")
		if !ok1 {
			return *partial1
		}
		if len(args) == 2 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "int_ssa_ref", AllowedTokens: intAllowed}
		}
		ok2, partial2 := st.validateSSASlot(args[2], trailingSpace, len(args) == 3, intAllowed, "int denominator SSA ref for scale_mul", "int_ssa_ref")
		if !ok2 {
			return *partial2
		}
		modes := make([]string, len(alirRoundModes))
		copy(modes, alirRoundModes)
		if len(args) == 3 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "round_mode", AllowedTokens: modes}
		}
		if len(args) > 4 {
			return PrefixValidation{ValidPrefix: false, ExpectedCategory: "eol", AllowedTokens: []string{}, Reason: "scale_mul takes exactly 4 arguments"}
		}
		if containsStr(alirRoundModes, args[3]) {
			return PrefixValidation{ValidPrefix: true, CompleteLine: true, ExpectedCategory: "eol", AllowedTokens: []string{}}
		}
		if !trailingSpace {
			if m := filterByPrefix(alirRoundModes, args[3]); len(m) > 0 {
				return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "round_mode", AllowedTokens: m}
			}
		}
		return PrefixValidation{ValidPrefix: false, ExpectedCategory: "round_mode", AllowedTokens: modes, Reason: fmt.Sprintf("invalid round mode %q", args[3])}

	case "opinion":
		intAllowed := st.intSSATokens()
		if len(args) == 0 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "int_ssa_ref", AllowedTokens: intAllowed}
		}
		for i, a := range args {
			if i >= 4 {
				return PrefixValidation{ValidPrefix: false, ExpectedCategory: "eol", AllowedTokens: []string{}, Reason: "opinion takes exactly 4 int operands"}
			}
			ok, partial := st.validateSSASlot(a, trailingSpace, i == len(args)-1, intAllowed, "int SSA ref for opinion", "int_ssa_ref")
			if !ok {
				return *partial
			}
		}
		if len(args) < 4 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "int_ssa_ref", AllowedTokens: intAllowed}
		}
		return PrefixValidation{ValidPrefix: true, CompleteLine: true, ExpectedCategory: "eol", AllowedTokens: []string{}}

	case "belief", "disbelief", "uncertainty", "expected_prob":
		opAllowed := st.opinionSSATokens()
		if len(args) == 0 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "opinion_ssa_ref", AllowedTokens: opAllowed}
		}
		ok0, partial0 := st.validateSSASlot(args[0], trailingSpace, len(args) == 1, opAllowed, "opinion SSA ref for "+op, "opinion_ssa_ref")
		if !ok0 {
			return *partial0
		}
		if len(args) > 1 {
			return PrefixValidation{ValidPrefix: false, ExpectedCategory: "eol", AllowedTokens: []string{}, Reason: op + " takes exactly 1 opinion operand"}
		}
		return PrefixValidation{ValidPrefix: true, CompleteLine: true, ExpectedCategory: "eol", AllowedTokens: []string{}}

	case "consensus":
		opAllowed := st.opinionSSATokens()
		if len(args) == 0 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "opinion_ssa_ref", AllowedTokens: opAllowed}
		}
		for i, a := range args {
			if i >= 2 {
				return PrefixValidation{ValidPrefix: false, ExpectedCategory: "eol", AllowedTokens: []string{}, Reason: "consensus takes exactly 2 opinion operands"}
			}
			ok, partial := st.validateSSASlot(a, trailingSpace, i == len(args)-1, opAllowed, "opinion SSA ref for consensus", "opinion_ssa_ref")
			if !ok {
				return *partial
			}
		}
		if len(args) == 1 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "opinion_ssa_ref", AllowedTokens: opAllowed}
		}
		return PrefixValidation{ValidPrefix: true, CompleteLine: true, ExpectedCategory: "eol", AllowedTokens: []string{}}

	case "decay":
		opAllowed := st.opinionSSATokens()
		if len(args) == 0 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "opinion_ssa_ref", AllowedTokens: opAllowed}
		}
		ok0, partial0 := st.validateSSASlot(args[0], trailingSpace, len(args) == 1, opAllowed, "opinion SSA ref for decay", "opinion_ssa_ref")
		if !ok0 {
			return *partial0
		}
		intAllowed := st.intSSATokens()
		if len(args) == 1 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "int_ssa_ref", AllowedTokens: intAllowed}
		}
		ok1, partial1 := st.validateSSASlot(args[1], trailingSpace, len(args) == 2, intAllowed, "int ppm factor SSA ref for decay", "int_ssa_ref")
		if !ok1 {
			return *partial1
		}
		if len(args) > 2 {
			return PrefixValidation{ValidPrefix: false, ExpectedCategory: "eol", AllowedTokens: []string{}, Reason: "decay takes exactly 2 operands"}
		}
		return PrefixValidation{ValidPrefix: true, CompleteLine: true, ExpectedCategory: "eol", AllowedTokens: []string{}}

	case "promote_quorum":
		allRefs := st.allSSATokens()
		if len(args) == 0 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "ssa_ref", AllowedTokens: allRefs}
		}
		ok0, partial0 := st.validateSSASlot(args[0], trailingSpace, len(args) == 1, allRefs, "value SSA ref for promote_quorum", "ssa_ref")
		if !ok0 {
			return *partial0
		}
		opAllowed := st.opinionSSATokens()
		if len(args) == 1 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "opinion_ssa_ref", AllowedTokens: opAllowed}
		}
		ok1, partial1 := st.validateSSASlot(args[1], trailingSpace, len(args) == 2, opAllowed, "opinion SSA ref for promote_quorum", "opinion_ssa_ref")
		if !ok1 {
			return *partial1
		}
		intAllowed := st.intSSATokens()
		if len(args) == 2 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "int_ssa_ref", AllowedTokens: intAllowed}
		}
		ok2, partial2 := st.validateSSASlot(args[2], trailingSpace, len(args) == 3, intAllowed, "int min_belief SSA ref for promote_quorum", "int_ssa_ref")
		if !ok2 {
			return *partial2
		}
		if len(args) == 3 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "int_ssa_ref", AllowedTokens: intAllowed}
		}
		ok3, partial3 := st.validateSSASlot(args[3], trailingSpace, len(args) == 4, intAllowed, "int max_uncertainty SSA ref for promote_quorum", "int_ssa_ref")
		if !ok3 {
			return *partial3
		}
		if len(args) > 4 {
			return PrefixValidation{ValidPrefix: false, ExpectedCategory: "eol", AllowedTokens: []string{}, Reason: "promote_quorum takes exactly 4 operands"}
		}
		return PrefixValidation{ValidPrefix: true, CompleteLine: true, ExpectedCategory: "eol", AllowedTokens: []string{}}

	case "promote_verified":
		allRefs := st.allSSATokens()
		if len(args) == 0 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "ssa_ref", AllowedTokens: allRefs}
		}
		ok0, partial0 := st.validateSSASlot(args[0], trailingSpace, len(args) == 1, allRefs, "value SSA ref for promote_verified", "ssa_ref")
		if !ok0 {
			return *partial0
		}
		boolAllowed := st.boolSSATokens()
		if len(args) == 1 {
			return PrefixValidation{ValidPrefix: true, CompleteLine: false, ExpectedCategory: "bool_ssa_ref", AllowedTokens: boolAllowed}
		}
		ok1, partial1 := st.validateSSASlot(args[1], trailingSpace, len(args) == 2, boolAllowed, "bool guard SSA ref for promote_verified", "bool_ssa_ref")
		if !ok1 {
			return *partial1
		}
		if len(args) > 2 {
			return PrefixValidation{ValidPrefix: false, ExpectedCategory: "eol", AllowedTokens: []string{}, Reason: "promote_verified takes exactly 2 operands"}
		}
		return PrefixValidation{ValidPrefix: true, CompleteLine: true, ExpectedCategory: "eol", AllowedTokens: []string{}}
	}

	return PrefixValidation{
		ValidPrefix:      false,
		CompleteLine:     false,
		ExpectedCategory: "opcode",
		AllowedTokens:    allALIRValidOpcodes,
		Reason:           fmt.Sprintf("unsupported ALIR opcode %q", op),
	}
}
