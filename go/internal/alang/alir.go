package alang

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"slices"
	"sort"
	"strconv"
	"strings"
)

// AlirOpcode is the linear SSA opcode enum for A-Lang Omega (fixed arity, bracket-free).
type AlirOpcode uint16

const (
	OpInt AlirOpcode = iota + 1
	OpDec
	OpStr
	OpBool
	OpVar
	OpEq
	OpNe
	OpLt
	OpLe
	OpGt
	OpGe
	OpAdd
	OpSub
	OpLen
	OpNot
	OpImp
	OpAnd
	OpOr
	OpDate
	OpTrim
	OpUpper
	OpLower
	OpIf
	OpDateDiff
	OpIn
	OpMin
	OpMax
	OpAbs
	OpGet
	OpRecordLit
	OpScaleMul
	OpOpinion
	OpBelief
	OpDisbelief
	OpUncertainty
	OpExpectedProb
	OpConsensus
	OpDecay
	OpPromoteQuorum
	OpPromoteVerified
	OpVecLit
	OpAt
	OpVecSum
	OpVecMapSum
	OpForallVec
	OpExistsVec
	OpLet
	OpMulBounded
)

var opToName = map[AlirOpcode]string{
	OpInt: "int", OpDec: "dec", OpStr: "str", OpBool: "bool", OpVar: "var",
	OpEq: "eq", OpNe: "ne", OpLt: "lt", OpLe: "le", OpGt: "gt", OpGe: "ge",
	OpAdd: "add", OpSub: "sub", OpLen: "len", OpNot: "not", OpImp: "imp",
	OpAnd: "and", OpOr: "or", OpDate: "date", OpTrim: "trim", OpUpper: "upper",
	OpLower: "lower", OpIf: "if", OpDateDiff: "date_diff", OpIn: "in",
	OpMin: "min", OpMax: "max", OpAbs: "abs", OpGet: "get", OpRecordLit: "record_lit",
	OpScaleMul: "scale_mul", OpOpinion: "opinion", OpBelief: "belief",
	OpDisbelief: "disbelief", OpUncertainty: "uncertainty", OpExpectedProb: "expected_prob",
	OpConsensus: "consensus", OpDecay: "decay", OpPromoteQuorum: "promote_quorum",
	OpPromoteVerified: "promote_verified",
	OpVecLit: "vec_lit", OpAt: "at", OpVecSum: "vec_sum",
	OpVecMapSum: "vec_map_sum", OpForallVec: "forall_vec", OpExistsVec: "exists_vec",
	OpLet: "let", OpMulBounded: "mul_bounded",
}

var nameToOp = func() map[string]AlirOpcode {
	m := map[string]AlirOpcode{}
	for k, v := range opToName {
		m[v] = k
	}
	return m
}()

var sexprOpToAlir = map[string]AlirOpcode{
	"=": OpEq, "!=": OpNe, "<": OpLt, "<=": OpLe, ">": OpGt, ">=": OpGe,
	"+": OpAdd, "-": OpSub, "len": OpLen, "not": OpNot, "implies": OpImp,
	"and": OpAnd, "or": OpOr, "date": OpDate, "trim": OpTrim, "upper": OpUpper,
	"lower": OpLower, "if": OpIf, "date_diff": OpDateDiff, "in": OpIn,
	"min": OpMin, "max": OpMax, "abs": OpAbs, "get": OpGet, "record_lit": OpRecordLit,
	"scale_mul": OpScaleMul, "opinion": OpOpinion, "belief": OpBelief,
	"disbelief": OpDisbelief, "uncertainty": OpUncertainty, "expected_prob": OpExpectedProb,
	"consensus": OpConsensus, "decay": OpDecay, "promote_quorum": OpPromoteQuorum,
	"promote_verified": OpPromoteVerified,
	"vec_lit": OpVecLit, "at": OpAt, "vec_sum": OpVecSum,
	"vec_map_sum": OpVecMapSum, "forall_vec": OpForallVec, "exists_vec": OpExistsVec,
	"let": OpLet, "mul_bounded": OpMulBounded,
}

var alirOpToSexpr = func() map[AlirOpcode]string {
	m := map[AlirOpcode]string{}
	for k, v := range sexprOpToAlir {
		m[v] = k
	}
	return m
}()

func isCommutativeOp(op AlirOpcode) bool {
	switch op {
	case OpEq, OpNe, OpAdd, OpMin, OpMax, OpConsensus, OpMulBounded:
		return true
	}
	return false
}

// AlirNode is a 16-byte fixed-width SSA DAG node descriptor.
type AlirNode struct {
	Opcode    AlirOpcode
	Epistemic EpistemicLevel
	Flags     uint8  // Rounding mode for scale_mul (0=floor,1=ceil,2=half_even); 0/1 for bool
	Arg0      uint32 // Left child node ID, constant pool index, or ExtraArgs start offset (depends on opcode)
	Arg1      uint32 // Right child node ID, constant pool index, or ExtraArgs length
	Arg2      uint32 // Third child node ID or string table index (e.g. get field name / record_lit type name)
}

type AlirClauseRef struct {
	NodeID uint32
	Code   string
	Note   string
	Author string
}

type AlirEmitRef struct {
	Field  string
	NodeID uint32
}

type AlirUnit struct {
	Kind       string // "rule" | "transform" | "memory"
	Name       string
	Epoch      int64
	ParentHash string
	Evolution  string
	Inputs     []InputDecl
	Outputs    []InputDecl
	Nodes      []AlirNode
	ExtraArgs  []uint32
	IntPool    []int64
	StrPool    []string
	FieldNames []string // Field name table for record_lit (indexed by Arg2/Flags)
	Requires   []AlirClauseRef
	Emits      []AlirEmitRef
	Ensures    []AlirClauseRef
	Digest     [32]byte
}

type AlirProgram struct {
	Module    string
	Imports   []ImportDecl
	Skill     *SkillDecl
	Types     []TypeDecl
	Units     []AlirUnit
	Flows     []FlowDecl
	Protocols []ProtocolDecl
	Worlds    []WorldDecl
	Digest    [32]byte
}

type TokenEfficiencyReport struct {
	AlangTokens          int     `json:"alang_tokens"`
	AlirTokens           int     `json:"alir_tokens"`
	AlangBytes           int     `json:"alang_bytes"`
	AlirBytes            int     `json:"alir_bytes"`
	AlangMaxBracketDepth int     `json:"alang_max_bracket_depth"`
	AlirMaxBracketDepth  int     `json:"alir_max_bracket_depth"`
	TokenReductionPct    float64 `json:"token_reduction_pct"`
	CanonicalHashHex     string  `json:"canonical_hash"`
}

// ---------- AST -> Hash-Consed AC-Canonical ALIR ----------

type unitBuilder struct {
	u           AlirUnit
	memo        map[string]uint32
	nodeDigests []string
	strIdx      map[string]uint32
	intIdx      map[int64]uint32
}

func newUnitBuilder(kind, name string) *unitBuilder {
	return &unitBuilder{
		u:      AlirUnit{Kind: kind, Name: name},
		memo:   map[string]uint32{},
		strIdx: map[string]uint32{},
		intIdx: map[int64]uint32{},
	}
}

func (b *unitBuilder) internStr(s string) uint32 {
	if idx, ok := b.strIdx[s]; ok {
		return idx
	}
	idx := uint32(len(b.u.StrPool))
	b.u.StrPool = append(b.u.StrPool, s)
	b.strIdx[s] = idx
	return idx
}

func (b *unitBuilder) internInt(v int64) uint32 {
	if idx, ok := b.intIdx[v]; ok {
		return idx
	}
	idx := uint32(len(b.u.IntPool))
	b.u.IntPool = append(b.u.IntPool, v)
	b.intIdx[v] = idx
	return idx
}

func (b *unitBuilder) addNode(key string, node AlirNode) uint32 {
	if id, ok := b.memo[key]; ok {
		return id
	}
	id := uint32(len(b.u.Nodes))
	b.u.Nodes = append(b.u.Nodes, node)
	h := sha256.Sum256([]byte(key))
	b.nodeDigests = append(b.nodeDigests, hex.EncodeToString(h[:8]))
	b.memo[key] = id
	return id
}

func roundModeToFlag(m string) uint8 {
	switch m {
	case "round_ceil":
		return 1
	case "round_half_even":
		return 2
	default:
		return 0
	}
}

func flagToRoundMode(f uint8) string {
	switch f {
	case 1:
		return "round_ceil"
	case 2:
		return "round_half_even"
	default:
		return "round_floor"
	}
}

func (b *unitBuilder) lowerExpr(e *Expr) uint32 {
	switch e.Kind {
	case ExprInt:
		idx := b.internInt(e.Int)
		return b.addNode(fmt.Sprintf("int:%d", e.Int), AlirNode{Opcode: OpInt, Epistemic: e.Epistemic, Arg0: idx})
	case ExprDec:
		idx := b.internStr(e.Str)
		return b.addNode("dec:"+e.Str, AlirNode{Opcode: OpDec, Epistemic: e.Epistemic, Arg0: idx})
	case ExprStr:
		idx := b.internStr(e.Str)
		return b.addNode("str:"+jsonQ(e.Str), AlirNode{Opcode: OpStr, Epistemic: e.Epistemic, Arg0: idx})
	case ExprBool:
		var fl uint8
		if e.Bool {
			fl = 1
		}
		return b.addNode(fmt.Sprintf("bool:%d", fl), AlirNode{Opcode: OpBool, Epistemic: e.Epistemic, Flags: fl})
	case ExprVar:
		idx := b.internStr(e.Name)
		return b.addNode("var:"+e.Name, AlirNode{Opcode: OpVar, Epistemic: e.Epistemic, Arg0: idx})
	case ExprCall:
		op := sexprOpToAlir[e.Op]
		argIDs := make([]uint32, len(e.Args))
		for i, a := range e.Args {
			argIDs[i] = b.lowerExpr(a)
		}

		// AC-Canonicalization: sort commutative operator children by structural hash so (+ a b) and (+ b a) yield identical DAGs and hashes
		if isCommutativeOp(op) && len(argIDs) == 2 {
			sort.SliceStable(argIDs, func(i, j int) bool {
				return b.nodeDigests[argIDs[i]] < b.nodeDigests[argIDs[j]]
			})
		}

		switch op {
		case OpAdd:
			if len(argIDs) > 2 {
				acc := argIDs[0]
				for i := 1; i < len(argIDs); i++ {
					l, r := acc, argIDs[i]
					if b.nodeDigests[r] < b.nodeDigests[l] {
						l, r = r, l
					}
					key := fmt.Sprintf("add:%s,%s", b.nodeDigests[l], b.nodeDigests[r])
					acc = b.addNode(key, AlirNode{Opcode: OpAdd, Epistemic: e.Epistemic, Arg0: l, Arg1: r})
				}
				return acc
			}
			key := fmt.Sprintf("add:%s,%s", b.nodeDigests[argIDs[0]], b.nodeDigests[argIDs[1]])
			return b.addNode(key, AlirNode{Opcode: OpAdd, Epistemic: e.Epistemic, Arg0: argIDs[0], Arg1: argIDs[1]})

		case OpGet:
			fIdx := b.internStr(e.Name)
			key := fmt.Sprintf("get:%s:%s", b.nodeDigests[argIDs[0]], e.Name)
			return b.addNode(key, AlirNode{Opcode: OpGet, Epistemic: e.Epistemic, Arg0: argIDs[0], Arg2: fIdx})

		case OpVecMapSum:
			fIdx := b.internStr(e.Name)
			key := fmt.Sprintf("vec_map_sum:%s:%s", b.nodeDigests[argIDs[0]], e.Name)
			return b.addNode(key, AlirNode{Opcode: OpVecMapSum, Epistemic: e.Epistemic, Arg0: argIDs[0], Arg2: fIdx})

		case OpVecLit:
			elemFlat := "bool"
			if e.VecElemRef != nil {
				elemFlat = formatTypeRefFlat(*e.VecElemRef)
			}
			typeIdx := b.internStr(elemFlat)
			off := uint32(len(b.u.ExtraArgs))
			b.u.ExtraArgs = append(b.u.ExtraArgs, argIDs...)
			parts := make([]string, len(argIDs))
			for i, id := range argIDs {
				parts[i] = b.nodeDigests[id]
			}
			key := fmt.Sprintf("vec_lit:%s:%s", elemFlat, strings.Join(parts, ","))
			return b.addNode(key, AlirNode{Opcode: OpVecLit, Epistemic: e.Epistemic, Arg0: off, Arg1: uint32(len(argIDs)), Arg2: typeIdx})

		case OpForallVec, OpExistsVec, OpLet:
			vIdx := b.internStr(e.Name)
			key := fmt.Sprintf("%s:%s:%s:%s", opToName[op], e.Name, b.nodeDigests[argIDs[0]], b.nodeDigests[argIDs[1]])
			return b.addNode(key, AlirNode{Opcode: op, Epistemic: e.Epistemic, Arg0: argIDs[0], Arg1: argIDs[1], Arg2: vIdx})

		case OpScaleMul:
			fl := roundModeToFlag(e.RoundMode)
			key := fmt.Sprintf("scale_mul:%s:%s:%s:%d", b.nodeDigests[argIDs[0]], b.nodeDigests[argIDs[1]], b.nodeDigests[argIDs[2]], fl)
			return b.addNode(key, AlirNode{Opcode: OpScaleMul, Epistemic: e.Epistemic, Flags: fl, Arg0: argIDs[0], Arg1: argIDs[1], Arg2: argIDs[2]})

		case OpOpinion, OpPromoteQuorum:
			off := uint32(len(b.u.ExtraArgs))
			b.u.ExtraArgs = append(b.u.ExtraArgs, argIDs...)
			parts := make([]string, len(argIDs))
			for i, id := range argIDs {
				parts[i] = b.nodeDigests[id]
			}
			key := fmt.Sprintf("%s:%s", opToName[op], strings.Join(parts, ","))
			return b.addNode(key, AlirNode{Opcode: op, Epistemic: e.Epistemic, Arg0: off, Arg1: uint32(len(argIDs))})

		case OpRecordLit:
			typeIdx := b.internStr(e.Name)
			// Canonicalize by sorting field names
			type pair struct {
				fn string
				id uint32
			}
			pairs := make([]pair, len(e.FieldNames))
			for i, fn := range e.FieldNames {
				pairs[i] = pair{fn: fn, id: argIDs[i]}
			}
			sort.Slice(pairs, func(i, j int) bool { return pairs[i].fn < pairs[j].fn })
			off := uint32(len(b.u.ExtraArgs))
			var kparts []string
			for _, pr := range pairs {
				fStrIdx := b.internStr(pr.fn)
				b.u.ExtraArgs = append(b.u.ExtraArgs, fStrIdx, pr.id)
				kparts = append(kparts, pr.fn+"="+b.nodeDigests[pr.id])
			}
			key := fmt.Sprintf("record_lit:%s:%s", e.Name, strings.Join(kparts, ","))
			return b.addNode(key, AlirNode{Opcode: OpRecordLit, Epistemic: e.Epistemic, Arg0: off, Arg1: uint32(len(pairs)), Arg2: typeIdx})

		case OpAnd, OpOr, OpIn:
			off := uint32(len(b.u.ExtraArgs))
			b.u.ExtraArgs = append(b.u.ExtraArgs, argIDs...)
			parts := make([]string, len(argIDs))
			for i, id := range argIDs {
				parts[i] = b.nodeDigests[id]
			}
			key := fmt.Sprintf("%s:%s", opToName[op], strings.Join(parts, ","))
			return b.addNode(key, AlirNode{Opcode: op, Epistemic: e.Epistemic, Arg0: off, Arg1: uint32(len(argIDs))})

		default:
			var a0, a1, a2 uint32
			parts := make([]string, len(argIDs))
			for i, id := range argIDs {
				parts[i] = b.nodeDigests[id]
			}
			if len(argIDs) > 0 {
				a0 = argIDs[0]
			}
			if len(argIDs) > 1 {
				a1 = argIDs[1]
			}
			if len(argIDs) > 2 {
				a2 = argIDs[2]
			}
			key := fmt.Sprintf("%s:%s", opToName[op], strings.Join(parts, ","))
			return b.addNode(key, AlirNode{Opcode: op, Epistemic: e.Epistemic, Arg0: a0, Arg1: a1, Arg2: a2})
		}
	}
	return 0
}

// canonicalize renumbers all reachable nodes in post-order according to AC-canonicalized child order,
// rebuilding Nodes / IntPool / StrPool / ExtraArgs and NodeID mappings for Requires / Emits / Ensures,
// ensuring commutatively equivalent expressions (e.g. (+ a b) and (+ b a)) and bidirectional round-trips produce 100% bit-identical .alir and .albc hashes.
func (b *unitBuilder) canonicalize() {
	nb := newUnitBuilder(b.u.Kind, b.u.Name)
	nb.u.Epoch = b.u.Epoch
	nb.u.ParentHash = b.u.ParentHash
	nb.u.Evolution = b.u.Evolution
	nb.u.Inputs = b.u.Inputs
	nb.u.Outputs = b.u.Outputs

	remap := make(map[uint32]uint32, len(b.u.Nodes))

	var emit func(oldID uint32) uint32
	emit = func(oldID uint32) uint32 {
		if newID, ok := remap[oldID]; ok {
			return newID
		}
		n := b.u.Nodes[oldID]
		out := AlirNode{
			Opcode:    n.Opcode,
			Epistemic: n.Epistemic,
			Flags:     n.Flags,
		}
		switch n.Opcode {
		case OpInt:
			out.Arg0 = nb.internInt(b.u.IntPool[n.Arg0])
		case OpDec, OpStr, OpVar:
			out.Arg0 = nb.internStr(b.u.StrPool[n.Arg0])
		case OpBool:
			// Flags already encodes the boolean value completely
		case OpGet, OpVecMapSum:
			out.Arg0 = emit(n.Arg0)
			out.Arg2 = nb.internStr(b.u.StrPool[n.Arg2])
		case OpVecLit:
			typeIdx := nb.internStr(b.u.StrPool[n.Arg2])
			children := make([]uint32, n.Arg1)
			for i := uint32(0); i < n.Arg1; i++ {
				children[i] = emit(b.u.ExtraArgs[n.Arg0+i])
			}
			off := uint32(len(nb.u.ExtraArgs))
			nb.u.ExtraArgs = append(nb.u.ExtraArgs, children...)
			out.Arg0 = off
			out.Arg1 = n.Arg1
			out.Arg2 = typeIdx
		case OpForallVec, OpExistsVec, OpLet:
			out.Arg0 = emit(n.Arg0)
			out.Arg1 = emit(n.Arg1)
			out.Arg2 = nb.internStr(b.u.StrPool[n.Arg2])
		case OpScaleMul:
			out.Arg0 = emit(n.Arg0)
			out.Arg1 = emit(n.Arg1)
			out.Arg2 = emit(n.Arg2)
		case OpRecordLit:
			typeIdx := nb.internStr(b.u.StrPool[n.Arg2])
			pairs := make([]uint32, 0, n.Arg1*2)
			for i := uint32(0); i < n.Arg1; i++ {
				fn := b.u.StrPool[b.u.ExtraArgs[n.Arg0+i*2]]
				cid := emit(b.u.ExtraArgs[n.Arg0+i*2+1])
				pairs = append(pairs, nb.internStr(fn), cid)
			}
			off := uint32(len(nb.u.ExtraArgs))
			nb.u.ExtraArgs = append(nb.u.ExtraArgs, pairs...)
			out.Arg0 = off
			out.Arg1 = n.Arg1
			out.Arg2 = typeIdx
		case OpAnd, OpOr, OpIn, OpOpinion, OpPromoteQuorum:
			children := make([]uint32, n.Arg1)
			for i := uint32(0); i < n.Arg1; i++ {
				children[i] = emit(b.u.ExtraArgs[n.Arg0+i])
			}
			off := uint32(len(nb.u.ExtraArgs))
			nb.u.ExtraArgs = append(nb.u.ExtraArgs, children...)
			out.Arg0 = off
			out.Arg1 = n.Arg1
		case OpLen, OpNot, OpDate, OpTrim, OpUpper, OpLower, OpAbs, OpBelief, OpDisbelief, OpUncertainty, OpExpectedProb, OpVecSum:
			out.Arg0 = emit(n.Arg0)
		case OpIf:
			out.Arg0 = emit(n.Arg0)
			out.Arg1 = emit(n.Arg1)
			out.Arg2 = emit(n.Arg2)
		default:
			out.Arg0 = emit(n.Arg0)
			out.Arg1 = emit(n.Arg1)
		}
		newID := uint32(len(nb.u.Nodes))
		nb.u.Nodes = append(nb.u.Nodes, out)
		remap[oldID] = newID
		return newID
	}

	if len(b.u.Requires) > 0 {
		nb.u.Requires = make([]AlirClauseRef, len(b.u.Requires))
		for i, r := range b.u.Requires {
			r.NodeID = emit(r.NodeID)
			nb.u.Requires[i] = r
		}
	}
	if len(b.u.Emits) > 0 {
		nb.u.Emits = make([]AlirEmitRef, len(b.u.Emits))
		for i, em := range b.u.Emits {
			em.NodeID = emit(em.NodeID)
			nb.u.Emits[i] = em
		}
	}
	if len(b.u.Ensures) > 0 {
		nb.u.Ensures = make([]AlirClauseRef, len(b.u.Ensures))
		for i, ens := range b.u.Ensures {
			ens.NodeID = emit(ens.NodeID)
			nb.u.Ensures[i] = ens
		}
	}

	b.u = nb.u
}

// isAstImportsInlined detects whether ast has already had imported symbols inlined by ResolveImports / CheckProgram,
// preventing CompileToALIR -> FormatALIR from emitting both IMPORT and inlined symbols and causing E_DUPLICATE on re-check.
func isAstImportsInlined(ast ProgramAst) bool {
	if len(ast.Imports) == 0 {
		return false
	}
	// 1. If Resolved fields or type annotations were populated by CheckProgram, ResolveImports has already run
	for _, r := range ast.Rules {
		if len(r.Resolved) > 0 {
			return true
		}
		for _, req := range r.Requires {
			if req.Expr != nil && req.Expr.Ty != nil {
				return true
			}
		}
	}
	for _, tr := range ast.Transforms {
		if len(tr.ResolvedInputs) > 0 || len(tr.ResolvedOutputs) > 0 {
			return true
		}
		for _, em := range tr.Emits {
			if em.Expr != nil && em.Expr.Ty != nil {
				return true
			}
		}
	}
	for _, m := range ast.Memories {
		if len(m.Resolved) > 0 {
			return true
		}
		for _, inv := range m.Invariants {
			if inv.Expr != nil && inv.Expr.Ty != nil {
				return true
			}
		}
	}
	// 2. If CheckProgram has not run but ResolveImports was called directly, verify all referenced named types and units exist in the local AST
	if len(ast.Types)+len(ast.Rules)+len(ast.Transforms)+len(ast.Memories) == 0 {
		return false
	}
	typeNames := make(map[string]bool, len(ast.Types))
	for _, td := range ast.Types {
		typeNames[td.Name] = true
	}
	unitNames := make(map[string]bool, len(ast.Rules)+len(ast.Transforms)+len(ast.Memories))
	for _, r := range ast.Rules {
		unitNames[r.Name] = true
	}
	for _, tr := range ast.Transforms {
		unitNames[tr.Name] = true
	}
	for _, m := range ast.Memories {
		unitNames[m.Name] = true
	}
	var allRefsDefined func(ref TypeRef, depth int) bool
	allRefsDefined = func(ref TypeRef, depth int) bool {
		if depth > 64 {
			return false
		}
		if ref.IsNamed {
			return typeNames[ref.Name]
		}
		switch ref.Spec.Kind {
		case TyVec:
			if ref.Spec.Elem != nil {
				return allRefsDefined(*ref.Spec.Elem, depth+1)
			}
		case TyRecord:
			for _, f := range ref.Spec.Fields {
				if !allRefsDefined(f.Type, depth+1) {
					return false
				}
			}
		}
		return true
	}
	for _, td := range ast.Types {
		if !allRefsDefined(td.Ref, 0) {
			return false
		}
	}
	for _, r := range ast.Rules {
		for _, in := range r.Inputs {
			if !allRefsDefined(in.Type, 0) {
				return false
			}
		}
	}
	for _, tr := range ast.Transforms {
		for _, in := range tr.Inputs {
			if !allRefsDefined(in.Type, 0) {
				return false
			}
		}
		for _, out := range tr.Outputs {
			if !allRefsDefined(out.Type, 0) {
				return false
			}
		}
	}
	for _, m := range ast.Memories {
		for _, in := range m.Inputs {
			if !allRefsDefined(in.Type, 0) {
				return false
			}
		}
	}
	for _, fl := range ast.Flows {
		for _, rr := range fl.RequireRules {
			if !unitNames[rr.Rule] {
				return false
			}
		}
		for _, e := range fl.Edges {
			for _, rn := range e.RequiresRules {
				if !unitNames[rn] {
					return false
				}
			}
		}
	}
	return true
}

func flattenNamespacedAstForALIR(src ProgramAst) ProgramAst {
	hasDot := false
	for _, td := range src.Types {
		if strings.ContainsRune(td.Name, '.') {
			hasDot = true
			break
		}
	}
	if !hasDot {
		for _, r := range src.Rules {
			if strings.ContainsRune(r.Name, '.') {
				hasDot = true
				break
			}
		}
	}
	if !hasDot {
		for _, tr := range src.Transforms {
			if strings.ContainsRune(tr.Name, '.') {
				hasDot = true
				break
			}
		}
	}
	if !hasDot {
		for _, m := range src.Memories {
			if strings.ContainsRune(m.Name, '.') {
				hasDot = true
				break
			}
		}
	}
	if !hasDot {
		for _, fl := range src.Flows {
			if strings.ContainsRune(fl.Name, '.') {
				hasDot = true
				break
			}
		}
	}
	if !hasDot {
		for _, pr := range src.Protocols {
			if strings.ContainsRune(pr.Name, '.') {
				hasDot = true
				break
			}
		}
	}
	if !hasDot {
		return src
	}

	ast := cloneProgramAst(src)
	mangle := func(name string) string { return sanitizeCodeIdent(name) }
	var rewriteTR func(ref *TypeRef)
	rewriteTR = func(ref *TypeRef) {
		if ref.IsNamed {
			ref.Name = mangle(ref.Name)
			return
		}
		if ref.Spec.Elem != nil {
			rewriteTR(ref.Spec.Elem)
		}
		for i := range ref.Spec.Fields {
			rewriteTR(&ref.Spec.Fields[i].Type)
		}
	}
	var rewriteExpr func(e *Expr)
	rewriteExpr = func(e *Expr) {
		if e == nil {
			return
		}
		if e.Kind == ExprCall && (e.Op == "record_lit" || e.Op == "vec_lit") && strings.ContainsRune(e.Name, '.') {
			e.Name = mangle(e.Name)
		}
		for _, a := range e.Args {
			rewriteExpr(a)
		}
	}
	for i := range ast.Types {
		ast.Types[i].Name = mangle(ast.Types[i].Name)
		rewriteTR(&ast.Types[i].Ref)
	}
	for i := range ast.Rules {
		ast.Rules[i].Name = mangle(ast.Rules[i].Name)
		for j := range ast.Rules[i].Inputs {
			rewriteTR(&ast.Rules[i].Inputs[j].Type)
		}
		for j := range ast.Rules[i].Requires {
			rewriteExpr(ast.Rules[i].Requires[j].Expr)
		}
	}
	for i := range ast.Transforms {
		ast.Transforms[i].Name = mangle(ast.Transforms[i].Name)
		for j := range ast.Transforms[i].Inputs {
			rewriteTR(&ast.Transforms[i].Inputs[j].Type)
		}
		for j := range ast.Transforms[i].Outputs {
			rewriteTR(&ast.Transforms[i].Outputs[j].Type)
		}
		for j := range ast.Transforms[i].Requires {
			rewriteExpr(ast.Transforms[i].Requires[j].Expr)
		}
		for j := range ast.Transforms[i].Emits {
			rewriteExpr(ast.Transforms[i].Emits[j].Expr)
		}
		for j := range ast.Transforms[i].Ensures {
			rewriteExpr(ast.Transforms[i].Ensures[j].Expr)
		}
	}
	for i := range ast.Memories {
		ast.Memories[i].Name = mangle(ast.Memories[i].Name)
		for j := range ast.Memories[i].Inputs {
			rewriteTR(&ast.Memories[i].Inputs[j].Type)
		}
		for j := range ast.Memories[i].Invariants {
			rewriteExpr(ast.Memories[i].Invariants[j].Expr)
		}
	}
	for i := range ast.Flows {
		ast.Flows[i].Name = mangle(ast.Flows[i].Name)
		for j := range ast.Flows[i].RequireRules {
			ast.Flows[i].RequireRules[j].Rule = mangle(ast.Flows[i].RequireRules[j].Rule)
		}
		for j := range ast.Flows[i].Edges {
			for k, rn := range ast.Flows[i].Edges[j].RequiresRules {
				ast.Flows[i].Edges[j].RequiresRules[k] = mangle(rn)
			}
			for k, rn := range ast.Flows[i].Edges[j].ClearsRules {
				ast.Flows[i].Edges[j].ClearsRules[k] = mangle(rn)
			}
		}
	}
	var rewritePN func(nodes []ProtoNode)
	rewritePN = func(nodes []ProtoNode) {
		for i := range nodes {
			rewriteTR(&nodes[i].PayloadType)
			for k, rn := range nodes[i].RequiresRules {
				nodes[i].RequiresRules[k] = mangle(rn)
			}
			for bi := range nodes[i].Branches {
				rewritePN(nodes[i].Branches[bi].Nodes)
			}
		}
	}
	for i := range ast.Protocols {
		ast.Protocols[i].Name = mangle(ast.Protocols[i].Name)
		rewritePN(ast.Protocols[i].Nodes)
	}
	for i := range ast.Worlds {
		ast.Worlds[i].Name = mangle(ast.Worlds[i].Name)
	}
	return ast
}

// CompileToALIR lowers a verified or parsed ProgramAst into canonical Hash-Consed ALIR.
func CompileToALIR(ast ProgramAst) (*AlirProgram, error) {
	imports := ast.Imports
	if isAstImportsInlined(ast) {
		imports = nil
	}
	ast = flattenNamespacedAstForALIR(ast)
	prog := &AlirProgram{
		Module:    ast.Module,
		Imports:   imports,
		Skill:     ast.Skill,
		Types:     ast.Types,
		Flows:     ast.Flows,
		Protocols: ast.Protocols,
		Worlds:    ast.Worlds,
	}

	for _, r := range ast.Rules {
		b := newUnitBuilder("rule", r.Name)
		b.u.Inputs = r.Inputs
		for _, req := range r.Requires {
			nid := b.lowerExpr(req.Expr)
			b.u.Requires = append(b.u.Requires, AlirClauseRef{NodeID: nid, Code: req.Code, Note: req.Note, Author: req.Author})
		}
		b.canonicalize()
		b.u.Digest = sha256.Sum256([]byte(formatALIRUnit(b.u)))
		prog.Units = append(prog.Units, b.u)
	}
	for _, tr := range ast.Transforms {
		b := newUnitBuilder("transform", tr.Name)
		b.u.Inputs = tr.Inputs
		b.u.Outputs = tr.Outputs
		for _, req := range tr.Requires {
			nid := b.lowerExpr(req.Expr)
			b.u.Requires = append(b.u.Requires, AlirClauseRef{NodeID: nid, Code: req.Code, Note: req.Note, Author: req.Author})
		}
		for _, em := range tr.Emits {
			nid := b.lowerExpr(em.Expr)
			b.u.Emits = append(b.u.Emits, AlirEmitRef{Field: em.Field, NodeID: nid})
		}
		for _, ens := range tr.Ensures {
			nid := b.lowerExpr(ens.Expr)
			b.u.Ensures = append(b.u.Ensures, AlirClauseRef{NodeID: nid, Code: ens.Code, Note: ens.Note, Author: ens.Author})
		}
		b.canonicalize()
		b.u.Digest = sha256.Sum256([]byte(formatALIRUnit(b.u)))
		prog.Units = append(prog.Units, b.u)
	}
	for _, m := range ast.Memories {
		b := newUnitBuilder("memory", m.Name)
		b.u.Epoch = m.Epoch
		b.u.ParentHash = m.ParentHash
		b.u.Evolution = m.Evolution
		b.u.Inputs = m.Inputs
		for _, inv := range m.Invariants {
			nid := b.lowerExpr(inv.Expr)
			b.u.Requires = append(b.u.Requires, AlirClauseRef{NodeID: nid, Code: inv.Code, Note: inv.Note, Author: inv.Author})
		}
		b.canonicalize()
		b.u.Digest = sha256.Sum256([]byte(formatALIRUnit(b.u)))
		prog.Units = append(prog.Units, b.u)
	}

	prog.Digest = sha256.Sum256([]byte(FormatALIR(prog)))
	return prog, nil
}

// ---------- Bracket-Free .alir Serialization ----------

func formatTypeRefFlat(ref TypeRef) string {
	return formatTypeRefFlatDepth(ref, 0)
}

func typeRefHasNestedRecordOrEp(ref TypeRef) bool {
	if ref.ExplicitEpistemic {
		return true
	}
	if !ref.IsNamed {
		switch ref.Spec.Kind {
		case TyRecord:
			return true
		case TyVec:
			if ref.Spec.Elem != nil {
				return typeRefHasNestedRecordOrEp(*ref.Spec.Elem)
			}
		}
	}
	return false
}

func formatTypeRefFlatDepth(ref TypeRef, depth int) string {
	var base string
	if ref.IsNamed {
		base = "ref:" + ref.Name
	} else {
		s := ref.Spec
		switch s.Kind {
		case TyInt:
			base = fmt.Sprintf("int:%d:%d", s.Min, s.Max)
		case TyDecimal:
			base = fmt.Sprintf("dec:%s:%s:%d", s.MinRaw, s.MaxRaw, s.Scale)
		case TyStr:
			base = fmt.Sprintf("str:%d:%d", s.Min, s.Max)
		case TyBool:
			base = "bool"
		case TyDate:
			base = "date"
		case TyOpinion:
			base = "opinion"
		case TyEnum:
			parts := make([]string, len(s.Values))
			for i, v := range s.Values {
				parts[i] = jsonQ(v)
			}
			base = "enum:" + strings.Join(parts, ",")
		case TyVec:
			elem := "bool"
			if s.Elem != nil {
				elem = formatTypeRefFlatDepth(*s.Elem, depth+1)
				if s.Elem.ExplicitEpistemic {
					elem = "{" + elem + "}"
				}
			}
			base = fmt.Sprintf("vec:%d:%d:%s", s.Min, s.Max, elem)
		case TyRecord:
			needBraces := depth > 0
			parts := make([]string, len(s.Fields))
			for i, f := range s.Fields {
				if typeRefHasNestedRecordOrEp(f.Type) {
					needBraces = true
				}
				parts[i] = f.Name + "=" + formatTypeRefFlatDepth(f.Type, depth+1)
			}
			if needBraces {
				base = "rec:{" + strings.Join(parts, ";") + "}"
			} else {
				base = "rec:" + strings.Join(parts, ";")
			}
		default:
			base = string(s.Kind)
		}
	}
	if ref.ExplicitEpistemic {
		return base + "@" + ref.Epistemic.String()
	}
	return base
}

func formatALIRUnit(u AlirUnit) string {
	var sb strings.Builder
	if u.Kind == "memory" {
		fmt.Fprintf(&sb, "UNIT memory %s epoch %d parent %s evo %s\n", u.Name, u.Epoch, jsonQ(u.ParentHash), u.Evolution)
	} else {
		fmt.Fprintf(&sb, "UNIT %s %s\n", u.Kind, u.Name)
	}
	for _, in := range u.Inputs {
		ep := ""
		if in.ExplicitEpistemic {
			ep = " ep " + in.Epistemic.String()
		}
		fmt.Fprintf(&sb, "  IN %s %s%s\n", in.Name, formatTypeRefFlat(in.Type), ep)
	}
	for _, out := range u.Outputs {
		ep := ""
		if out.ExplicitEpistemic {
			ep = " ep " + out.Epistemic.String()
		}
		fmt.Fprintf(&sb, "  OUT %s %s%s\n", out.Name, formatTypeRefFlat(out.Type), ep)
	}
	for id, n := range u.Nodes {
		switch n.Opcode {
		case OpInt:
			fmt.Fprintf(&sb, "  @%d int %d\n", id, u.IntPool[n.Arg0])
		case OpDec:
			fmt.Fprintf(&sb, "  @%d dec %s\n", id, u.StrPool[n.Arg0])
		case OpStr:
			fmt.Fprintf(&sb, "  @%d str %s\n", id, jsonQ(u.StrPool[n.Arg0]))
		case OpBool:
			val := "false"
			if n.Flags == 1 {
				val = "true"
			}
			fmt.Fprintf(&sb, "  @%d bool %s\n", id, val)
		case OpVar:
			fmt.Fprintf(&sb, "  @%d var %%%s\n", id, u.StrPool[n.Arg0])
		case OpGet, OpVecMapSum:
			fmt.Fprintf(&sb, "  @%d %s @%d %s\n", id, opToName[n.Opcode], n.Arg0, u.StrPool[n.Arg2])
		case OpVecLit:
			if n.Arg1 == 0 {
				fmt.Fprintf(&sb, "  @%d vec_lit %s\n", id, safeStrPool(u, n.Arg2))
			} else {
				capN := safeExtraCap(u, n.Arg0, n.Arg1)
				refs := make([]string, 0, capN)
				for i := uint32(0); i < n.Arg1; i++ {
					ref, ok := safeExtraArg(u, n.Arg0+i)
					if !ok {
						break
					}
					refs = append(refs, fmt.Sprintf("@%d", ref))
				}
				fmt.Fprintf(&sb, "  @%d vec_lit %s %s\n", id, safeStrPool(u, n.Arg2), strings.Join(refs, " "))
			}
		case OpForallVec, OpExistsVec, OpLet:
			fmt.Fprintf(&sb, "  @%d %s %s @%d @%d\n", id, opToName[n.Opcode], u.StrPool[n.Arg2], n.Arg0, n.Arg1)
		case OpScaleMul:
			fmt.Fprintf(&sb, "  @%d scale_mul @%d @%d @%d %s\n", id, n.Arg0, n.Arg1, n.Arg2, flagToRoundMode(n.Flags))
		case OpRecordLit:
			var pairs []string
			for i := uint32(0); i < n.Arg1; i++ {
				fn := u.StrPool[u.ExtraArgs[n.Arg0+i*2]]
				vid := u.ExtraArgs[n.Arg0+i*2+1]
				pairs = append(pairs, fmt.Sprintf("%s=@%d", fn, vid))
			}
			fmt.Fprintf(&sb, "  @%d record_lit %s %s\n", id, u.StrPool[n.Arg2], strings.Join(pairs, " "))
		case OpAnd, OpOr, OpIn, OpOpinion, OpPromoteQuorum:
			var refs []string
			for i := uint32(0); i < n.Arg1; i++ {
				refs = append(refs, fmt.Sprintf("@%d", u.ExtraArgs[n.Arg0+i]))
			}
			fmt.Fprintf(&sb, "  @%d %s %s\n", id, opToName[n.Opcode], strings.Join(refs, " "))
		case OpLen, OpNot, OpDate, OpTrim, OpUpper, OpLower, OpAbs, OpBelief, OpDisbelief, OpUncertainty, OpExpectedProb, OpVecSum:
			fmt.Fprintf(&sb, "  @%d %s @%d\n", id, opToName[n.Opcode], n.Arg0)
		case OpIf:
			fmt.Fprintf(&sb, "  @%d if @%d @%d @%d\n", id, n.Arg0, n.Arg1, n.Arg2)
		default:
			fmt.Fprintf(&sb, "  @%d %s @%d @%d\n", id, opToName[n.Opcode], n.Arg0, n.Arg1)
		}
	}
	reqKw := "REQ"
	if u.Kind == "memory" {
		reqKw = "INV"
	}
	for _, r := range u.Requires {
		extra := ""
		if r.Note != "" {
			extra += " NOTE " + jsonQ(r.Note)
		}
		if r.Author != "" {
			extra += " AUTHOR " + jsonQ(r.Author)
		}
		fmt.Fprintf(&sb, "  %s @%d %s%s\n", reqKw, r.NodeID, jsonQ(r.Code), extra)
	}
	for _, em := range u.Emits {
		fmt.Fprintf(&sb, "  EMIT %s @%d\n", em.Field, em.NodeID)
	}
	for _, ens := range u.Ensures {
		fmt.Fprintf(&sb, "  ENS @%d %s\n", ens.NodeID, jsonQ(ens.Code))
	}
	sb.WriteString("ENDUNIT\n")
	return sb.String()
}

func formatProtoNodesALIR(sb *strings.Builder, nodes []ProtoNode, indent string) {
	for _, n := range nodes {
		switch n.Kind {
		case "step":
			req := ""
			if len(n.RequiresRules) > 0 {
				req = " REQ_R " + strings.Join(n.RequiresRules, ",")
			}
			fmt.Fprintf(sb, "%sSTEP %s %s %s %s %s%s\n", indent, n.ID, n.From, n.To, n.MsgName, formatTypeRefFlat(n.PayloadType), req)
		case "choice":
			fmt.Fprintf(sb, "%sCHOICE %s\n", indent, n.AtRole)
			for _, br := range n.Branches {
				fmt.Fprintf(sb, "%s  BRANCH %s\n", indent, br.Name)
				formatProtoNodesALIR(sb, br.Nodes, indent+"    ")
				fmt.Fprintf(sb, "%s  ENDBRANCH\n", indent)
			}
			fmt.Fprintf(sb, "%sENDCHOICE\n", indent)
		case "loop_to":
			fmt.Fprintf(sb, "%sLOOP %s %s\n", indent, n.LoopTarget, strings.Join(n.UsesBudgets, ","))
		}
	}
}

// FormatALIR emits the bracket-free, fixed-arity linear topological SSA text representation (.alir).
func FormatALIR(p *AlirProgram) string {
	var sb strings.Builder
	sb.WriteString("ALIR 1.0\n")
	if p.Module != "" {
		fmt.Fprintf(&sb, "MODULE %s\n", jsonQ(p.Module))
	}
	for _, imp := range p.Imports {
		if imp.PinSHA256 != "" {
			fmt.Fprintf(&sb, "IMPORT %s SHA256 %s\n", jsonQ(imp.Path), jsonQ(imp.PinSHA256))
		} else {
			fmt.Fprintf(&sb, "IMPORT %s\n", jsonQ(imp.Path))
		}
	}
	if p.Skill != nil {
		fmt.Fprintf(&sb, "SKILL %s %s\n", jsonQ(p.Skill.Name), jsonQ(p.Skill.When))
	}
	for _, td := range p.Types {
		fmt.Fprintf(&sb, "TYPE %s %s\n", td.Name, formatTypeRefFlat(td.Ref))
	}
	for _, u := range p.Units {
		sb.WriteString(formatALIRUnit(u))
	}
	for _, fl := range p.Flows {
		fmt.Fprintf(&sb, "FLOW %s\n", fl.Name)
		fmt.Fprintf(&sb, "  STATES %s\n", strings.Join(fl.States, " "))
		fmt.Fprintf(&sb, "  START %s\n", fl.Start)
		fmt.Fprintf(&sb, "  ENDS %s\n", strings.Join(fl.Ends, " "))
		if len(fl.Effects) > 0 {
			fmt.Fprintf(&sb, "  EFFECTS %s\n", strings.Join(fl.Effects, " "))
		}
		if len(fl.Gates) > 0 {
			gs := make([]string, len(fl.Gates))
			for i, g := range fl.Gates {
				pr := fl.GatePrincipals[g]
				if pr == "" {
					pr = "any"
				}
				gs[i] = g + ":" + pr
			}
			fmt.Fprintf(&sb, "  GATES %s\n", strings.Join(gs, " "))
		}
		for _, b := range fl.Budgets {
			fmt.Fprintf(&sb, "  BUDGET %s %d\n", b.Name, b.Limit)
		}
		for _, rg := range fl.RequireGates {
			fmt.Fprintf(&sb, "  REQ_GATE %s %s\n", rg.Effect, rg.Gate)
		}
		for _, rr := range fl.RequireRules {
			fmt.Fprintf(&sb, "  REQ_RULE %s %s\n", rr.Effect, rr.Rule)
		}
		for _, e := range fl.Edges {
			fmt.Fprintf(&sb, "  EDGE %s %s %s", e.From, e.To, jsonQ(e.Action))
			if len(e.Passes) > 0 {
				sb.WriteString(" PASS " + strings.Join(e.Passes, ","))
			}
			if len(e.ClearsGates) > 0 {
				sb.WriteString(" CLEAR_G " + strings.Join(e.ClearsGates, ","))
			}
			if len(e.ClearsRules) > 0 {
				sb.WriteString(" CLEAR_R " + strings.Join(e.ClearsRules, ","))
			}
			if len(e.RequiresRules) > 0 {
				sb.WriteString(" REQ_R " + strings.Join(e.RequiresRules, ","))
			}
			if len(e.Effects) > 0 {
				sb.WriteString(" EFF " + strings.Join(e.Effects, ","))
			}
			if len(e.UsesBudgets) > 0 {
				sb.WriteString(" BUD " + strings.Join(e.UsesBudgets, ","))
			}
			if e.MaxLoops != nil {
				fmt.Fprintf(&sb, " MAX %d", *e.MaxLoops)
			}
			sb.WriteByte('\n')
		}
		sb.WriteString("ENDFLOW\n")
	}
	for _, pr := range p.Protocols {
		fmt.Fprintf(&sb, "PROTO %s\n", pr.Name)
		fmt.Fprintf(&sb, "  ROLES %s\n", strings.Join(pr.Roles, " "))
		for _, b := range pr.Budgets {
			fmt.Fprintf(&sb, "  BUDGET %s %d\n", b.Name, b.Limit)
		}
		if pr.DeadlineMs > 0 {
			fmt.Fprintf(&sb, "  DEADLINE %d\n", pr.DeadlineMs)
		}
		formatProtoNodesALIR(&sb, pr.Nodes, "  ")
		sb.WriteString("ENDPROTO\n")
	}
	for _, w := range p.Worlds {
		if raw, err := json.Marshal(w); err == nil {
			fmt.Fprintf(&sb, "WORLD_JSON %s\n", jsonQ(string(raw)))
		}
	}
	return sb.String()
}

// ---------- .alir Parsing and Lossless Projection Back to .alang ----------

func splitALIRFields(line string) []string {
	var fields []string
	i := 0
	for i < len(line) {
		for i < len(line) && (line[i] == ' ' || line[i] == '\t') {
			i++
		}
		if i >= len(line) {
			break
		}
		start := i
		inStr := false
		for i < len(line) {
			c := line[i]
			if c == '"' {
				inStr = !inStr
				i++
				continue
			}
			if inStr && c == '\\' && i+1 < len(line) {
				i += 2
				continue
			}
			if !inStr && (c == ' ' || c == '\t') {
				break
			}
			i++
		}
		fields = append(fields, line[start:i])
	}
	return fields
}

func unquoteALIR(s string) string {
	if len(s) >= 2 && s[0] == '"' && s[len(s)-1] == '"' {
		u, err := strconv.Unquote(s)
		if err == nil {
			return u
		}
		return s[1 : len(s)-1]
	}
	return s
}

func splitTopDelim(s string, delim byte) []string {
	var parts []string
	start := 0
	inStr := false
	braceDepth := 0
	for i := 0; i < len(s); i++ {
		c := s[i]
		if c == '"' {
			inStr = !inStr
		} else if inStr && c == '\\' {
			i++
		} else if !inStr {
			if c == '{' {
				braceDepth++
			} else if c == '}' && braceDepth > 0 {
				braceDepth--
			} else if braceDepth == 0 && c == delim {
				parts = append(parts, s[start:i])
				start = i + 1
			}
		}
	}
	parts = append(parts, s[start:])
	return parts
}

func stripOuterEpistemic(s string) (string, EpistemicLevel, bool) {
	inStr := false
	braceDepth := 0
	lastAt := -1
	for i := 0; i < len(s); i++ {
		c := s[i]
		if c == '"' {
			inStr = !inStr
		} else if inStr && c == '\\' {
			i++
		} else if !inStr {
			if c == '{' {
				braceDepth++
			} else if c == '}' && braceDepth > 0 {
				braceDepth--
			} else if braceDepth == 0 && c == '@' {
				lastAt = i
			}
		}
	}
	if lastAt > 0 {
		if parsed, ok := ParseEpistemicLevel(s[lastAt+1:]); ok {
			return s[:lastAt], parsed, true
		}
	}
	return s, EpGrounded, false
}

func isWrappedByMatchingBraces(s string) bool {
	if len(s) < 2 || s[0] != '{' || s[len(s)-1] != '}' {
		return false
	}
	inStr := false
	depth := 0
	for i := 0; i < len(s); i++ {
		c := s[i]
		if c == '"' {
			inStr = !inStr
		} else if inStr && c == '\\' {
			i++
		} else if !inStr {
			if c == '{' {
				depth++
			} else if c == '}' {
				depth--
				if depth == 0 && i < len(s)-1 {
					return false
				}
				if depth < 0 {
					return false
				}
			}
		}
	}
	return !inStr && depth == 0
}

const maxALIRTypeDepth = 64

func parseTypeRefFlat(s string, sp Span) TypeRef {
	ref, _ := parseTypeRefFlatChecked(s, sp, 0)
	return ref
}

func parseTypeRefFlatChecked(s string, sp Span, depth int) (TypeRef, *Diagnostic) {
	mkErr := func(msg string) (TypeRef, *Diagnostic) {
		d := makeDiag("E_SYNTAX", "alir", sp, msg, "", "error", nil)
		return TypeRef{Spec: TypeSpec{Kind: TyBool}, Epistemic: EpGrounded, Span: sp}, &d
	}
	if depth > maxALIRTypeDepth {
		return mkErr("ALIR type nesting depth exceeded limit (64 levels)")
	}
	if s == "" {
		return mkErr("ALIR type cannot be empty")
	}
	s, ep, explicitEp := stripOuterEpistemic(s)
	if s == "" {
		return mkErr("ALIR type missing body")
	}
	if strings.HasPrefix(s, "ref:") {
		name := s[4:]
		if name == "" {
			return mkErr("ALIR ref: type missing name")
		}
		return TypeRef{IsNamed: true, Name: name, Epistemic: ep, ExplicitEpistemic: explicitEp, Span: sp}, nil
	}
	if s == "bool" {
		return TypeRef{Spec: TypeSpec{Kind: TyBool}, Epistemic: ep, ExplicitEpistemic: explicitEp, Span: sp}, nil
	}
	if s == "date" {
		return TypeRef{Spec: TypeSpec{Kind: TyDate}, Epistemic: ep, ExplicitEpistemic: explicitEp, Span: sp}, nil
	}
	if s == "opinion" {
		return TypeRef{Spec: TypeSpec{Kind: TyOpinion}, Epistemic: ep, ExplicitEpistemic: explicitEp, Span: sp}, nil
	}
	if strings.HasPrefix(s, "int:") {
		p := strings.Split(s[4:], ":")
		if len(p) != 2 {
			return mkErr("invalid ALIR int type (expected int:<min>:<max>): " + s)
		}
		mn, err1 := strconv.ParseInt(p[0], 10, 64)
		mx, err2 := strconv.ParseInt(p[1], 10, 64)
		if err1 != nil || err2 != nil {
			return mkErr("invalid ALIR int bound integer: " + s)
		}
		return TypeRef{Spec: TypeSpec{Kind: TyInt, Min: mn, Max: mx}, Epistemic: ep, ExplicitEpistemic: explicitEp, Span: sp}, nil
	}
	if strings.HasPrefix(s, "str:") {
		p := strings.Split(s[4:], ":")
		if len(p) != 2 {
			return mkErr("invalid ALIR str type (expected str:<min>:<max>): " + s)
		}
		mn, err1 := strconv.ParseInt(p[0], 10, 64)
		mx, err2 := strconv.ParseInt(p[1], 10, 64)
		if err1 != nil || err2 != nil {
			return mkErr("invalid ALIR str length integer: " + s)
		}
		return TypeRef{Spec: TypeSpec{Kind: TyStr, Min: mn, Max: mx}, Epistemic: ep, ExplicitEpistemic: explicitEp, Span: sp}, nil
	}
	if strings.HasPrefix(s, "dec:") {
		p := strings.Split(s[4:], ":")
		if len(p) != 3 || p[0] == "" || p[1] == "" {
			return mkErr("invalid ALIR dec type (expected dec:<min>:<max>:<scale>): " + s)
		}
		sc, err := strconv.Atoi(p[2])
		if err != nil || sc < 0 || sc > 18 {
			return mkErr("invalid ALIR dec scale: " + s)
		}
		return TypeRef{Spec: TypeSpec{Kind: TyDecimal, MinRaw: p[0], MaxRaw: p[1], Scale: sc}, Epistemic: ep, ExplicitEpistemic: explicitEp, Span: sp}, nil
	}
	if strings.HasPrefix(s, "enum:") {
		body := s[5:]
		if body == "" {
			return mkErr("invalid ALIR enum type (missing members): " + s)
		}
		rawVals := splitTopDelim(body, ',')
		vals := make([]string, len(rawVals))
		for i, rv := range rawVals {
			vals[i] = unquoteALIR(rv)
		}
		return TypeRef{Spec: TypeSpec{Kind: TyEnum, Values: vals}, Epistemic: ep, ExplicitEpistemic: explicitEp, Span: sp}, nil
	}
	if strings.HasPrefix(s, "vec:") {
		rest := s[4:]
		c1 := strings.IndexByte(rest, ':')
		if c1 <= 0 || c1+1 >= len(rest) {
			return mkErr("invalid ALIR vec type (expected vec:<min>:<max>:<elem>): " + s)
		}
		c2Rel := strings.IndexByte(rest[c1+1:], ':')
		if c2Rel <= 0 {
			return mkErr("invalid ALIR vec type (missing element type): " + s)
		}
		c2 := c1 + 1 + c2Rel
		mn, err1 := strconv.ParseInt(rest[:c1], 10, 64)
		mx, err2 := strconv.ParseInt(rest[c1+1:c2], 10, 64)
		if err1 != nil || err2 != nil {
			return mkErr("invalid ALIR vec length integer: " + s)
		}
		elemRaw := rest[c2+1:]
		if elemRaw == "" {
			return mkErr("empty ALIR vec element type: " + s)
		}
		if strings.HasPrefix(elemRaw, "{") {
			if !isWrappedByMatchingBraces(elemRaw) {
				return mkErr("unbalanced braces in ALIR vec element: " + s)
			}
			elemRaw = elemRaw[1 : len(elemRaw)-1]
		}
		elem, elemDiag := parseTypeRefFlatChecked(elemRaw, sp, depth+1)
		if elemDiag != nil {
			return TypeRef{Spec: TypeSpec{Kind: TyVec, Min: mn, Max: mx, Elem: &elem}, Epistemic: ep, ExplicitEpistemic: explicitEp, Span: sp}, elemDiag
		}
		return TypeRef{Spec: TypeSpec{Kind: TyVec, Min: mn, Max: mx, Elem: &elem}, Epistemic: ep, ExplicitEpistemic: explicitEp, Span: sp}, nil
	}
	if strings.HasPrefix(s, "rec:") {
		body := s[4:]
		if body == "" {
			return mkErr("invalid ALIR rec type (missing fields): " + s)
		}
		if strings.HasPrefix(body, "{") {
			if !isWrappedByMatchingBraces(body) {
				return mkErr("unbalanced braces in ALIR rec: " + s)
			}
			body = body[1 : len(body)-1]
			if body == "" {
				return mkErr("invalid ALIR rec type (no fields inside braces): " + s)
			}
		}
		parts := splitTopDelim(body, ';')
		fields := make([]RecordFieldSpec, 0, len(parts))
		for _, p := range parts {
			fn, ft, ok := strings.Cut(p, "=")
			if !ok || fn == "" || ft == "" {
				return mkErr("invalid ALIR rec field definition (expected <name>=<type>): " + p)
			}
			fRef, fDiag := parseTypeRefFlatChecked(ft, sp, depth+1)
			if fDiag != nil {
				return TypeRef{Spec: TypeSpec{Kind: TyRecord, Fields: fields}, Epistemic: ep, ExplicitEpistemic: explicitEp, Span: sp}, fDiag
			}
			fields = append(fields, RecordFieldSpec{Name: fn, Type: fRef, Span: sp})
		}
		return TypeRef{Spec: TypeSpec{Kind: TyRecord, Fields: fields}, Epistemic: ep, ExplicitEpistemic: explicitEp, Span: sp}, nil
	}
	return TypeRef{IsNamed: true, Name: s, Epistemic: ep, ExplicitEpistemic: explicitEp, Span: sp}, nil
}

func alirNodeToExpr(u AlirUnit, id uint32) *Expr {
	return alirNodeToExprDepth(u, id, 0, map[uint32]bool{})
}

func safeStrPool(u AlirUnit, idx uint32) string {
	if int(idx) < 0 || int(idx) >= len(u.StrPool) {
		return ""
	}
	return u.StrPool[idx]
}

func safeIntPool(u AlirUnit, idx uint32) int64 {
	if int(idx) < 0 || int(idx) >= len(u.IntPool) {
		return 0
	}
	return u.IntPool[idx]
}

func safeExtraArg(u AlirUnit, idx uint32) (uint32, bool) {
	if int(idx) < 0 || int(idx) >= len(u.ExtraArgs) {
		return 0, false
	}
	return u.ExtraArgs[idx], true
}

func safeExtraCap(u AlirUnit, start, count uint32) int {
	if uint64(start) >= uint64(len(u.ExtraArgs)) {
		return 0
	}
	avail := uint64(len(u.ExtraArgs)) - uint64(start)
	c := uint64(count)
	if c > avail {
		c = avail
	}
	if c > 65536 {
		c = 65536
	}
	return int(c)
}

func alirNodeToExprDepth(u AlirUnit, id uint32, depth int, visiting map[uint32]bool) *Expr {
	if depth > 512 || visiting[id] || int(id) >= len(u.Nodes) {
		return &Expr{Kind: ExprBool, Bool: false}
	}
	visiting[id] = true
	defer delete(visiting, id)

	n := u.Nodes[id]
	switch n.Opcode {
	case OpInt:
		return &Expr{Kind: ExprInt, Int: safeIntPool(u, n.Arg0)}
	case OpDec:
		return &Expr{Kind: ExprDec, Str: safeStrPool(u, n.Arg0)}
	case OpStr:
		return &Expr{Kind: ExprStr, Str: safeStrPool(u, n.Arg0)}
	case OpBool:
		return &Expr{Kind: ExprBool, Bool: n.Flags == 1}
	case OpVar:
		return &Expr{Kind: ExprVar, Name: safeStrPool(u, n.Arg0)}
	case OpGet, OpVecMapSum:
		return &Expr{Kind: ExprCall, Op: alirOpToSexpr[n.Opcode], Name: safeStrPool(u, n.Arg2), Args: []*Expr{alirNodeToExprDepth(u, n.Arg0, depth+1, visiting)}}
	case OpVecLit:
		elemRef := parseTypeRefFlat(safeStrPool(u, n.Arg2), Span{})
		args := make([]*Expr, 0, safeExtraCap(u, n.Arg0, n.Arg1))
		for i := uint32(0); i < n.Arg1; i++ {
			ref, ok := safeExtraArg(u, n.Arg0+i)
			if !ok {
				break
			}
			args = append(args, alirNodeToExprDepth(u, ref, depth+1, visiting))
		}
		return &Expr{Kind: ExprCall, Op: "vec_lit", VecElemRef: &elemRef, Args: args}
	case OpForallVec, OpExistsVec, OpLet:
		return &Expr{Kind: ExprCall, Op: alirOpToSexpr[n.Opcode], Name: safeStrPool(u, n.Arg2), Args: []*Expr{alirNodeToExprDepth(u, n.Arg0, depth+1, visiting), alirNodeToExprDepth(u, n.Arg1, depth+1, visiting)}}
	case OpScaleMul:
		return &Expr{Kind: ExprCall, Op: "scale_mul", RoundMode: flagToRoundMode(n.Flags), Args: []*Expr{
			alirNodeToExprDepth(u, n.Arg0, depth+1, visiting), alirNodeToExprDepth(u, n.Arg1, depth+1, visiting), alirNodeToExprDepth(u, n.Arg2, depth+1, visiting),
		}}
	case OpRecordLit:
		var fnames []string
		var args []*Expr
		for i := uint32(0); i < n.Arg1; i++ {
			fnIdx, ok1 := safeExtraArg(u, n.Arg0+i*2)
			valIdx, ok2 := safeExtraArg(u, n.Arg0+i*2+1)
			if !ok1 || !ok2 {
				break
			}
			fnames = append(fnames, safeStrPool(u, fnIdx))
			args = append(args, alirNodeToExprDepth(u, valIdx, depth+1, visiting))
		}
		return &Expr{Kind: ExprCall, Op: "record_lit", Name: safeStrPool(u, n.Arg2), FieldNames: fnames, Args: args}
	case OpAnd, OpOr, OpIn, OpOpinion, OpPromoteQuorum:
		args := make([]*Expr, 0, safeExtraCap(u, n.Arg0, n.Arg1))
		for i := uint32(0); i < n.Arg1; i++ {
			ref, ok := safeExtraArg(u, n.Arg0+i)
			if !ok {
				break
			}
			args = append(args, alirNodeToExprDepth(u, ref, depth+1, visiting))
		}
		return &Expr{Kind: ExprCall, Op: alirOpToSexpr[n.Opcode], Args: args}
	case OpLen, OpNot, OpDate, OpTrim, OpUpper, OpLower, OpAbs, OpBelief, OpDisbelief, OpUncertainty, OpExpectedProb, OpVecSum:
		return &Expr{Kind: ExprCall, Op: alirOpToSexpr[n.Opcode], Args: []*Expr{alirNodeToExprDepth(u, n.Arg0, depth+1, visiting)}}
	case OpIf:
		return &Expr{Kind: ExprCall, Op: "if", Args: []*Expr{alirNodeToExprDepth(u, n.Arg0, depth+1, visiting), alirNodeToExprDepth(u, n.Arg1, depth+1, visiting), alirNodeToExprDepth(u, n.Arg2, depth+1, visiting)}}
	default:
		return &Expr{Kind: ExprCall, Op: alirOpToSexpr[n.Opcode], Args: []*Expr{alirNodeToExprDepth(u, n.Arg0, depth+1, visiting), alirNodeToExprDepth(u, n.Arg1, depth+1, visiting)}}
	}
}

// AlirToAst losslessly reconstructs a ProgramAst from an AlirProgram.
func AlirToAst(p *AlirProgram) ProgramAst {
	ast := ProgramAst{
		Module:    p.Module,
		Imports:   p.Imports,
		Skill:     p.Skill,
		Types:     p.Types,
		Flows:     p.Flows,
		Protocols: p.Protocols,
	}
	for _, u := range p.Units {
		switch u.Kind {
		case "rule":
			r := RuleDecl{Name: u.Name, Inputs: u.Inputs}
			for _, c := range u.Requires {
				r.Requires = append(r.Requires, RequireClause{Expr: alirNodeToExpr(u, c.NodeID), Code: c.Code, Note: c.Note, Author: c.Author})
			}
			ast.Rules = append(ast.Rules, r)
		case "transform":
			tr := TransformDecl{Name: u.Name, Inputs: u.Inputs, Outputs: u.Outputs}
			for _, c := range u.Requires {
				tr.Requires = append(tr.Requires, RequireClause{Expr: alirNodeToExpr(u, c.NodeID), Code: c.Code, Note: c.Note, Author: c.Author})
			}
			for _, em := range u.Emits {
				tr.Emits = append(tr.Emits, EmitClause{Field: em.Field, Expr: alirNodeToExpr(u, em.NodeID)})
			}
			for _, c := range u.Ensures {
				tr.Ensures = append(tr.Ensures, RequireClause{Expr: alirNodeToExpr(u, c.NodeID), Code: c.Code, Note: c.Note, Author: c.Author})
			}
			ast.Transforms = append(ast.Transforms, tr)
		case "memory":
			m := MemoryDecl{Name: u.Name, Epoch: u.Epoch, ParentHash: u.ParentHash, Evolution: u.Evolution, Inputs: u.Inputs}
			for _, c := range u.Requires {
				m.Invariants = append(m.Invariants, RequireClause{Expr: alirNodeToExpr(u, c.NodeID), Code: c.Code, Note: c.Note, Author: c.Author})
			}
			ast.Memories = append(ast.Memories, m)
		}
	}
	ast.Worlds = p.Worlds
	return ast
}

// IsALIRSource checks whether source text is in bracket-free .alir format.
func IsALIRSource(src string) bool {
	s := strings.TrimSpace(strings.TrimPrefix(src, "\uFEFF"))
	return strings.HasPrefix(s, "ALIR ")
}

// ParseALIR parses bracket-free .alir text back into a complete ProgramAst and AlirProgram.
// Every line must be parsed completely; typos, skipped IDs, extra or missing fields always report E_SYNTAX and are never skipped or defaulted, so rules never silently change.
func ParseALIR(text string) (ProgramAst, *AlirProgram, []Diagnostic) {
	var diags []Diagnostic
	prog := &AlirProgram{}
	lines := strings.Split(strings.ReplaceAll(strings.TrimPrefix(text, "\uFEFF"), "\r\n", "\n"), "\n")

	parseRefID := func(tok string, sp Span) uint32 {
		if !strings.HasPrefix(tok, "@") {
			diags = append(diags, makeDiag("E_SYNTAX", "alir", sp, "expected SSA reference @<id>, got "+tok, "", "error", nil))
			return 0
		}
		v, err := strconv.ParseUint(tok[1:], 10, 32)
		if err != nil {
			diags = append(diags, makeDiag("E_SYNTAX", "alir", sp, "invalid SSA ID "+tok, "", "error", nil))
			return 0
		}
		return uint32(v)
	}

	parseIntField := func(tok, what string, sp Span) int64 {
		v, err := strconv.ParseInt(tok, 10, 64)
		if err != nil {
			diags = append(diags, makeDiag("E_SYNTAX", "alir", sp, what+" must be an integer, got "+tok, "", "error", nil))
		}
		return v
	}
	unknownLine := func(unit string, sp Span, line string) {
		diags = append(diags, makeDiag("E_SYNTAX", unit, sp, "unrecognized line: "+line, "check keyword spelling, field count, and enclosing block", "error", nil))
	}

	type protoBranchFrame struct {
		name  string
		span  Span
		nodes []ProtoNode
	}
	type protoChoiceFrame struct {
		node              ProtoNode
		parentBranchDepth int
	}
	var curUnit *unitBuilder
	var curFlow *FlowDecl
	var curProto *ProtocolDecl
	// Clauses may appear before nodes, so defer checking whether referenced IDs exist until ENDUNIT.
	type clauseRef struct {
		id   uint32
		span Span
	}
	var clauseRefs []clauseRef
	unitDiagStart, misnumbered := 0, false
	parseClauseRef := func(tok string, sp Span) uint32 {
		id := parseRefID(tok, sp)
		clauseRefs = append(clauseRefs, clauseRef{id, sp})
		return id
	}
	var protoRootNodes []ProtoNode
	var branchStack []protoBranchFrame
	var choiceStack []protoChoiceFrame

	reportUnclosed := func(sp Span) {
		name, end := "", ""
		switch {
		case curUnit != nil:
			name, end = curUnit.u.Name, "ENDUNIT"
		case curFlow != nil:
			name, end = curFlow.Name, "ENDFLOW"
		case curProto != nil:
			name, end = curProto.Name, "ENDPROTO"
		default:
			return
		}
		diags = append(diags, makeDiag("E_SYNTAX", name, sp, "ALIR block "+name+" is missing "+end, "add "+end+" at the end of the block", "error", nil))
		curUnit, curFlow, curProto = nil, nil, nil
	}

	appendProtoNode := func(n ProtoNode) {
		if len(branchStack) > 0 {
			top := &branchStack[len(branchStack)-1]
			top.nodes = append(top.nodes, n)
		} else {
			protoRootNodes = append(protoRootNodes, n)
		}
	}

	for li, rawLine := range lines {
		sp := Span{Line: li + 1, Col: 1}
		line := strings.TrimSpace(rawLine)
		if line == "" || strings.HasPrefix(line, "#") || strings.HasPrefix(line, ";") {
			continue
		}
		f := splitALIRFields(line)
		if len(f) == 0 {
			continue
		}
		kw := f[0]
		if kw == "UNIT" || kw == "FLOW" || kw == "PROTO" {
			reportUnclosed(sp)
		}
		switch {
		case kw == "ALIR":
			continue
		case kw == "MODULE" && len(f) == 2:
			prog.Module = unquoteALIR(f[1])
		case kw == "IMPORT" && (len(f) == 2 || len(f) == 4 && f[2] == "SHA256"):
			imp := ImportDecl{Path: unquoteALIR(f[1]), Span: sp}
			if len(f) == 4 {
				imp.PinSHA256 = strings.ToLower(unquoteALIR(f[3]))
			}
			prog.Imports = append(prog.Imports, imp)
		case kw == "SKILL" && len(f) == 3:
			prog.Skill = &SkillDecl{Name: unquoteALIR(f[1]), When: unquoteALIR(f[2]), Span: sp}
		case kw == "TYPE" && len(f) == 3:
			tRef, tDiag := parseTypeRefFlatChecked(f[2], sp, 0)
			if tDiag != nil {
				diags = append(diags, *tDiag)
			}
			prog.Types = append(prog.Types, TypeDecl{Name: f[1], Ref: tRef, Span: sp})
		case kw == "WORLD_JSON" && len(f) == 2:
			var w WorldDecl
			if err := json.Unmarshal([]byte(unquoteALIR(f[1])), &w); err != nil {
				diags = append(diags, makeDiag("E_SYNTAX", "alir", sp, "invalid WORLD_JSON: "+err.Error(), "", "error", nil))
			} else {
				prog.Worlds = append(prog.Worlds, w)
			}
		case kw == "UNIT" && len(f) >= 3:
			curUnit = newUnitBuilder(f[1], f[2])
			clauseRefs = nil
			unitDiagStart, misnumbered = len(diags), false
			if f[1] != "rule" && f[1] != "transform" && f[1] != "memory" || f[1] != "memory" && len(f) != 3 || len(f)%2 == 0 {
				unknownLine(f[2], sp, line)
			}
			if f[1] == "memory" {
				curUnit.u.Evolution = "tighten"
				curUnit.u.ParentHash = "genesis"
				for j := 3; j+1 < len(f); j += 2 {
					switch f[j] {
					case "epoch":
						curUnit.u.Epoch = parseIntField(f[j+1], "epoch", sp)
					case "parent":
						curUnit.u.ParentHash = unquoteALIR(f[j+1])
					case "evo":
						curUnit.u.Evolution = f[j+1]
					default:
						unknownLine(f[2], sp, line)
					}
				}
			}
		case kw == "ENDUNIT" && curUnit != nil:
			for _, c := range clauseRefs {
				if !misnumbered && c.id >= uint32(len(curUnit.u.Nodes)) {
					diags = append(diags, makeDiag("E_SYNTAX", curUnit.u.Name, c.span, fmt.Sprintf("referenced non-existent node @%d (unit has only %d nodes, starting from @0)", c.id, len(curUnit.u.Nodes)), "change to a defined node ID", "error", nil))
				}
			}
			// Do not pass partially parsed units to downstream checks to avoid misleading cascading errors.
			if !HasError(diags[unitDiagStart:]) {
				curUnit.u.Digest = sha256.Sum256([]byte(formatALIRUnit(curUnit.u)))
				prog.Units = append(prog.Units, curUnit.u)
			}
			curUnit = nil
		case curUnit != nil && curUnit.u.Kind != "transform" && (kw == "OUT" || kw == "EMIT" || kw == "ENS"):
			diags = append(diags, makeDiag("E_SYNTAX", curUnit.u.Name, sp, kw+" is only valid in transform", "use REQ for rules and INV for memories", "error", nil))
		case curUnit != nil && (kw == "IN" || kw == "OUT") && len(f) >= 3:
			ref, tDiag := parseTypeRefFlatChecked(f[2], sp, 0)
			if tDiag != nil {
				diags = append(diags, *tDiag)
			}
			decl := InputDecl{Name: f[1], Type: ref, Epistemic: ref.Epistemic, ExplicitEpistemic: ref.ExplicitEpistemic, Span: sp}
			if len(f) != 3 {
				ep, ok := ParseEpistemicLevel(f[len(f)-1])
				if len(f) != 5 || f[3] != "ep" || !ok {
					unknownLine(curUnit.u.Name, sp, line)
				} else {
					decl.Epistemic = ep
					decl.ExplicitEpistemic = true
					decl.Type.Epistemic = ep
					decl.Type.ExplicitEpistemic = true
				}
			}
			if kw == "IN" {
				curUnit.u.Inputs = append(curUnit.u.Inputs, decl)
			} else {
				curUnit.u.Outputs = append(curUnit.u.Outputs, decl)
			}
		case curUnit != nil && strings.HasPrefix(kw, "@") && len(f) >= 2:
			op, okOp := nameToOp[f[1]]
			if !okOp {
				diags = append(diags, makeDiag("E_SYNTAX", curUnit.u.Name, sp, "unknown ALIR opcode "+f[1], "", "error", nil))
				curUnit.u.Nodes = append(curUnit.u.Nodes, AlirNode{Opcode: OpBool}) // Reserve slot to avoid cascading errors on subsequent lines
				continue
			}
			id := uint32(len(curUnit.u.Nodes))
			if !misnumbered && kw != fmt.Sprintf("@%d", id) {
				misnumbered = true // Subsequent IDs will also be shifted; report only the first
				diags = append(diags, makeDiag("E_SYNTAX", curUnit.u.Name, sp, fmt.Sprintf("expected node ID @%d, got %s", id, kw), "node IDs must increment sequentially from @0 without gaps, duplicates, or reordering; update all references when renumbering", "error", nil))
			}
			if want, variadic := alirFieldCount(op); len(f) != want && !(variadic && len(f) > want) {
				diags = append(diags, makeDiag("E_SYNTAX", curUnit.u.Name, sp, fmt.Sprintf("ALIR %s requires %d argument(s), got %d", f[1], want-2, len(f)-2), "each line performs one step; split into multiple lines for more values", "error", nil))
				curUnit.u.Nodes = append(curUnit.u.Nodes, AlirNode{Opcode: OpBool})
				continue
			}
			parseNodeRef := func(tok string, sp Span) uint32 {
				ref := parseRefID(tok, sp)
				if !misnumbered && ref >= id && strings.HasPrefix(tok, "@") {
					diags = append(diags, makeDiag("E_SYNTAX", curUnit.u.Name, sp, fmt.Sprintf("@%d references %s, but only earlier defined IDs may be referenced", id, tok), "define before referencing", "error", nil))
				}
				return ref
			}
			var node AlirNode
			node.Opcode = op
			switch op {
			case OpInt:
				node.Arg0 = curUnit.internInt(parseIntField(f[2], "ALIR int", sp))
			case OpDec:
				node.Arg0 = curUnit.internStr(f[2])
			case OpStr:
				node.Arg0 = curUnit.internStr(unquoteALIR(f[2]))
			case OpBool:
				if f[2] == "true" {
					node.Flags = 1
				} else if f[2] != "false" {
					diags = append(diags, makeDiag("E_SYNTAX", curUnit.u.Name, sp, "ALIR bool must be true or false, got "+f[2], "", "error", nil))
				}
			case OpVar:
				vn := strings.TrimPrefix(f[2], "%")
				node.Arg0 = curUnit.internStr(vn)
			case OpGet, OpVecMapSum:
				node.Arg0 = parseNodeRef(f[2], sp)
				node.Arg2 = curUnit.internStr(f[3])
			case OpVecLit:
				if _, tDiag := parseTypeRefFlatChecked(f[2], sp, 0); tDiag != nil {
					diags = append(diags, *tDiag)
				}
				node.Arg2 = curUnit.internStr(f[2])
				off := uint32(len(curUnit.u.ExtraArgs))
				for _, rt := range f[3:] {
					curUnit.u.ExtraArgs = append(curUnit.u.ExtraArgs, parseNodeRef(rt, sp))
				}
				node.Arg0 = off
				node.Arg1 = uint32(len(f[3:]))
			case OpForallVec, OpExistsVec, OpLet:
				node.Arg2 = curUnit.internStr(strings.TrimPrefix(f[2], "%"))
				node.Arg0 = parseNodeRef(f[3], sp)
				node.Arg1 = parseNodeRef(f[4], sp)
			case OpScaleMul:
				node.Arg0 = parseNodeRef(f[2], sp)
				node.Arg1 = parseNodeRef(f[3], sp)
				node.Arg2 = parseNodeRef(f[4], sp)
				node.Flags = roundModeToFlag(f[5])
				if flagToRoundMode(node.Flags) != f[5] {
					diags = append(diags, makeDiag("E_SYNTAX", curUnit.u.Name, sp, "unknown rounding mode "+f[5], "valid modes: round_floor, round_ceil, round_half_even", "error", nil))
				}
			case OpRecordLit:
				node.Arg2 = curUnit.internStr(f[2])
				off := uint32(len(curUnit.u.ExtraArgs))
				for _, kv := range f[3:] {
					fn, refTok, _ := strings.Cut(kv, "=")
					curUnit.u.ExtraArgs = append(curUnit.u.ExtraArgs, curUnit.internStr(fn), parseNodeRef(refTok, sp))
				}
				node.Arg0 = off
				node.Arg1 = uint32(len(f[3:]))
			case OpAnd, OpOr, OpIn, OpOpinion, OpPromoteQuorum:
				off := uint32(len(curUnit.u.ExtraArgs))
				for _, rt := range f[2:] {
					curUnit.u.ExtraArgs = append(curUnit.u.ExtraArgs, parseNodeRef(rt, sp))
				}
				node.Arg0 = off
				node.Arg1 = uint32(len(f[2:]))
			case OpLen, OpNot, OpDate, OpTrim, OpUpper, OpLower, OpAbs, OpBelief, OpDisbelief, OpUncertainty, OpExpectedProb, OpVecSum:
				node.Arg0 = parseNodeRef(f[2], sp)
			case OpIf:
				node.Arg0 = parseNodeRef(f[2], sp)
				node.Arg1 = parseNodeRef(f[3], sp)
				node.Arg2 = parseNodeRef(f[4], sp)
			default:
				node.Arg0 = parseNodeRef(f[2], sp)
				node.Arg1 = parseNodeRef(f[3], sp)
			}
			curUnit.u.Nodes = append(curUnit.u.Nodes, node)
		case curUnit != nil && (kw == "REQ" || kw == "INV" || kw == "ENS") && len(f) >= 3:
			ref := AlirClauseRef{NodeID: parseClauseRef(f[1], sp), Code: unquoteALIR(f[2])}
			if len(f)%2 == 0 {
				unknownLine(curUnit.u.Name, sp, line)
			}
			for j := 3; j+1 < len(f); j += 2 {
				if f[j] == "NOTE" {
					ref.Note = unquoteALIR(f[j+1])
				} else if f[j] == "AUTHOR" {
					ref.Author = unquoteALIR(f[j+1])
				} else {
					unknownLine(curUnit.u.Name, sp, line)
				}
			}
			if kw == "ENS" {
				curUnit.u.Ensures = append(curUnit.u.Ensures, ref)
			} else {
				curUnit.u.Requires = append(curUnit.u.Requires, ref)
			}
		case curUnit != nil && kw == "EMIT" && len(f) == 3:
			curUnit.u.Emits = append(curUnit.u.Emits, AlirEmitRef{Field: f[1], NodeID: parseClauseRef(f[2], sp)})

		case kw == "FLOW" && len(f) == 2:
			curFlow = &FlowDecl{Name: f[1], StateSpans: map[string]Span{}, GatePrincipals: map[string]string{}, Span: sp}
		case kw == "ENDFLOW" && curFlow != nil:
			prog.Flows = append(prog.Flows, *curFlow)
			curFlow = nil
		case curFlow != nil:
			switch kw {
			case "STATES":
				for _, s := range f[1:] {
					curFlow.States = append(curFlow.States, s)
					curFlow.StateSpans[s] = sp
				}
			case "START":
				if len(f) != 2 {
					diags = append(diags, makeDiag("E_SYNTAX", curFlow.Name, sp, "ALIR START requires exactly one start state", "", "error", nil))
					continue
				}
				curFlow.Start = f[1]
			case "ENDS":
				curFlow.Ends = append(curFlow.Ends, f[1:]...)
			case "EFFECTS":
				curFlow.Effects = append(curFlow.Effects, f[1:]...)
			case "GATES":
				for _, gp := range f[1:] {
					gn, pr, has := strings.Cut(gp, ":")
					if !has {
						pr = "any"
					} else if pr != "any" && pr != "human" && pr != "agent" && pr != "verifier" {
						unknownLine(curFlow.Name, sp, line)
					}
					curFlow.Gates = append(curFlow.Gates, gn)
					curFlow.GatePrincipals[gn] = pr
				}
			case "BUDGET":
				if len(f) != 3 {
					diags = append(diags, makeDiag("E_SYNTAX", curFlow.Name, sp, "ALIR BUDGET requires name and limit arguments", "", "error", nil))
					continue
				}
				lim := parseIntField(f[2], "ALIR BUDGET limit", sp)
				curFlow.Budgets = append(curFlow.Budgets, BudgetDecl{Name: f[1], Limit: lim, Span: sp})
			case "REQ_GATE":
				if len(f) != 3 {
					diags = append(diags, makeDiag("E_SYNTAX", curFlow.Name, sp, "ALIR REQ_GATE requires effect and gate arguments; put multiple gates on separate lines", "", "error", nil))
					continue
				}
				curFlow.RequireGates = append(curFlow.RequireGates, RequireGate{Effect: f[1], Gate: f[2], Span: sp})
			case "REQ_RULE":
				if len(f) != 3 {
					diags = append(diags, makeDiag("E_SYNTAX", curFlow.Name, sp, "ALIR REQ_RULE requires effect and rule arguments; put multiple rules on separate lines", "", "error", nil))
					continue
				}
				curFlow.RequireRules = append(curFlow.RequireRules, RequireRule{Effect: f[1], Rule: f[2], Span: sp})
			case "EDGE":
				if len(f) < 4 {
					diags = append(diags, makeDiag("E_SYNTAX", curFlow.Name, sp, "ALIR EDGE is missing from/to/action arguments", "", "error", nil))
					continue
				}
				e := EdgeDecl{From: f[1], To: f[2], Action: unquoteALIR(f[3]), Span: sp}
				if len(f)%2 != 0 {
					unknownLine(curFlow.Name, sp, line)
				}
				for j := 4; j+1 < len(f); j += 2 {
					switch f[j] {
					case "PASS":
						e.Passes = strings.Split(f[j+1], ",")
					case "CLEAR_G":
						e.ClearsGates = strings.Split(f[j+1], ",")
					case "CLEAR_R":
						e.ClearsRules = strings.Split(f[j+1], ",")
					case "REQ_R":
						e.RequiresRules = strings.Split(f[j+1], ",")
					case "EFF":
						e.Effects = strings.Split(f[j+1], ",")
					case "BUD":
						e.UsesBudgets = strings.Split(f[j+1], ",")
					case "MAX":
						mv := parseIntField(f[j+1], "ALIR EDGE MAX", sp)
						e.MaxLoops = &mv
					default:
						unknownLine(curFlow.Name, sp, line)
					}
				}
				curFlow.Edges = append(curFlow.Edges, e)
			default:
				unknownLine(curFlow.Name, sp, line)
			}

		case kw == "PROTO" && len(f) == 2:
			curProto = &ProtocolDecl{Name: f[1], Span: sp}
			protoRootNodes = nil
			branchStack = nil
			choiceStack = nil
		case kw == "ENDPROTO" && curProto != nil:
			if len(branchStack) > 0 || len(choiceStack) > 0 {
				diags = append(diags, makeDiag("E_SYNTAX", curProto.Name, sp, "ALIR PROTO has unclosed CHOICE or BRANCH", "", "error", nil))
			}
			curProto.Nodes = protoRootNodes
			prog.Protocols = append(prog.Protocols, *curProto)
			curProto = nil
			protoRootNodes = nil
			branchStack = nil
			choiceStack = nil
		case curProto != nil:
			switch kw {
			case "ROLES":
				curProto.Roles = append(curProto.Roles, f[1:]...)
			case "BUDGET":
				if len(f) != 3 {
					diags = append(diags, makeDiag("E_SYNTAX", curProto.Name, sp, "ALIR BUDGET requires name and limit arguments", "", "error", nil))
					continue
				}
				lim := parseIntField(f[2], "ALIR BUDGET limit", sp)
				curProto.Budgets = append(curProto.Budgets, BudgetDecl{Name: f[1], Limit: lim, Span: sp})
			case "DEADLINE":
				if len(f) != 2 {
					diags = append(diags, makeDiag("E_SYNTAX", curProto.Name, sp, "ALIR DEADLINE requires exactly one numeric value", "", "error", nil))
					continue
				}
				curProto.DeadlineMs = parseIntField(f[1], "ALIR DEADLINE", sp)
			case "STEP":
				if len(f) < 6 {
					diags = append(diags, makeDiag("E_SYNTAX", curProto.Name, sp, "ALIR STEP has insufficient arguments or invalid protocol stack", "", "error", nil))
					continue
				}
				pRef, pDiag := parseTypeRefFlatChecked(f[5], sp, 0)
				if pDiag != nil {
					diags = append(diags, *pDiag)
				}
				n := ProtoNode{Kind: "step", ID: f[1], From: f[2], To: f[3], MsgName: f[4], PayloadType: pRef, Span: sp}
				if len(f) == 8 && f[6] == "REQ_R" {
					n.RequiresRules = strings.Split(f[7], ",")
				} else if len(f) != 6 {
					unknownLine(curProto.Name, sp, line)
				}
				appendProtoNode(n)
			case "CHOICE":
				if len(f) < 2 {
					diags = append(diags, makeDiag("E_SYNTAX", curProto.Name, sp, "ALIR CHOICE is missing role argument or has invalid stack", "", "error", nil))
					continue
				}
				choiceStack = append(choiceStack, protoChoiceFrame{
					node:              ProtoNode{Kind: "choice", AtRole: f[1], Span: sp},
					parentBranchDepth: len(branchStack),
				})
			case "BRANCH":
				if len(f) < 2 || len(choiceStack) == 0 || len(branchStack) != choiceStack[len(choiceStack)-1].parentBranchDepth {
					diags = append(diags, makeDiag("E_SYNTAX", curProto.Name, sp, "ALIR BRANCH is missing name or is not inside CHOICE", "", "error", nil))
					continue
				}
				branchStack = append(branchStack, protoBranchFrame{name: f[1], span: sp})
			case "ENDBRANCH":
				if len(branchStack) == 0 || len(choiceStack) == 0 || len(branchStack) != choiceStack[len(choiceStack)-1].parentBranchDepth+1 {
					diags = append(diags, makeDiag("E_SYNTAX", curProto.Name, sp, "stray ALIR ENDBRANCH (no matching BRANCH)", "", "error", nil))
					continue
				}
				bf := branchStack[len(branchStack)-1]
				branchStack = branchStack[:len(branchStack)-1]
				ch := &choiceStack[len(choiceStack)-1]
				ch.node.Branches = append(ch.node.Branches, ProtoBranch{Name: bf.name, Nodes: bf.nodes, Span: bf.span})
			case "ENDCHOICE":
				if len(choiceStack) == 0 || len(branchStack) != choiceStack[len(choiceStack)-1].parentBranchDepth {
					diags = append(diags, makeDiag("E_SYNTAX", curProto.Name, sp, "stray ALIR ENDCHOICE (no matching CHOICE)", "", "error", nil))
					continue
				}
				ch := choiceStack[len(choiceStack)-1].node
				choiceStack = choiceStack[:len(choiceStack)-1]
				appendProtoNode(ch)
			case "LOOP":
				if len(f) != 3 {
					diags = append(diags, makeDiag("E_SYNTAX", curProto.Name, sp, "ALIR LOOP requires target and budget arguments", "", "error", nil))
					continue
				}
				n := ProtoNode{Kind: "loop_to", LoopTarget: f[1], UsesBudgets: strings.Split(f[2], ","), Span: sp}
				appendProtoNode(n)
			default:
				unknownLine(curProto.Name, sp, line)
			}
		default:
			unknownLine("alir", sp, line)
		}
	}
	reportUnclosed(Span{Line: len(lines), Col: 1})

	prog.Digest = sha256.Sum256([]byte(FormatALIR(prog)))
	return AlirToAst(prog), prog, diags
}

// alirFieldCount returns the field count of a node line (including ID and opcode); variadic indicates additional trailing references are allowed.
func alirFieldCount(op AlirOpcode) (n int, variadic bool) {
	switch op {
	case OpInt, OpDec, OpStr, OpBool, OpVar, OpLen, OpNot, OpDate, OpTrim, OpUpper, OpLower, OpAbs, OpBelief, OpDisbelief, OpUncertainty, OpExpectedProb, OpVecSum:
		return 3, false
	case OpForallVec, OpExistsVec, OpLet, OpIf:
		return 5, false
	case OpScaleMul, OpOpinion, OpPromoteQuorum:
		return 6, false
	case OpAnd, OpOr, OpIn, OpVecLit, OpRecordLit:
		return 3, true
	default:
		return 4, false
	}
}

// ---------- ALIR -> Human-Reviewable .alang Bidirectional Projection ----------

var alangEscapes = strings.NewReplacer(`\`, `\\`, `"`, `\"`, "\n", `\n`, "\t", `\t`)

// alangQ formats text as an .alang string literal. .alang only recognizes these four escapes and writes all other characters literally;
// jsonQ escapes < as \u003c, which .alang cannot parse back.
func alangQ(s string) string {
	return `"` + alangEscapes.Replace(s) + `"`
}

func formatTypeRefSExpr(ref TypeRef) string {
	var base string
	if ref.IsNamed {
		base = ref.Name
	} else {
		s := ref.Spec
		switch s.Kind {
		case TyInt:
			base = fmt.Sprintf("(int %d %d)", s.Min, s.Max)
		case TyDecimal:
			base = fmt.Sprintf("(decimal %s %s %d)", s.MinRaw, s.MaxRaw, s.Scale)
		case TyStr:
			base = fmt.Sprintf("(str %d %d)", s.Min, s.Max)
		case TyBool:
			base = "bool"
		case TyDate:
			base = "date"
		case TyOpinion:
			base = "opinion"
		case TyEnum:
			parts := make([]string, len(s.Values))
			for i, v := range s.Values {
				parts[i] = alangQ(v)
			}
			base = "(enum " + strings.Join(parts, " ") + ")"
		case TyVec:
			elem := "bool"
			if s.Elem != nil {
				elem = formatTypeRefSExpr(*s.Elem)
			}
			base = fmt.Sprintf("(vec %s %d %d)", elem, s.Min, s.Max)
		case TyRecord:
			parts := make([]string, len(s.Fields))
			for i, f := range s.Fields {
				parts[i] = fmt.Sprintf("(%s %s)", f.Name, formatTypeRefSExpr(f.Type))
			}
			base = "(record " + strings.Join(parts, " ") + ")"
		}
	}
	if ref.ExplicitEpistemic {
		return fmt.Sprintf("(%s %s)", ref.Epistemic.String(), base)
	}
	return base
}

func FormatExprSExpr(e *Expr) string {
	if e == nil {
		return "false"
	}
	switch e.Kind {
	case ExprInt:
		return strconv.FormatInt(e.Int, 10)
	case ExprDec:
		return e.Str
	case ExprStr:
		return alangQ(e.Str)
	case ExprBool:
		if e.Bool {
			return "true"
		}
		return "false"
	case ExprVar:
		return e.Name
	case ExprCall:
		switch e.Op {
		case "get":
			return fmt.Sprintf("(get %s %s)", FormatExprSExpr(e.Args[0]), e.Name)
		case "vec_map_sum":
			return fmt.Sprintf("(vec_map_sum %s %s)", FormatExprSExpr(e.Args[0]), e.Name)
		case "vec_lit":
			elemStr := "bool"
			if e.VecElemRef != nil {
				elemStr = formatTypeRefSExpr(*e.VecElemRef)
			}
			if len(e.Args) == 0 {
				return "(vec_lit " + elemStr + ")"
			}
			parts := make([]string, len(e.Args))
			for i, a := range e.Args {
				parts[i] = FormatExprSExpr(a)
			}
			return "(vec_lit " + elemStr + " " + strings.Join(parts, " ") + ")"
		case "forall_vec", "exists_vec":
			return fmt.Sprintf("(%s %s %s %s)", e.Op, e.Name, FormatExprSExpr(e.Args[0]), FormatExprSExpr(e.Args[1]))
		case "let":
			return fmt.Sprintf("(let ((%s %s)) %s)", e.Name, FormatExprSExpr(e.Args[0]), FormatExprSExpr(e.Args[1]))
		case "scale_mul":
			return fmt.Sprintf("(scale_mul %s %s %s %s)", FormatExprSExpr(e.Args[0]), FormatExprSExpr(e.Args[1]), FormatExprSExpr(e.Args[2]), e.RoundMode)
		case "record_lit":
			parts := make([]string, len(e.FieldNames))
			for i, fn := range e.FieldNames {
				parts[i] = fmt.Sprintf("(%s %s)", fn, FormatExprSExpr(e.Args[i]))
			}
			return fmt.Sprintf("(record_lit %s %s)", e.Name, strings.Join(parts, " "))
		default:
			parts := make([]string, len(e.Args))
			for i, a := range e.Args {
				parts[i] = FormatExprSExpr(a)
			}
			return "(" + e.Op + " " + strings.Join(parts, " ") + ")"
		}
	}
	return "false"
}

func formatFieldSExpr(f InputDecl) string {
	if f.ExplicitEpistemic {
		t := f.Type
		t.ExplicitEpistemic = false
		return fmt.Sprintf("(%s %s (epistemic %s))", f.Name, formatTypeRefSExpr(t), f.Epistemic.String())
	}
	return fmt.Sprintf("(%s %s)", f.Name, formatTypeRefSExpr(f.Type))
}

func formatClauseSExpr(keyword string, c RequireClause) string {
	s := fmt.Sprintf("  (%s %s %s", keyword, FormatExprSExpr(c.Expr), alangQ(c.Code))
	if c.Note != "" {
		s += " (note " + alangQ(c.Note) + ")"
	}
	if c.Author != "" {
		s += " (author " + alangQ(c.Author) + ")"
	}
	return s + ")\n"
}

func formatProtoNodesSExpr(sb *strings.Builder, nodes []ProtoNode, indent string) {
	for _, n := range nodes {
		switch n.Kind {
		case "step":
			req := ""
			if len(n.RequiresRules) > 0 {
				req = " (requires_rule " + strings.Join(n.RequiresRules, " ") + ")"
			}
			fmt.Fprintf(sb, "%s(step %s (from %s) (to %s) (msg %s %s)%s)\n", indent, n.ID, n.From, n.To, n.MsgName, formatTypeRefSExpr(n.PayloadType), req)
		case "choice":
			fmt.Fprintf(sb, "%s(choice (at %s)\n", indent, n.AtRole)
			for _, br := range n.Branches {
				fmt.Fprintf(sb, "%s  (branch %s\n", indent, br.Name)
				formatProtoNodesSExpr(sb, br.Nodes, indent+"    ")
				fmt.Fprintf(sb, "%s  )\n", indent)
			}
			fmt.Fprintf(sb, "%s)\n", indent)
		case "loop_to":
			fmt.Fprintf(sb, "%s(loop_to %s (uses_budget %s))\n", indent, n.LoopTarget, strings.Join(n.UsesBudgets, " "))
		}
	}
}

// ProjectToAlang losslessly projects an AlirProgram into human-readable .alang S-Expressions.
func ProjectToAlang(p *AlirProgram) string {
	ast := AlirToAst(p)
	var sb strings.Builder
	if ast.Module != "" {
		fmt.Fprintf(&sb, "(module %s)\n\n", alangQ(ast.Module))
	}
	for _, imp := range ast.Imports {
		if imp.PinSHA256 != "" {
			fmt.Fprintf(&sb, "(import %s (sha256 %s))\n", alangQ(imp.Path), alangQ(imp.PinSHA256))
		} else {
			fmt.Fprintf(&sb, "(import %s)\n", alangQ(imp.Path))
		}
	}
	if len(ast.Imports) > 0 {
		sb.WriteByte('\n')
	}
	if ast.Skill != nil {
		fmt.Fprintf(&sb, "(skill %s (when %s))\n\n", alangQ(ast.Skill.Name), alangQ(ast.Skill.When))
	}
	for _, td := range ast.Types {
		fmt.Fprintf(&sb, "(type %s %s)\n", td.Name, formatTypeRefSExpr(td.Ref))
	}
	if len(ast.Types) > 0 {
		sb.WriteByte('\n')
	}
	for _, r := range ast.Rules {
		fmt.Fprintf(&sb, "(rule %s\n  (inputs", r.Name)
		for _, in := range r.Inputs {
			sb.WriteString(" " + formatFieldSExpr(in))
		}
		sb.WriteString(")\n")
		for _, req := range r.Requires {
			sb.WriteString(formatClauseSExpr("require", req))
		}
		sb.WriteString(")\n\n")
	}
	for _, tr := range ast.Transforms {
		fmt.Fprintf(&sb, "(transform %s\n  (inputs", tr.Name)
		for _, in := range tr.Inputs {
			sb.WriteString(" " + formatFieldSExpr(in))
		}
		sb.WriteString(")\n  (outputs")
		for _, out := range tr.Outputs {
			sb.WriteString(" " + formatFieldSExpr(out))
		}
		sb.WriteString(")\n")
		for _, req := range tr.Requires {
			sb.WriteString(formatClauseSExpr("require", req))
		}
		for _, em := range tr.Emits {
			fmt.Fprintf(&sb, "  (emit %s %s)\n", em.Field, FormatExprSExpr(em.Expr))
		}
		for _, ens := range tr.Ensures {
			sb.WriteString(formatClauseSExpr("ensures", ens))
		}
		sb.WriteString(")\n\n")
	}
	for _, m := range ast.Memories {
		fmt.Fprintf(&sb, "(memory %s\n  (epoch %d)\n  (parent_hash %s)\n  (evolution %s)\n  (inputs", m.Name, m.Epoch, alangQ(m.ParentHash), m.Evolution)
		for _, in := range m.Inputs {
			sb.WriteString(" " + formatFieldSExpr(in))
		}
		sb.WriteString(")\n")
		for _, inv := range m.Invariants {
			sb.WriteString(formatClauseSExpr("invariant", inv))
		}
		sb.WriteString(")\n\n")
	}
	for _, fl := range ast.Flows {
		fmt.Fprintf(&sb, "(flow %s\n", fl.Name)
		fmt.Fprintf(&sb, "  (states %s)\n", strings.Join(fl.States, " "))
		fmt.Fprintf(&sb, "  (start %s)\n", fl.Start)
		fmt.Fprintf(&sb, "  (ends %s)\n", strings.Join(fl.Ends, " "))
		if len(fl.Effects) > 0 {
			fmt.Fprintf(&sb, "  (effects %s)\n", strings.Join(fl.Effects, " "))
		}
		if len(fl.Gates) > 0 {
			var gs []string
			for _, g := range fl.Gates {
				pr := fl.GatePrincipals[g]
				if pr == "" || pr == "any" {
					gs = append(gs, g)
				} else {
					gs = append(gs, fmt.Sprintf("(%s %s)", g, pr))
				}
			}
			fmt.Fprintf(&sb, "  (gates %s)\n", strings.Join(gs, " "))
		}
		for _, b := range fl.Budgets {
			fmt.Fprintf(&sb, "  (budget %s %d)\n", b.Name, b.Limit)
		}
		for _, rg := range fl.RequireGates {
			fmt.Fprintf(&sb, "  (require_gate %s %s)\n", rg.Effect, rg.Gate)
		}
		for _, rr := range fl.RequireRules {
			fmt.Fprintf(&sb, "  (require_rule %s %s)\n", rr.Effect, rr.Rule)
		}
		for _, e := range fl.Edges {
			fmt.Fprintf(&sb, "  (edge %s %s (action %s)", e.From, e.To, alangQ(e.Action))
			if len(e.Passes) > 0 {
				sb.WriteString(" (passes " + strings.Join(e.Passes, " ") + ")")
			}
			if len(e.ClearsGates) > 0 {
				sb.WriteString(" (clears_gates " + strings.Join(e.ClearsGates, " ") + ")")
			}
			if len(e.ClearsRules) > 0 {
				sb.WriteString(" (clears_rules " + strings.Join(e.ClearsRules, " ") + ")")
			}
			if len(e.RequiresRules) > 0 {
				sb.WriteString(" (requires_rule " + strings.Join(e.RequiresRules, " ") + ")")
			}
			if len(e.Effects) > 0 {
				sb.WriteString(" (effects " + strings.Join(e.Effects, " ") + ")")
			}
			if len(e.UsesBudgets) > 0 {
				sb.WriteString(" (uses_budget " + strings.Join(e.UsesBudgets, " ") + ")")
			}
			if e.MaxLoops != nil {
				fmt.Fprintf(&sb, " (max_loops %d)", *e.MaxLoops)
			}
			sb.WriteString(")\n")
		}
		sb.WriteString(")\n\n")
	}
	for _, pr := range ast.Protocols {
		fmt.Fprintf(&sb, "(protocol %s\n", pr.Name)
		fmt.Fprintf(&sb, "  (roles %s)\n", strings.Join(pr.Roles, " "))
		for _, b := range pr.Budgets {
			fmt.Fprintf(&sb, "  (budget %s %d)\n", b.Name, b.Limit)
		}
		if pr.DeadlineMs > 0 {
			fmt.Fprintf(&sb, "  (deadline_ms %d)\n", pr.DeadlineMs)
		}
		formatProtoNodesSExpr(&sb, pr.Nodes, "  ")
		sb.WriteString(")\n\n")
	}
	for _, w := range ast.Worlds {
		FormatWorldSExpr(&sb, w)
	}
	return strings.TrimSpace(sb.String()) + "\n"
}

// MeasureTokenEfficiency compares token counts and parenthesis nesting depth (Dyck-k attention load) between .alang and .alir.
func MeasureTokenEfficiency(alangSrc, alirSrc string, canonicalDigest [32]byte) TokenEfficiencyReport {
	var d []Diagnostic
	alangToks := tokenize(alangSrc, &d)
	maxDepth, curDepth := 0, 0
	for _, t := range alangToks {
		if t.k == tokLP {
			curDepth++
			if curDepth > maxDepth {
				maxDepth = curDepth
			}
		} else if t.k == tokRP && curDepth > 0 {
			curDepth--
		}
	}

	alirTokCount := 0
	alirMaxDepth := 0
	alirCurDepth := 0
	for _, line := range strings.Split(alirSrc, "\n") {
		line = strings.TrimSpace(line)
		if line == "" {
			continue
		}
		alirTokCount += len(splitALIRFields(line))
		inStr := false
		for i := 0; i < len(line); i++ {
			if line[i] == '"' {
				inStr = !inStr
			} else if !inStr {
				if line[i] == '(' {
					alirCurDepth++
					if alirCurDepth > alirMaxDepth {
						alirMaxDepth = alirCurDepth
					}
				} else if line[i] == ')' && alirCurDepth > 0 {
					alirCurDepth--
				}
			}
		}
	}

	reduction := 0.0
	if len(alangToks) > 0 {
		reduction = float64(len(alangToks)-alirTokCount) * 100.0 / float64(len(alangToks))
		reduction = float64(int(reduction*100)) / 100.0
	}
	_ = slices.Clone(alangToks)
	return TokenEfficiencyReport{
		AlangTokens:          len(alangToks),
		AlirTokens:           alirTokCount,
		AlangBytes:           len(alangSrc),
		AlirBytes:            len(alirSrc),
		AlangMaxBracketDepth: maxDepth,
		AlirMaxBracketDepth:  alirMaxDepth,
		TokenReductionPct:    reduction,
		CanonicalHashHex:     hex.EncodeToString(canonicalDigest[:]),
	}
}
