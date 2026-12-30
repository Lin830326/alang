package alang

import (
	"fmt"
	"slices"
	"strings"
	"unicode/utf8"
)

// regKind identifies the unboxed runtime type stored in a flat register slot.
type regKind uint8

const (
	regUnset regKind = iota
	regInt
	regBool
	regStr
	regOpinion
	regRec
	regVec
)

func (k regKind) String() string {
	switch k {
	case regInt:
		return "int64"
	case regBool:
		return "bool"
	case regStr:
		return "string"
	case regOpinion:
		return "OpinionVal"
	case regRec:
		return "record"
	case regVec:
		return "vec"
	default:
		return "unset"
	}
}

// regSlot is a flat SSA register slot holding unboxed primitive types directly to avoid runtime interface{} boxing and heap allocations.
type regSlot struct {
	i64  int64
	b    bool
	str  string
	op   OpinionVal
	rec  map[string]any
	vec  []any
	err  error
	kind regKind
}

func (s regSlot) toAny() any {
	switch s.kind {
	case regInt:
		return s.i64
	case regBool:
		return s.b
	case regStr:
		return s.str
	case regOpinion:
		return s.op
	case regRec:
		return s.rec
	case regVec:
		return s.vec
	default:
		return nil
	}
}

func anyToRegSlot(v any) regSlot {
	switch x := v.(type) {
	case int64:
		return regSlot{kind: regInt, i64: x}
	case bool:
		return regSlot{kind: regBool, b: x}
	case string:
		return regSlot{kind: regStr, str: x}
	case OpinionVal:
		return regSlot{kind: regOpinion, op: x}
	case map[string]any:
		return regSlot{kind: regRec, rec: x}
	case []any:
		return regSlot{kind: regVec, vec: x}
	default:
		if n, ok := toInt64Strict(v); ok {
			return regSlot{kind: regInt, i64: n}
		}
		return regSlot{kind: regUnset}
	}
}

func regEqual(a, b regSlot) bool {
	if a.kind != b.kind {
		return false
	}
	switch a.kind {
	case regInt:
		return a.i64 == b.i64
	case regStr:
		return a.str == b.str
	case regBool:
		return a.b == b.b
	case regOpinion:
		return a.op.B == b.op.B && a.op.D == b.op.D && a.op.U == b.op.U && a.op.A == b.op.A
	case regRec:
		return vmEqual(a.rec, b.rec)
	case regVec:
		return vmEqual(a.vec, b.vec)
	default:
		return true
	}
}

func regCompare(a, b regSlot) (int, error) {
	switch a.kind {
	case regInt:
		if b.kind != regInt {
			return 0, fmt.Errorf("type mismatch in comparison: int64 vs %s", b.kind)
		}
		if a.i64 < b.i64 {
			return -1, nil
		}
		if a.i64 > b.i64 {
			return 1, nil
		}
		return 0, nil
	case regStr:
		if b.kind != regStr {
			return 0, fmt.Errorf("type mismatch in comparison: string vs %s", b.kind)
		}
		return strings.Compare(a.str, b.str), nil
	default:
		return 0, fmt.Errorf("unsupported comparison type %s", a.kind)
	}
}

// bcVarSlot pre-resolves the input/output slot index for OpVar, eliminating runtime map lookups.
type bcVarSlot struct {
	inputIdx  int
	outputIdx int
	name      string
}

// bcLocalBinding records runtime bindings for bounded quantifier (forall_vec / exists_vec) iteration variables.
type bcLocalBinding struct {
	name string
	val  regSlot
}

const (
	bcPhaseReq    uint8 = 0
	bcPhaseEmit   uint8 = 1
	bcPhaseEnsure uint8 = 2
	bcPhaseUnused uint8 = 3
)

// CompiledBytecodeUnit is a compiled flat-register ALIR bytecode unit (rule / memory / transform).
// All input/output slots, fixed-point decimal constants, variable indices, and phase ranges are pre-resolved at compile time, avoiding *Expr AST traversal at runtime.
type CompiledBytecodeUnit struct {
	Unit        AlirUnit
	Kind        string // "rule" | "memory" | "transform"
	Name        string
	Inputs      []ResolvedField
	Outputs     []ResolvedField
	InputIndex  map[string]int
	OutputIndex map[string]int

	varSlots       []bcVarSlot
	decValues      []int64
	decErrs        []error
	nodePhase      []uint8
	reqEnd         int
	emitEnd        int
	contiguous     bool
	emitOutIdx     []int
	shadowedOutput bool
	ensureMask     []bool
	quantBodyNodes [][]int
}

// CompileBytecodeUnit lowers a unit (rule / memory / transform) from ProgramAst to ALIR and compiles it into flat-register bytecode in one pass.
func CompileBytecodeUnit(ast ProgramAst, unitName string) (*CompiledBytecodeUnit, error) {
	prog, err := CompileToALIR(ast)
	if err != nil {
		return nil, err
	}
	return CompileBytecodeFromALIR(prog, ast, unitName)
}

// CompileBytecodeFromALIR compiles a unit directly from an existing AlirProgram into flat-register bytecode.
// Reuses CheckProgram results from ast when available, otherwise resolves all input/output types from prog.Types / ast.Types automatically.
func CompileBytecodeFromALIR(prog *AlirProgram, ast ProgramAst, unitName string) (*CompiledBytecodeUnit, error) {
	if prog == nil {
		return nil, fmt.Errorf("nil AlirProgram")
	}
	var found *AlirUnit
	for i := range prog.Units {
		if prog.Units[i].Name == unitName {
			found = &prog.Units[i]
			break
		}
	}
	if found == nil {
		return nil, fmt.Errorf("unknown_unit:%s", unitName)
	}

	// Copy unit data to avoid mutating the caller's AlirProgram
	unit := cloneAlirUnit(*found)

	// Build type resolution environment
	tDecls := make(map[string]TypeDecl, len(prog.Types)+len(ast.Types))
	for _, td := range ast.Types {
		tDecls[td.Name] = td
	}
	for _, td := range prog.Types {
		tDecls[td.Name] = td
	}
	var tDiags []Diagnostic
	tCtx := &typeCtx{
		decls:    tDecls,
		cache:    map[string]*RType{},
		visiting: map[string]bool{},
		diags:    &tDiags,
	}

	inputs, outputs, err := resolveUnitFields(unit, ast, tCtx)
	if err != nil {
		return nil, err
	}

	if err := validateAlirUnitBounds(unit); err != nil {
		return nil, err
	}

	inIdx := make(map[string]int, len(inputs))
	for i, f := range inputs {
		inIdx[f.Name] = i
	}
	outIdx := make(map[string]int, len(outputs))
	shadowed := false
	for i, f := range outputs {
		outIdx[f.Name] = i
		if _, dup := inIdx[f.Name]; dup {
			shadowed = true
		}
	}

	// Infer and pre-scale all OpDec decimal literals into fixed-point (splitting multi-scale shared nodes when needed)
	unit, decValues, decErrs, err := resolveUnitDecimals(unit, inputs, outputs, inIdx, outIdx, tCtx)
	if err != nil {
		return nil, err
	}

	// Pre-resolve all OpVar slot indices
	nNodes := len(unit.Nodes)
	varSlots := make([]bcVarSlot, nNodes)
	for i, n := range unit.Nodes {
		if n.Opcode == OpVar {
			name := unit.StrPool[n.Arg0]
			ii, okI := inIdx[name]
			if !okI {
				ii = -1
			}
			oi, okO := outIdx[name]
			if !okO {
				oi = -1
			}
			varSlots[i] = bcVarSlot{inputIdx: ii, outputIdx: oi, name: name}
		}
	}

	// Pre-resolve Emit -> OutputIndex mapping
	emitOutIdx := make([]int, len(unit.Emits))
	for i, em := range unit.Emits {
		if oi, ok := outIdx[em.Field]; ok {
			emitOutIdx[i] = oi
		} else {
			emitOutIdx[i] = -1
		}
	}

	// Compute node reachability and contiguous range bounds for Require / Emit / Ensure phases
	reqMask := make([]bool, nNodes)
	emitMask := make([]bool, nNodes)
	ensureMask := make([]bool, nNodes)
	for _, r := range unit.Requires {
		markReachable(unit, r.NodeID, reqMask)
	}
	for _, em := range unit.Emits {
		markReachable(unit, em.NodeID, emitMask)
	}
	for _, ens := range unit.Ensures {
		markReachable(unit, ens.NodeID, ensureMask)
	}

	nodePhase := make([]uint8, nNodes)
	for i := 0; i < nNodes; i++ {
		switch {
		case reqMask[i]:
			nodePhase[i] = bcPhaseReq
		case emitMask[i]:
			nodePhase[i] = bcPhaseEmit
		case ensureMask[i]:
			nodePhase[i] = bcPhaseEnsure
		default:
			nodePhase[i] = bcPhaseUnused
		}
	}

	reqEnd := 0
	for reqEnd < nNodes && nodePhase[reqEnd] == bcPhaseReq {
		reqEnd++
	}
	emitEnd := reqEnd
	for emitEnd < nNodes && nodePhase[emitEnd] == bcPhaseEmit {
		emitEnd++
	}
	contiguous := true
	for i := emitEnd; i < nNodes; i++ {
		if nodePhase[i] != bcPhaseEnsure && nodePhase[i] != bcPhaseUnused {
			contiguous = false
			break
		}
	}
	// Mark non-contiguous if more Req/Emit nodes follow
	if contiguous {
		for i := reqEnd; i < emitEnd; i++ {
			if nodePhase[i] == bcPhaseReq {
				contiguous = false
				break
			}
		}
	}

	// Pre-resolve topological body sub-DAG node lists for bounded quantifiers (OpForallVec / OpExistsVec) and local bindings (OpLet)
	quantBodyNodes := make([][]int, nNodes)
	for i, n := range unit.Nodes {
		if n.Opcode == OpForallVec || n.Opcode == OpExistsVec || n.Opcode == OpLet {
			quantBodyNodes[i] = collectQuantBodyNodes(unit, n.Arg1)
		}
	}

	return &CompiledBytecodeUnit{
		Unit:           unit,
		Kind:           unit.Kind,
		Name:           unit.Name,
		Inputs:         inputs,
		Outputs:        outputs,
		InputIndex:     inIdx,
		OutputIndex:    outIdx,
		varSlots:       varSlots,
		decValues:      decValues,
		decErrs:        decErrs,
		nodePhase:      nodePhase,
		reqEnd:         reqEnd,
		emitEnd:        emitEnd,
		contiguous:     contiguous,
		emitOutIdx:     emitOutIdx,
		shadowedOutput: shadowed,
		ensureMask:     ensureMask,
		quantBodyNodes: quantBodyNodes,
	}, nil
}

func cloneAlirUnit(u AlirUnit) AlirUnit {
	cp := u
	cp.Inputs = slices.Clone(u.Inputs)
	cp.Outputs = slices.Clone(u.Outputs)
	cp.Nodes = slices.Clone(u.Nodes)
	cp.ExtraArgs = slices.Clone(u.ExtraArgs)
	cp.IntPool = slices.Clone(u.IntPool)
	cp.StrPool = slices.Clone(u.StrPool)
	cp.FieldNames = slices.Clone(u.FieldNames)
	cp.Requires = slices.Clone(u.Requires)
	cp.Emits = slices.Clone(u.Emits)
	cp.Ensures = slices.Clone(u.Ensures)
	return cp
}

func resolveUnitFields(u AlirUnit, ast ProgramAst, ctx *typeCtx) ([]ResolvedField, []ResolvedField, error) {
	var inputs, outputs []ResolvedField

	switch u.Kind {
	case "rule":
		for i := range ast.Rules {
			if ast.Rules[i].Name == u.Name && len(ast.Rules[i].Resolved) == len(u.Inputs) {
				inputs = slices.Clone(ast.Rules[i].Resolved)
				break
			}
		}
	case "memory":
		for i := range ast.Memories {
			if ast.Memories[i].Name == u.Name && len(ast.Memories[i].Resolved) == len(u.Inputs) {
				inputs = slices.Clone(ast.Memories[i].Resolved)
				break
			}
		}
	case "transform":
		for i := range ast.Transforms {
			if ast.Transforms[i].Name == u.Name {
				if len(ast.Transforms[i].ResolvedInputs) == len(u.Inputs) {
					inputs = slices.Clone(ast.Transforms[i].ResolvedInputs)
				}
				if len(ast.Transforms[i].ResolvedOutputs) == len(u.Outputs) {
					outputs = slices.Clone(ast.Transforms[i].ResolvedOutputs)
				}
				break
			}
		}
	}

	if len(inputs) != len(u.Inputs) {
		inputs = make([]ResolvedField, len(u.Inputs))
		for i, decl := range u.Inputs {
			rt := resolveRef(decl.Type, "", u.Name, ctx)
			if rt == nil {
				return nil, nil, fmt.Errorf("cannot resolve input %q of unit %q", decl.Name, u.Name)
			}
			if decl.ExplicitEpistemic {
				rt.Epistemic = decl.Epistemic
				rt.ExplicitEpistemic = true
			}
			inputs[i] = ResolvedField{Name: decl.Name, Ty: *rt}
		}
	}

	if len(outputs) != len(u.Outputs) {
		outputs = make([]ResolvedField, len(u.Outputs))
		for i, decl := range u.Outputs {
			rt := resolveRef(decl.Type, "", u.Name, ctx)
			if rt == nil {
				return nil, nil, fmt.Errorf("cannot resolve output %q of unit %q", decl.Name, u.Name)
			}
			if decl.ExplicitEpistemic {
				rt.Epistemic = decl.Epistemic
				rt.ExplicitEpistemic = true
			}
			outputs[i] = ResolvedField{Name: decl.Name, Ty: *rt}
		}
	}
	return inputs, outputs, nil
}

func validateAlirUnitBounds(u AlirUnit) error {
	nNodes := uint32(len(u.Nodes))
	nInts := uint32(len(u.IntPool))
	nStrs := uint32(len(u.StrPool))
	nExtra := uint32(len(u.ExtraArgs))

	checkNode := func(parent uint32, child uint32) error {
		if child >= parent {
			return fmt.Errorf("unit %s: non-topological node ref @%d -> @%d", u.Name, parent, child)
		}
		return nil
	}

	for i, n := range u.Nodes {
		id := uint32(i)
		if _, ok := opToName[n.Opcode]; !ok {
			return fmt.Errorf("unit %s: @%d unknown opcode %d", u.Name, id, n.Opcode)
		}
		switch n.Opcode {
		case OpInt:
			if n.Arg0 >= nInts {
				return fmt.Errorf("unit %s: @%d IntPool index %d OOB", u.Name, id, n.Arg0)
			}
		case OpDec, OpStr, OpVar:
			if n.Arg0 >= nStrs {
				return fmt.Errorf("unit %s: @%d StrPool index %d OOB", u.Name, id, n.Arg0)
			}
		case OpBool:
			// no pool ref
		case OpGet, OpVecMapSum:
			if err := checkNode(id, n.Arg0); err != nil {
				return err
			}
			if n.Arg2 >= nStrs {
				return fmt.Errorf("unit %s: @%d %s field StrPool index %d OOB", u.Name, id, opToName[n.Opcode], n.Arg2)
			}
		case OpVecLit:
			if n.Arg2 >= nStrs {
				return fmt.Errorf("unit %s: @%d vec_lit elem type StrPool index %d OOB", u.Name, id, n.Arg2)
			}
			if uint64(n.Arg0)+uint64(n.Arg1) > uint64(nExtra) {
				return fmt.Errorf("unit %s: @%d vec_lit ExtraArgs OOB", u.Name, id)
			}
			for k := uint32(0); k < n.Arg1; k++ {
				if err := checkNode(id, u.ExtraArgs[n.Arg0+k]); err != nil {
					return err
				}
			}
		case OpForallVec, OpExistsVec, OpLet:
			if err := checkNode(id, n.Arg0); err != nil {
				return err
			}
			if err := checkNode(id, n.Arg1); err != nil {
				return err
			}
			if n.Arg2 >= nStrs {
				return fmt.Errorf("unit %s: @%d %s var StrPool index %d OOB", u.Name, id, opToName[n.Opcode], n.Arg2)
			}
		case OpScaleMul, OpIf:
			if err := checkNode(id, n.Arg0); err != nil {
				return err
			}
			if err := checkNode(id, n.Arg1); err != nil {
				return err
			}
			if err := checkNode(id, n.Arg2); err != nil {
				return err
			}
		case OpRecordLit:
			if n.Arg2 >= nStrs {
				return fmt.Errorf("unit %s: @%d record_lit type StrPool index %d OOB", u.Name, id, n.Arg2)
			}
			if uint64(n.Arg0)+uint64(n.Arg1)*2 > uint64(nExtra) {
				return fmt.Errorf("unit %s: @%d record_lit ExtraArgs OOB", u.Name, id)
			}
			for k := uint32(0); k < n.Arg1; k++ {
				fIdx := u.ExtraArgs[n.Arg0+k*2]
				vID := u.ExtraArgs[n.Arg0+k*2+1]
				if fIdx >= nStrs {
					return fmt.Errorf("unit %s: @%d record_lit field StrPool index %d OOB", u.Name, id, fIdx)
				}
				if err := checkNode(id, vID); err != nil {
					return err
				}
			}
		case OpAnd, OpOr, OpIn, OpOpinion, OpPromoteQuorum:
			if uint64(n.Arg0)+uint64(n.Arg1) > uint64(nExtra) {
				return fmt.Errorf("unit %s: @%d ExtraArgs OOB", u.Name, id)
			}
			if (n.Opcode == OpOpinion || n.Opcode == OpPromoteQuorum) && n.Arg1 < 4 {
				return fmt.Errorf("unit %s: @%d expects 4 args, got %d", u.Name, id, n.Arg1)
			}
			if n.Opcode == OpIn && n.Arg1 < 1 {
				return fmt.Errorf("unit %s: @%d in expects >= 1 arg", u.Name, id)
			}
			for k := uint32(0); k < n.Arg1; k++ {
				if err := checkNode(id, u.ExtraArgs[n.Arg0+k]); err != nil {
					return err
				}
			}
		case OpLen, OpNot, OpDate, OpTrim, OpUpper, OpLower, OpAbs, OpBelief, OpDisbelief, OpUncertainty, OpExpectedProb, OpVecSum:
			if err := checkNode(id, n.Arg0); err != nil {
				return err
			}
		default:
			if err := checkNode(id, n.Arg0); err != nil {
				return err
			}
			if err := checkNode(id, n.Arg1); err != nil {
				return err
			}
		}
	}

	for _, r := range u.Requires {
		if r.NodeID >= nNodes {
			return fmt.Errorf("unit %s: require node @%d OOB", u.Name, r.NodeID)
		}
	}
	for _, em := range u.Emits {
		if em.NodeID >= nNodes {
			return fmt.Errorf("unit %s: emit node @%d OOB", u.Name, em.NodeID)
		}
	}
	for _, ens := range u.Ensures {
		if ens.NodeID >= nNodes {
			return fmt.Errorf("unit %s: ensure node @%d OOB", u.Name, ens.NodeID)
		}
	}
	return nil
}

func markReachable(u AlirUnit, root uint32, mask []bool) {
	if int(root) >= len(u.Nodes) || mask[root] {
		return
	}
	// Mark all dependent child nodes via iterative stack (do not descend into quantifier body Arg1, which is evaluated per element at runtime)
	stack := []uint32{root}
	for len(stack) > 0 {
		id := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		if int(id) >= len(u.Nodes) || mask[id] {
			continue
		}
		mask[id] = true
		n := u.Nodes[id]
		switch n.Opcode {
		case OpInt, OpDec, OpStr, OpBool, OpVar:
		case OpGet, OpVecSum, OpVecMapSum, OpForallVec, OpExistsVec, OpLet,
			OpLen, OpNot, OpDate, OpTrim, OpUpper, OpLower, OpAbs, OpBelief, OpDisbelief, OpUncertainty, OpExpectedProb:
			stack = append(stack, n.Arg0)
		case OpScaleMul, OpIf:
			stack = append(stack, n.Arg0, n.Arg1, n.Arg2)
		case OpRecordLit:
			for k := uint32(0); k < n.Arg1; k++ {
				stack = append(stack, u.ExtraArgs[n.Arg0+k*2+1])
			}
		case OpAnd, OpOr, OpIn, OpOpinion, OpPromoteQuorum, OpVecLit:
			for k := uint32(0); k < n.Arg1; k++ {
				stack = append(stack, u.ExtraArgs[n.Arg0+k])
			}
		default:
			stack = append(stack, n.Arg0, n.Arg1)
		}
	}
}

// collectQuantBodyNodes collects all dependent nodes of quantifier body root without crossing inner quantifier body boundaries (in strict ascending topological order).
func collectQuantBodyNodes(u AlirUnit, root uint32) []int {
	if int(root) >= len(u.Nodes) {
		return nil
	}
	seen := make([]bool, root+1)
	markReachable(u, root, seen)
	var nodes []int
	for i := 0; i <= int(root); i++ {
		if seen[i] {
			nodes = append(nodes, i)
		}
	}
	return nodes
}

// collectQuantVarNodes finds all OpVar nodes referencing bound variable varName inside a quantifier body (stopping when shadowed by an inner binding of the same name).
func collectQuantVarNodes(u AlirUnit, root uint32, varName string) []int {
	if int(root) >= len(u.Nodes) {
		return nil
	}
	seen := make([]bool, len(u.Nodes))
	stack := []uint32{root}
	var vars []int
	for len(stack) > 0 {
		id := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		if int(id) >= len(u.Nodes) || seen[id] {
			continue
		}
		seen[id] = true
		n := u.Nodes[id]
		switch n.Opcode {
		case OpVar:
			if u.StrPool[n.Arg0] == varName {
				vars = append(vars, int(id))
			}
		case OpInt, OpDec, OpStr, OpBool:
		case OpGet, OpVecSum, OpVecMapSum, OpLen, OpNot, OpDate, OpTrim, OpUpper, OpLower, OpAbs, OpBelief, OpDisbelief, OpUncertainty, OpExpectedProb:
			stack = append(stack, n.Arg0)
		case OpForallVec, OpExistsVec, OpLet:
			stack = append(stack, n.Arg0)
			if u.StrPool[n.Arg2] != varName {
				stack = append(stack, n.Arg1)
			}
		case OpScaleMul, OpIf:
			stack = append(stack, n.Arg0, n.Arg1, n.Arg2)
		case OpRecordLit:
			for k := uint32(0); k < n.Arg1; k++ {
				stack = append(stack, u.ExtraArgs[n.Arg0+k*2+1])
			}
		case OpAnd, OpOr, OpIn, OpOpinion, OpPromoteQuorum, OpVecLit:
			for k := uint32(0); k < n.Arg1; k++ {
				stack = append(stack, u.ExtraArgs[n.Arg0+k])
			}
		default:
			stack = append(stack, n.Arg0, n.Arg1)
		}
	}
	return vars
}

// ---------- Compile-Time Decimal Literal Scale Inference & Multi-Scale Shared Node Splitting ----------

func resolveUnitDecimals(
	u AlirUnit,
	inputs, outputs []ResolvedField,
	inIdx, outIdx map[string]int,
	ctx *typeCtx,
) (AlirUnit, []int64, []error, error) {
	nNodes := len(u.Nodes)
	hasDec := false
	for _, n := range u.Nodes {
		if n.Opcode == OpDec {
			hasDec = true
			break
		}
	}
	if !hasDec {
		return u, nil, nil, nil
	}

	// 1. Bottom-up node type inference (including TyVec element types and fixed-point propagation of quantifier iteration variable types)
	nodeTy := make([]RType, nNodes)
	boundVarTy := make([]RType, nNodes)
	for pass := 0; pass < 8; pass++ {
		changed := false
		for i, n := range u.Nodes {
			var ty RType
			switch n.Opcode {
			case OpInt:
				ty = RType{Kind: TyInt}
			case OpDec:
				ty = RType{Kind: TyDecLit, Lit: u.StrPool[n.Arg0]}
			case OpStr:
				ty = RType{Kind: TyStr}
			case OpBool:
				ty = RType{Kind: TyBool}
			case OpVar:
				if boundVarTy[i].Kind != "" {
					ty = boundVarTy[i]
				} else {
					name := u.StrPool[n.Arg0]
					if ii, ok := inIdx[name]; ok {
						ty = inputs[ii].Ty
					} else if oi, ok := outIdx[name]; ok {
						ty = outputs[oi].Ty
					}
				}
			case OpGet:
				recT := nodeTy[n.Arg0]
				if recT.Kind == TyRecord {
					fn := u.StrPool[n.Arg2]
					for _, rf := range recT.Fields {
						if rf.Name == fn {
							ty = rf.Ty
							break
						}
					}
				}
			case OpRecordLit:
				tName := u.StrPool[n.Arg2]
				if rt := resolveNamed(tName, Span{}, u.Name, ctx); rt != nil {
					ty = *rt
				}
			case OpVecLit:
				elemRef := parseTypeRefFlat(u.StrPool[n.Arg2], Span{})
				if elemTy := resolveRef(elemRef, "", u.Name, ctx); elemTy != nil {
					ty = RType{Kind: TyVec, Min: int64(n.Arg1), Max: int64(n.Arg1), Elem: elemTy}
				} else {
					ty = RType{Kind: TyVec, Min: int64(n.Arg1), Max: int64(n.Arg1)}
				}
			case OpAt:
				vecT := nodeTy[n.Arg0]
				if vecT.Kind == TyVec && vecT.Elem != nil {
					ty = *vecT.Elem
				}
			case OpVecSum:
				vecT := nodeTy[n.Arg0]
				if vecT.Kind == TyVec && vecT.Elem != nil && vecT.Elem.Kind == TyDecimal {
					ty = *vecT.Elem
				} else {
					ty = RType{Kind: TyInt}
				}
			case OpVecMapSum:
				vecT := nodeTy[n.Arg0]
				if vecT.Kind == TyVec && vecT.Elem != nil && vecT.Elem.Kind == TyRecord {
					fn := u.StrPool[n.Arg2]
					for _, rf := range vecT.Elem.Fields {
						if rf.Name == fn {
							ty = rf.Ty
							break
						}
					}
				}
				if ty.Kind == "" {
					ty = RType{Kind: TyInt}
				}
			case OpForallVec, OpExistsVec:
				ty = RType{Kind: TyBool}
				vecT := nodeTy[n.Arg0]
				if vecT.Kind == TyVec && vecT.Elem != nil {
					varName := u.StrPool[n.Arg2]
					for _, vid := range collectQuantVarNodes(u, n.Arg1, varName) {
						if boundVarTy[vid].Kind != vecT.Elem.Kind || boundVarTy[vid].Scale != vecT.Elem.Scale || boundVarTy[vid].Name != vecT.Elem.Name {
							boundVarTy[vid] = *vecT.Elem
							changed = true
						}
					}
				}
			case OpLet:
				valT := nodeTy[n.Arg0]
				if valT.Kind != "" {
					varName := u.StrPool[n.Arg2]
					for _, vid := range collectQuantVarNodes(u, n.Arg1, varName) {
						if boundVarTy[vid].Kind != valT.Kind || boundVarTy[vid].Scale != valT.Scale || boundVarTy[vid].Name != valT.Name {
							boundVarTy[vid] = valT
							changed = true
						}
					}
				}
				ty = nodeTy[n.Arg1]
			case OpScaleMul, OpAbs, OpPromoteVerified:
				ty = nodeTy[n.Arg0]
			case OpPromoteQuorum:
				ty = nodeTy[u.ExtraArgs[n.Arg0]]
			case OpAdd, OpSub, OpMin, OpMax, OpMulBounded:
				t0, t1 := nodeTy[n.Arg0], nodeTy[n.Arg1]
				if t0.Kind == TyDecimal {
					ty = t0
				} else if t1.Kind == TyDecimal {
					ty = t1
				} else if t0.Kind == TyDecLit || t1.Kind == TyDecLit {
					ty = RType{Kind: TyDecLit}
				} else {
					ty = RType{Kind: TyInt}
				}
			case OpIf:
				t1, t2 := nodeTy[n.Arg1], nodeTy[n.Arg2]
				if t1.Kind == TyDecimal {
					ty = t1
				} else if t2.Kind == TyDecimal {
					ty = t2
				} else if t1.Kind == TyDecLit || t2.Kind == TyDecLit {
					ty = RType{Kind: TyDecLit}
				} else {
					ty = t1
				}
			case OpDate, OpTrim, OpUpper, OpLower:
				ty = RType{Kind: TyStr}
			case OpDateDiff, OpLen, OpBelief, OpDisbelief, OpUncertainty, OpExpectedProb:
				ty = RType{Kind: TyInt}
			case OpOpinion, OpConsensus, OpDecay:
				ty = RType{Kind: TyOpinion}
			default:
				ty = RType{Kind: TyBool}
			}
			if nodeTy[i].Kind != ty.Kind || nodeTy[i].Scale != ty.Scale || nodeTy[i].Name != ty.Name {
				nodeTy[i] = ty
				changed = true
			}
		}
		if !changed {
			break
		}
	}

	// 2. Record the Decimal Scale required for each node (if a single OpDec or pure OpAbs is used at multiple scales, record conflict and split)
	type decSplit struct {
		origID uint32
		scale  int
	}
	type decSplitNode struct {
		node  AlirNode
		scale int
	}
	// Track edges that must be rewritten after offset shifting to point to split nodes
	type edgeRewrite struct {
		kind   uint8 // 0=Arg0, 1=Arg1, 2=Arg2, 3=ExtraArgs, 4=Emit
		index  int   // node index / extraArgs index / emit index
		cloneI uint32
	}
	nodeScale := make([]int, nNodes)
	var splits []decSplitNode
	splitMap := make(map[decSplit]uint32) // (origID, scale) -> cloneIdx (0-based in splits)
	var rewrites []edgeRewrite

	// When a consumer requires a specific scale, schedule a split on OpDec/pure-OpAbs conflict; otherwise propagate downward and record any child split rewrites
	var demandScale func(id uint32, scale int) (uint32, bool)
	demandScale = func(id uint32, scale int) (uint32, bool) {
		if scale <= 0 || int(id) >= len(u.Nodes) {
			return id, false
		}
		n := &u.Nodes[id]
		if n.Opcode == OpDec {
			if nodeScale[id] == 0 || nodeScale[id] == scale {
				nodeScale[id] = scale
				return id, false
			}
			key := decSplit{origID: id, scale: scale}
			if cIdx, ok := splitMap[key]; ok {
				return cIdx, true
			}
			cIdx := uint32(len(splits))
			splits = append(splits, decSplitNode{
				node: AlirNode{
					Opcode:    OpDec,
					Epistemic: n.Epistemic,
					Arg0:      n.Arg0,
				},
				scale: scale,
			})
			splitMap[key] = cIdx
			return cIdx, true
		}
		// If a pure TyDecLit OpAbs is shared across two different scales, split it along with its child OpDec to the front (preserving topological order)
		if n.Opcode == OpAbs && nodeTy[id].Kind == TyDecLit && nodeScale[id] != 0 && nodeScale[id] != scale {
			key := decSplit{origID: id, scale: scale}
			if cIdx, ok := splitMap[key]; ok {
				return cIdx, true
			}
			if nodeTy[n.Arg0].Kind == TyDecLit {
				childID, childSplit := demandScale(n.Arg0, scale)
				if childSplit {
					cIdx := uint32(len(splits))
					splits = append(splits, decSplitNode{
						node: AlirNode{
							Opcode:    OpAbs,
							Epistemic: n.Epistemic,
							Arg0:      childID,
						},
						scale: scale,
					})
					splitMap[key] = cIdx
					return cIdx, true
				}
			}
		}
		// Propagate to decimal operator nodes whose scale is not yet fixed, preserving all child split edge rewrites
		if nodeTy[id].Kind == TyDecLit && nodeScale[id] == 0 {
			nodeScale[id] = scale
		}
		switch n.Opcode {
		case OpAdd, OpSub, OpMin, OpMax, OpMulBounded:
			if nodeTy[n.Arg0].Kind == TyDecLit {
				if cIdx, split := demandScale(n.Arg0, scale); split {
					rewrites = append(rewrites, edgeRewrite{kind: 0, index: int(id), cloneI: cIdx})
				}
			}
			if nodeTy[n.Arg1].Kind == TyDecLit {
				if cIdx, split := demandScale(n.Arg1, scale); split {
					rewrites = append(rewrites, edgeRewrite{kind: 1, index: int(id), cloneI: cIdx})
				}
			}
		case OpLet:
			if nodeTy[n.Arg1].Kind == TyDecLit {
				if cIdx, split := demandScale(n.Arg1, scale); split {
					rewrites = append(rewrites, edgeRewrite{kind: 1, index: int(id), cloneI: cIdx})
				}
			}
		case OpIf:
			if nodeTy[n.Arg1].Kind == TyDecLit {
				if cIdx, split := demandScale(n.Arg1, scale); split {
					rewrites = append(rewrites, edgeRewrite{kind: 1, index: int(id), cloneI: cIdx})
				}
			}
			if nodeTy[n.Arg2].Kind == TyDecLit {
				if cIdx, split := demandScale(n.Arg2, scale); split {
					rewrites = append(rewrites, edgeRewrite{kind: 2, index: int(id), cloneI: cIdx})
				}
			}
		case OpAbs, OpScaleMul, OpPromoteVerified:
			if nodeTy[n.Arg0].Kind == TyDecLit {
				if cIdx, split := demandScale(n.Arg0, scale); split {
					rewrites = append(rewrites, edgeRewrite{kind: 0, index: int(id), cloneI: cIdx})
				}
			}
		case OpPromoteQuorum:
			eaIdx := int(n.Arg0)
			vID := u.ExtraArgs[eaIdx]
			if nodeTy[vID].Kind == TyDecLit {
				if cIdx, split := demandScale(vID, scale); split {
					rewrites = append(rewrites, edgeRewrite{kind: 3, index: eaIdx, cloneI: cIdx})
				}
			}
		}
		return id, false
	}

	applyDemand := func(targetID uint32, scale int, edgeKind uint8, idx int) {
		if cIdx, split := demandScale(targetID, scale); split {
			rewrites = append(rewrites, edgeRewrite{kind: edgeKind, index: idx, cloneI: cIdx})
		}
	}

	// 2a. Propagate Emits target types
	for i, em := range u.Emits {
		if oi, ok := outIdx[em.Field]; ok && outputs[oi].Ty.Kind == TyDecimal {
			if nodeTy[em.NodeID].Kind == TyDecLit {
				applyDemand(em.NodeID, outputs[oi].Ty.Scale, 4, i)
			}
		}
	}

	// 2b. Top-down scan over all nodes to unify scales of sibling decimal operands
	for i := nNodes - 1; i >= 0; i-- {
		n := u.Nodes[i]
		switch n.Opcode {
		case OpLet:
			if nodeTy[n.Arg0].Kind == TyDecLit {
				sc := 0
				for _, vid := range collectQuantVarNodes(u, n.Arg1, u.StrPool[n.Arg2]) {
					if nodeScale[vid] > sc {
						sc = nodeScale[vid]
					}
				}
				if sc == 0 && nodeScale[i] > 0 && nodeTy[n.Arg1].Kind == TyDecLit {
					sc = nodeScale[i]
				}
				if sc > 0 {
					applyDemand(n.Arg0, sc, 0, i)
				}
			}
		case OpEq, OpNe, OpLt, OpLe, OpGt, OpGe, OpAdd, OpSub, OpMin, OpMax:
			t0, t1 := nodeTy[n.Arg0], nodeTy[n.Arg1]
			if t0.Kind == TyDecimal && t1.Kind == TyDecLit {
				applyDemand(n.Arg1, t0.Scale, 1, i)
			} else if t1.Kind == TyDecimal && t0.Kind == TyDecLit {
				applyDemand(n.Arg0, t1.Scale, 0, i)
			} else if t0.Kind == TyDecLit && t1.Kind == TyDecLit {
				sc := max(fracLength(t0.Lit), fracLength(t1.Lit), 1)
				if nodeScale[i] > sc {
					sc = nodeScale[i]
				}
				applyDemand(n.Arg0, sc, 0, i)
				applyDemand(n.Arg1, sc, 1, i)
			}
		case OpIf:
			t1, t2 := nodeTy[n.Arg1], nodeTy[n.Arg2]
			if t1.Kind == TyDecimal && t2.Kind == TyDecLit {
				applyDemand(n.Arg2, t1.Scale, 2, i)
			} else if t2.Kind == TyDecimal && t1.Kind == TyDecLit {
				applyDemand(n.Arg1, t2.Scale, 1, i)
			} else if t1.Kind == TyDecLit && t2.Kind == TyDecLit {
				sc := max(fracLength(t1.Lit), fracLength(t2.Lit), 1)
				if nodeScale[i] > sc {
					sc = nodeScale[i]
				}
				applyDemand(n.Arg1, sc, 1, i)
				applyDemand(n.Arg2, sc, 2, i)
			}
		case OpIn:
			decScale := 0
			litScale := 0
			hasDecLit := false
			for k := uint32(0); k < n.Arg1; k++ {
				t := nodeTy[u.ExtraArgs[n.Arg0+k]]
				if t.Kind == TyDecimal && decScale == 0 {
					decScale = t.Scale
				} else if t.Kind == TyDecLit {
					hasDecLit = true
					if fl := max(fracLength(t.Lit), 1); fl > litScale {
						litScale = fl
					}
				}
			}
			sc := decScale
			if sc == 0 {
				sc = litScale
			}
			if sc > 0 && hasDecLit {
				for k := uint32(0); k < n.Arg1; k++ {
					eaIdx := int(n.Arg0 + k)
					cid := u.ExtraArgs[eaIdx]
					if nodeTy[cid].Kind == TyDecLit {
						applyDemand(cid, sc, 3, eaIdx)
					}
				}
			}
		case OpRecordLit:
			recT := nodeTy[i]
			if recT.Kind == TyRecord {
				fMap := make(map[string]RType, len(recT.Fields))
				for _, rf := range recT.Fields {
					fMap[rf.Name] = rf.Ty
				}
				for k := uint32(0); k < n.Arg1; k++ {
					fn := u.StrPool[u.ExtraArgs[n.Arg0+k*2]]
					eaValIdx := int(n.Arg0 + k*2 + 1)
					vid := u.ExtraArgs[eaValIdx]
					if ft, ok := fMap[fn]; ok && ft.Kind == TyDecimal && nodeTy[vid].Kind == TyDecLit {
						applyDemand(vid, ft.Scale, 3, eaValIdx)
					}
				}
			}
		case OpVecLit:
			vecT := nodeTy[i]
			if vecT.Kind == TyVec && vecT.Elem != nil && vecT.Elem.Kind == TyDecimal {
				for k := uint32(0); k < n.Arg1; k++ {
					eaIdx := int(n.Arg0 + k)
					cid := u.ExtraArgs[eaIdx]
					if nodeTy[cid].Kind == TyDecLit {
						applyDemand(cid, vecT.Elem.Scale, 3, eaIdx)
					}
				}
			}
		}
	}

	// 2c. OpLet deferred scale back-propagation: ensure scale determined inside the body (e.g. OpAdd/OpEq) converges back to the let initializer (including nested lets)
	lastLetScale := make([]int, nNodes)
	for pass := 0; pass < nNodes; pass++ {
		progressed := false
		for i := 0; i < nNodes; i++ {
			n := u.Nodes[i]
			if n.Opcode != OpLet || nodeTy[n.Arg0].Kind != TyDecLit {
				continue
			}
			sc := 0
			for _, vid := range collectQuantVarNodes(u, n.Arg1, u.StrPool[n.Arg2]) {
				if nodeScale[vid] > sc {
					sc = nodeScale[vid]
				}
			}
			if sc == 0 && nodeScale[i] > 0 && nodeTy[n.Arg1].Kind == TyDecLit {
				sc = nodeScale[i]
			}
			if sc > 0 && lastLetScale[i] != sc {
				lastLetScale[i] = sc
				applyDemand(n.Arg0, sc, 0, i)
				progressed = true
			}
		}
		if !progressed {
			break
		}
	}

	// 3. If multi-scale splits occurred, place split OpDec leaves at the front of the array (preserving strict topological order child < parent) and shift old node IDs uniformly
	if len(splits) > 0 {
		shift := uint32(len(splits))
		newNodes := make([]AlirNode, 0, len(splits)+len(u.Nodes))
		newScales := make([]int, 0, len(splits)+len(u.Nodes))
		for _, sp := range splits {
			newNodes = append(newNodes, sp.node)
			newScales = append(newScales, sp.scale)
		}
		for _, n := range u.Nodes {
			shifted := n
			switch n.Opcode {
			case OpInt, OpDec, OpStr, OpBool, OpVar:
			case OpGet, OpVecSum, OpVecMapSum, OpLen, OpNot, OpDate, OpTrim, OpUpper, OpLower, OpAbs, OpBelief, OpDisbelief, OpUncertainty, OpExpectedProb:
				shifted.Arg0 += shift
			case OpScaleMul, OpIf:
				shifted.Arg0 += shift
				shifted.Arg1 += shift
				shifted.Arg2 += shift
			case OpRecordLit:
				for k := uint32(0); k < n.Arg1; k++ {
					u.ExtraArgs[n.Arg0+k*2+1] += shift
				}
			case OpAnd, OpOr, OpIn, OpOpinion, OpPromoteQuorum, OpVecLit:
				for k := uint32(0); k < n.Arg1; k++ {
					u.ExtraArgs[n.Arg0+k] += shift
				}
			default:
				shifted.Arg0 += shift
				shifted.Arg1 += shift
			}
			newNodes = append(newNodes, shifted)
		}
		newScales = append(newScales, nodeScale...)
		for i := range u.Requires {
			u.Requires[i].NodeID += shift
		}
		for i := range u.Emits {
			u.Emits[i].NodeID += shift
		}
		for i := range u.Ensures {
			u.Ensures[i].NodeID += shift
		}
		for _, rw := range rewrites {
			switch rw.kind {
			case 0:
				newNodes[rw.index+int(shift)].Arg0 = rw.cloneI
			case 1:
				newNodes[rw.index+int(shift)].Arg1 = rw.cloneI
			case 2:
				newNodes[rw.index+int(shift)].Arg2 = rw.cloneI
			case 3:
				u.ExtraArgs[rw.index] = rw.cloneI
			case 4:
				u.Emits[rw.index].NodeID = rw.cloneI
			}
		}
		u.Nodes = newNodes
		nodeScale = newScales
	}

	// 4. Pre-convert all OpDec nodes to int64 fixed-point values
	decValues := make([]int64, len(u.Nodes))
	decErrs := make([]error, len(u.Nodes))
	for i, n := range u.Nodes {
		if n.Opcode != OpDec {
			continue
		}
		raw := u.StrPool[n.Arg0]
		sc := nodeScale[i]
		if sc <= 0 {
			sc = max(fracLength(raw), 1)
		}
		v, reason := scaleDecimalRaw(raw, sc)
		if reason != "" {
			decErrs[i] = fmt.Errorf("invalid decimal literal %q: %s", raw, reason)
		} else {
			decValues[i] = v
		}
	}
	return u, decValues, decErrs, nil
}

// ---------- Unboxed Strict Input/Output Validation ----------

func validateVMValueToSlot(raw any, fieldPath string, ty RType, errs *[]string) regSlot {
	push := func(reason string) {
		*errs = append(*errs, fieldPath+":"+reason)
	}
	switch ty.Kind {
	case TyInt:
		v, ok := toInt64Strict(raw)
		if !ok {
			push("not_integer")
			return regSlot{kind: regInt, i64: 0}
		}
		if v < ty.Min || v > ty.Max {
			push("out_of_range")
			return regSlot{kind: regInt, i64: v}
		}
		return regSlot{kind: regInt, i64: v}

	case TyDecimal:
		sc, reason := toDecimalVM(raw, ty.Scale)
		if reason != "" {
			push(reason)
			return regSlot{kind: regInt, i64: 0}
		}
		if sc < ty.Min || sc > ty.Max {
			push("out_of_range")
			return regSlot{kind: regInt, i64: sc}
		}
		return regSlot{kind: regInt, i64: sc}

	case TyStr:
		s, ok := raw.(string)
		if !ok {
			push("not_string")
			return regSlot{kind: regStr, str: ""}
		}
		rLen := int64(utf8.RuneCountInString(s))
		if rLen < ty.Min || rLen > ty.Max {
			push("bad_length")
		}
		return regSlot{kind: regStr, str: s}

	case TyBool:
		b, ok := raw.(bool)
		if !ok {
			push("not_boolean")
			return regSlot{kind: regBool, b: false}
		}
		return regSlot{kind: regBool, b: b}

	case TyDate:
		s, ok := raw.(string)
		if !ok || !isIsoDateVM(s) {
			push("bad_date")
			return regSlot{kind: regStr, str: ""}
		}
		return regSlot{kind: regStr, str: s}

	case TyEnum:
		s, ok := raw.(string)
		if !ok || !slices.Contains(ty.Values, s) {
			push("not_in_enum")
			return regSlot{kind: regStr, str: ""}
		}
		return regSlot{kind: regStr, str: s}

	case TyOpinion:
		var ov OpinionVal
		switch v := raw.(type) {
		case OpinionVal:
			ov = v
		case *OpinionVal:
			if v == nil {
				push("not_opinion")
				return regSlot{kind: regOpinion}
			}
			ov = *v
		case map[string]any:
			bVal, okB := toInt64Strict(v["b"])
			dVal, okD := toInt64Strict(v["d"])
			uVal, okU := toInt64Strict(v["u"])
			aVal, okA := toInt64Strict(v["a"])
			if !okB || !okD || !okU || !okA {
				push("bad_opinion")
				return regSlot{kind: regOpinion}
			}
			var anc uint64
			if rawAnc, hasAnc := v["ancestry"]; hasAnc && rawAnc != nil {
				uAnc, okAnc := toUint64Strict(rawAnc)
				if !okAnc {
					push("bad_opinion")
					return regSlot{kind: regOpinion}
				}
				anc = uAnc
			}
			ov = OpinionVal{B: bVal, D: dVal, U: uVal, A: aVal, Ancestry: anc}
		default:
			push("not_opinion")
			return regSlot{kind: regOpinion}
		}
		if !ov.Valid() {
			push("bad_opinion")
			return regSlot{kind: regOpinion, op: ov}
		}
		return regSlot{kind: regOpinion, op: ov}

	case TyRecord:
		res := validateVMValue(raw, fieldPath, ty, errs)
		if m, ok := res.(map[string]any); ok {
			return regSlot{kind: regRec, rec: m}
		}
		return regSlot{kind: regRec, rec: map[string]any{}}

	case TyVec:
		res := validateVMValue(raw, fieldPath, ty, errs)
		if s, ok := res.([]any); ok {
			return regSlot{kind: regVec, vec: s}
		}
		return regSlot{kind: regVec, vec: []any{}}

	default:
		return anyToRegSlot(raw)
	}
}

func assignDefaultOpinionAncestryRec(val any, ty RType, slotIdx *int) any {
	switch ty.Kind {
	case TyOpinion:
		if ov, ok := val.(OpinionVal); ok {
			if ov.Ancestry == 0 {
				ov.Ancestry = uint64(1) << uint((*slotIdx)%64)
			}
			*slotIdx++
			return ov
		}
		return val
	case TyRecord:
		m, ok := val.(map[string]any)
		if !ok || m == nil {
			return val
		}
		out := make(map[string]any, len(m))
		for k, v := range m {
			out[k] = v
		}
		for _, f := range ty.Fields {
			out[f.Name] = assignDefaultOpinionAncestryRec(out[f.Name], f.Ty, slotIdx)
		}
		return out
	case TyVec:
		if ty.Elem == nil {
			return val
		}
		s, ok := val.([]any)
		if !ok {
			return val
		}
		out := make([]any, len(s))
		for i, elem := range s {
			out[i] = assignDefaultOpinionAncestryRec(elem, *ty.Elem, slotIdx)
		}
		return out
	default:
		return val
	}
}

func validateInputsToSlots(fields []ResolvedField, input map[string]any) ([]regSlot, []string) {
	var errs []string
	slots := make([]regSlot, len(fields))
	opIdx := 0
	for i, f := range fields {
		var raw any
		if input != nil {
			raw = input[f.Name]
		}
		slot := validateVMValueToSlot(raw, f.Name, f.Ty, &errs)
		if f.Ty.Kind == TyOpinion && slot.kind == regOpinion {
			if slot.op.Ancestry == 0 {
				slot.op.Ancestry = uint64(1) << uint(opIdx%64)
			}
			opIdx++
		} else if f.Ty.Kind == TyRecord && slot.kind == regRec {
			if updated, ok := assignDefaultOpinionAncestryRec(slot.rec, f.Ty, &opIdx).(map[string]any); ok {
				slot.rec = updated
			}
		} else if f.Ty.Kind == TyVec && slot.kind == regVec {
			if updated, ok := assignDefaultOpinionAncestryRec(slot.vec, f.Ty, &opIdx).([]any); ok {
				slot.vec = updated
			}
		}
		slots[i] = slot
	}
	return slots, errs
}

func slotToExternal(s regSlot, ty RType) any {
	switch ty.Kind {
	case TyDecimal:
		if s.kind == regInt {
			return float64(s.i64) / float64(pow10(ty.Scale))
		}
		return s.toAny()
	case TyRecord:
		if s.kind == regRec {
			return vmToExternal(s.rec, ty)
		}
		return s.toAny()
	case TyVec:
		if s.kind == regVec {
			return vmToExternal(s.vec, ty)
		}
		return s.toAny()
	default:
		return s.toAny()
	}
}

func validateOutputSlotVM(slot regSlot, externalVal any, fieldPath string, ty RType, errs *[]string) {
	switch ty.Kind {
	case TyDecimal:
		if slot.kind != regInt {
			validateVMValue(externalVal, fieldPath, ty, errs)
			return
		}
		if slot.i64 < ty.Min || slot.i64 > ty.Max {
			*errs = append(*errs, fieldPath+":out_of_range")
		}
	case TyRecord, TyVec:
		validateInternalOutputVM(slot.toAny(), externalVal, fieldPath, ty, errs)
	default:
		validateVMValue(externalVal, fieldPath, ty, errs)
	}
}

// ---------- Flat-Register SSA Linear Execution Engine ----------

func execBytecodeNode(
	bc *CompiledBytecodeUnit,
	id int,
	regs []regSlot,
	inRegs []regSlot,
	outRegs []regSlot,
	useOutputs bool,
	locals []bcLocalBinding,
) {
	n := bc.Unit.Nodes[id]
	switch n.Opcode {
	case OpInt:
		regs[id] = regSlot{kind: regInt, i64: bc.Unit.IntPool[n.Arg0]}

	case OpDec:
		if bc.decErrs != nil && bc.decErrs[id] != nil {
			regs[id] = regSlot{err: bc.decErrs[id]}
		} else {
			regs[id] = regSlot{kind: regInt, i64: bc.decValues[id]}
		}

	case OpStr:
		regs[id] = regSlot{kind: regStr, str: bc.Unit.StrPool[n.Arg0]}

	case OpBool:
		regs[id] = regSlot{kind: regBool, b: n.Flags == 1}

	case OpVar:
		vs := bc.varSlots[id]
		for k := len(locals) - 1; k >= 0; k-- {
			if locals[k].name == vs.name {
				regs[id] = locals[k].val
				return
			}
		}
		if useOutputs && vs.outputIdx >= 0 {
			regs[id] = outRegs[vs.outputIdx]
		} else if vs.inputIdx >= 0 {
			regs[id] = inRegs[vs.inputIdx]
		} else {
			regs[id] = regSlot{err: fmt.Errorf("undefined variable %q", vs.name)}
		}

	case OpEq:
		l, r := regs[n.Arg0], regs[n.Arg1]
		if l.err != nil {
			regs[id] = regSlot{err: l.err}
			return
		}
		if r.err != nil {
			regs[id] = regSlot{err: r.err}
			return
		}
		regs[id] = regSlot{kind: regBool, b: regEqual(l, r)}

	case OpNe:
		l, r := regs[n.Arg0], regs[n.Arg1]
		if l.err != nil {
			regs[id] = regSlot{err: l.err}
			return
		}
		if r.err != nil {
			regs[id] = regSlot{err: r.err}
			return
		}
		regs[id] = regSlot{kind: regBool, b: !regEqual(l, r)}

	case OpLt, OpLe, OpGt, OpGe:
		l, r := regs[n.Arg0], regs[n.Arg1]
		if l.err != nil {
			regs[id] = regSlot{err: l.err}
			return
		}
		if r.err != nil {
			regs[id] = regSlot{err: r.err}
			return
		}
		cmp, err := regCompare(l, r)
		if err != nil {
			regs[id] = regSlot{err: err}
			return
		}
		var res bool
		switch n.Opcode {
		case OpLt:
			res = cmp < 0
		case OpLe:
			res = cmp <= 0
		case OpGt:
			res = cmp > 0
		default:
			res = cmp >= 0
		}
		regs[id] = regSlot{kind: regBool, b: res}

	case OpAdd:
		l, r := regs[n.Arg0], regs[n.Arg1]
		if l.err != nil {
			regs[id] = regSlot{err: l.err}
			return
		}
		if r.err != nil {
			regs[id] = regSlot{err: r.err}
			return
		}
		if l.kind != regInt {
			regs[id] = regSlot{err: fmt.Errorf("expected int64, got %s", l.kind)}
			return
		}
		if r.kind != regInt {
			regs[id] = regSlot{err: fmt.Errorf("expected int64, got %s", r.kind)}
			return
		}
		s, err := checkedAddInt64(l.i64, r.i64)
		if err != nil {
			regs[id] = regSlot{err: err}
			return
		}
		regs[id] = regSlot{kind: regInt, i64: s}

	case OpSub:
		l, r := regs[n.Arg0], regs[n.Arg1]
		if l.err != nil {
			regs[id] = regSlot{err: l.err}
			return
		}
		if r.err != nil {
			regs[id] = regSlot{err: r.err}
			return
		}
		if l.kind != regInt {
			regs[id] = regSlot{err: fmt.Errorf("expected int64, got %s", l.kind)}
			return
		}
		if r.kind != regInt {
			regs[id] = regSlot{err: fmt.Errorf("expected int64, got %s", r.kind)}
			return
		}
		d, err := checkedSubInt64(l.i64, r.i64)
		if err != nil {
			regs[id] = regSlot{err: err}
			return
		}
		regs[id] = regSlot{kind: regInt, i64: d}

	case OpMulBounded:
		l, r := regs[n.Arg0], regs[n.Arg1]
		if l.err != nil {
			regs[id] = regSlot{err: l.err}
			return
		}
		if r.err != nil {
			regs[id] = regSlot{err: r.err}
			return
		}
		if l.kind != regInt {
			regs[id] = regSlot{err: fmt.Errorf("expected int64, got %s", l.kind)}
			return
		}
		if r.kind != regInt {
			regs[id] = regSlot{err: fmt.Errorf("expected int64, got %s", r.kind)}
			return
		}
		p, err := checkedMulInt64(l.i64, r.i64)
		if err != nil {
			regs[id] = regSlot{err: err}
			return
		}
		regs[id] = regSlot{kind: regInt, i64: p}

	case OpMin:
		l, r := regs[n.Arg0], regs[n.Arg1]
		if l.err != nil {
			regs[id] = regSlot{err: l.err}
			return
		}
		if r.err != nil {
			regs[id] = regSlot{err: r.err}
			return
		}
		if l.kind != regInt {
			regs[id] = regSlot{err: fmt.Errorf("expected int64, got %s", l.kind)}
			return
		}
		if r.kind != regInt {
			regs[id] = regSlot{err: fmt.Errorf("expected int64, got %s", r.kind)}
			return
		}
		regs[id] = regSlot{kind: regInt, i64: min(l.i64, r.i64)}

	case OpMax:
		l, r := regs[n.Arg0], regs[n.Arg1]
		if l.err != nil {
			regs[id] = regSlot{err: l.err}
			return
		}
		if r.err != nil {
			regs[id] = regSlot{err: r.err}
			return
		}
		if l.kind != regInt {
			regs[id] = regSlot{err: fmt.Errorf("expected int64, got %s", l.kind)}
			return
		}
		if r.kind != regInt {
			regs[id] = regSlot{err: fmt.Errorf("expected int64, got %s", r.kind)}
			return
		}
		regs[id] = regSlot{kind: regInt, i64: max(l.i64, r.i64)}

	case OpAbs:
		a := regs[n.Arg0]
		if a.err != nil {
			regs[id] = regSlot{err: a.err}
			return
		}
		if a.kind != regInt {
			regs[id] = regSlot{err: fmt.Errorf("expected int64, got %s", a.kind)}
			return
		}
		v, err := checkedAbsInt64(a.i64)
		if err != nil {
			regs[id] = regSlot{err: err}
			return
		}
		regs[id] = regSlot{kind: regInt, i64: v}

	case OpScaleMul:
		v, num, denom := regs[n.Arg0], regs[n.Arg1], regs[n.Arg2]
		if v.err != nil {
			regs[id] = regSlot{err: v.err}
			return
		}
		if num.err != nil {
			regs[id] = regSlot{err: num.err}
			return
		}
		if denom.err != nil {
			regs[id] = regSlot{err: denom.err}
			return
		}
		if v.kind != regInt || num.kind != regInt || denom.kind != regInt {
			regs[id] = regSlot{err: fmt.Errorf("scale_mul expects int64 operands")}
			return
		}
		res, err := scaleMulChecked(v.i64, num.i64, denom.i64, flagToRoundMode(n.Flags))
		if err != nil {
			regs[id] = regSlot{err: err}
			return
		}
		regs[id] = regSlot{kind: regInt, i64: res}

	case OpLen:
		a := regs[n.Arg0]
		if a.err != nil {
			regs[id] = regSlot{err: a.err}
			return
		}
		switch a.kind {
		case regStr:
			regs[id] = regSlot{kind: regInt, i64: int64(utf8.RuneCountInString(a.str))}
		case regVec:
			regs[id] = regSlot{kind: regInt, i64: int64(len(a.vec))}
		default:
			regs[id] = regSlot{err: fmt.Errorf("len expects str or vec, got %s", a.kind)}
		}

	case OpNot:
		a := regs[n.Arg0]
		if a.err != nil {
			regs[id] = regSlot{err: a.err}
			return
		}
		if a.kind != regBool {
			regs[id] = regSlot{err: fmt.Errorf("expected bool, got %s", a.kind)}
			return
		}
		regs[id] = regSlot{kind: regBool, b: !a.b}

	case OpImp:
		lhs := regs[n.Arg0]
		if lhs.err != nil {
			regs[id] = regSlot{err: lhs.err}
			return
		}
		if lhs.kind != regBool {
			regs[id] = regSlot{err: fmt.Errorf("expected bool, got %s", lhs.kind)}
			return
		}
		if !lhs.b {
			regs[id] = regSlot{kind: regBool, b: true}
			return
		}
		rhs := regs[n.Arg1]
		if rhs.err != nil {
			regs[id] = regSlot{err: rhs.err}
			return
		}
		if rhs.kind != regBool {
			regs[id] = regSlot{err: fmt.Errorf("expected bool, got %s", rhs.kind)}
			return
		}
		regs[id] = regSlot{kind: regBool, b: rhs.b}

	case OpAnd:
		// Strict left-to-right short-circuit evaluation: propagate prior errors immediately, never swallow fatal errors (e.g. E_OPINION_SIMPLEX)
		extra := bc.Unit.ExtraArgs
		for k := uint32(0); k < n.Arg1; k++ {
			a := regs[extra[n.Arg0+k]]
			if a.err != nil {
				regs[id] = regSlot{err: a.err}
				return
			}
			if a.kind != regBool {
				regs[id] = regSlot{err: fmt.Errorf("expected bool, got %s", a.kind)}
				return
			}
			if !a.b {
				regs[id] = regSlot{kind: regBool, b: false}
				return
			}
		}
		regs[id] = regSlot{kind: regBool, b: true}

	case OpOr:
		// Strict left-to-right short-circuit evaluation: propagate prior errors immediately, never swallow fatal errors (e.g. E_OPINION_SIMPLEX)
		extra := bc.Unit.ExtraArgs
		for k := uint32(0); k < n.Arg1; k++ {
			a := regs[extra[n.Arg0+k]]
			if a.err != nil {
				regs[id] = regSlot{err: a.err}
				return
			}
			if a.kind != regBool {
				regs[id] = regSlot{err: fmt.Errorf("expected bool, got %s", a.kind)}
				return
			}
			if a.b {
				regs[id] = regSlot{kind: regBool, b: true}
				return
			}
		}
		regs[id] = regSlot{kind: regBool, b: false}

	case OpIf:
		cond := regs[n.Arg0]
		if cond.err != nil {
			regs[id] = regSlot{err: cond.err}
			return
		}
		if cond.kind != regBool {
			regs[id] = regSlot{err: fmt.Errorf("expected bool, got %s", cond.kind)}
			return
		}
		if cond.b {
			regs[id] = regs[n.Arg1]
		} else {
			regs[id] = regs[n.Arg2]
		}

	case OpDate:
		a := regs[n.Arg0]
		if a.err != nil {
			regs[id] = regSlot{err: a.err}
			return
		}
		if a.kind != regStr {
			regs[id] = regSlot{err: fmt.Errorf("expected string, got %s", a.kind)}
			return
		}
		if !isIsoDateVM(a.str) {
			regs[id] = regSlot{err: fmt.Errorf("invalid date literal %q", a.str)}
			return
		}
		regs[id] = regSlot{kind: regStr, str: a.str}

	case OpTrim:
		a := regs[n.Arg0]
		if a.err != nil {
			regs[id] = regSlot{err: a.err}
			return
		}
		if a.kind != regStr {
			regs[id] = regSlot{err: fmt.Errorf("expected string, got %s", a.kind)}
			return
		}
		regs[id] = regSlot{kind: regStr, str: strings.TrimSpace(a.str)}

	case OpUpper:
		a := regs[n.Arg0]
		if a.err != nil {
			regs[id] = regSlot{err: a.err}
			return
		}
		if a.kind != regStr {
			regs[id] = regSlot{err: fmt.Errorf("expected string, got %s", a.kind)}
			return
		}
		regs[id] = regSlot{kind: regStr, str: strings.ToUpper(a.str)}

	case OpLower:
		a := regs[n.Arg0]
		if a.err != nil {
			regs[id] = regSlot{err: a.err}
			return
		}
		if a.kind != regStr {
			regs[id] = regSlot{err: fmt.Errorf("expected string, got %s", a.kind)}
			return
		}
		regs[id] = regSlot{kind: regStr, str: strings.ToLower(a.str)}

	case OpDateDiff:
		a, b := regs[n.Arg0], regs[n.Arg1]
		if a.err != nil {
			regs[id] = regSlot{err: a.err}
			return
		}
		if b.err != nil {
			regs[id] = regSlot{err: b.err}
			return
		}
		if a.kind != regStr {
			regs[id] = regSlot{err: fmt.Errorf("expected string, got %s", a.kind)}
			return
		}
		if b.kind != regStr {
			regs[id] = regSlot{err: fmt.Errorf("expected string, got %s", b.kind)}
			return
		}
		regs[id] = regSlot{kind: regInt, i64: IsoToDay(a.str) - IsoToDay(b.str)}

	case OpIn:
		extra := bc.Unit.ExtraArgs
		target := regs[extra[n.Arg0]]
		if target.err != nil {
			regs[id] = regSlot{err: target.err}
			return
		}
		for k := uint32(1); k < n.Arg1; k++ {
			cand := regs[extra[n.Arg0+k]]
			if cand.err != nil {
				regs[id] = regSlot{err: cand.err}
				return
			}
			if regEqual(target, cand) {
				regs[id] = regSlot{kind: regBool, b: true}
				return
			}
		}
		regs[id] = regSlot{kind: regBool, b: false}

	case OpGet:
		rec := regs[n.Arg0]
		if rec.err != nil {
			regs[id] = regSlot{err: rec.err}
			return
		}
		if rec.kind != regRec || rec.rec == nil {
			regs[id] = regSlot{err: fmt.Errorf("get expects record, got %s", rec.kind)}
			return
		}
		fn := bc.Unit.StrPool[n.Arg2]
		fv, exists := rec.rec[fn]
		if !exists {
			regs[id] = regSlot{err: fmt.Errorf("record missing field %q", fn)}
			return
		}
		regs[id] = anyToRegSlot(fv)

	case OpRecordLit:
		extra := bc.Unit.ExtraArgs
		rec := make(map[string]any, n.Arg1)
		for k := uint32(0); k < n.Arg1; k++ {
			fn := bc.Unit.StrPool[extra[n.Arg0+k*2]]
			val := regs[extra[n.Arg0+k*2+1]]
			if val.err != nil {
				regs[id] = regSlot{err: val.err}
				return
			}
			rec[fn] = val.toAny()
		}
		regs[id] = regSlot{kind: regRec, rec: rec}

	case OpOpinion:
		extra := bc.Unit.ExtraArgs
		bR := regs[extra[n.Arg0]]
		dR := regs[extra[n.Arg0+1]]
		uR := regs[extra[n.Arg0+2]]
		aR := regs[extra[n.Arg0+3]]
		for _, r := range [...]regSlot{bR, dR, uR, aR} {
			if r.err != nil {
				regs[id] = regSlot{err: r.err}
				return
			}
			if r.kind != regInt {
				regs[id] = regSlot{err: fmt.Errorf("expected int64, got %s", r.kind)}
				return
			}
		}
		ov := OpinionVal{B: bR.i64, D: dR.i64, U: uR.i64, A: aR.i64}
		if !ov.Valid() {
			regs[id] = regSlot{err: fmt.Errorf("E_OPINION_SIMPLEX: invalid opinion (%d, %d, %d, %d)", ov.B, ov.D, ov.U, ov.A)}
			return
		}
		regs[id] = regSlot{kind: regOpinion, op: ov}

	case OpBelief:
		a := regs[n.Arg0]
		if a.err != nil {
			regs[id] = regSlot{err: a.err}
			return
		}
		if a.kind != regOpinion {
			regs[id] = regSlot{err: fmt.Errorf("expected opinion, got %s", a.kind)}
			return
		}
		regs[id] = regSlot{kind: regInt, i64: a.op.B}

	case OpDisbelief:
		a := regs[n.Arg0]
		if a.err != nil {
			regs[id] = regSlot{err: a.err}
			return
		}
		if a.kind != regOpinion {
			regs[id] = regSlot{err: fmt.Errorf("expected opinion, got %s", a.kind)}
			return
		}
		regs[id] = regSlot{kind: regInt, i64: a.op.D}

	case OpUncertainty:
		a := regs[n.Arg0]
		if a.err != nil {
			regs[id] = regSlot{err: a.err}
			return
		}
		if a.kind != regOpinion {
			regs[id] = regSlot{err: fmt.Errorf("expected opinion, got %s", a.kind)}
			return
		}
		regs[id] = regSlot{kind: regInt, i64: a.op.U}

	case OpExpectedProb:
		a := regs[n.Arg0]
		if a.err != nil {
			regs[id] = regSlot{err: a.err}
			return
		}
		if a.kind != regOpinion {
			regs[id] = regSlot{err: fmt.Errorf("expected opinion, got %s", a.kind)}
			return
		}
		regs[id] = regSlot{kind: regInt, i64: a.op.ExpectedProb()}

	case OpConsensus:
		w1, w2 := regs[n.Arg0], regs[n.Arg1]
		if w1.err != nil {
			regs[id] = regSlot{err: w1.err}
			return
		}
		if w2.err != nil {
			regs[id] = regSlot{err: w2.err}
			return
		}
		if w1.kind != regOpinion {
			regs[id] = regSlot{err: fmt.Errorf("expected opinion, got %s", w1.kind)}
			return
		}
		if w2.kind != regOpinion {
			regs[id] = regSlot{err: fmt.Errorf("expected opinion, got %s", w2.kind)}
			return
		}
		fused, err := OpinionConsensus(w1.op, w2.op)
		if err != nil {
			regs[id] = regSlot{err: err}
			return
		}
		regs[id] = regSlot{kind: regOpinion, op: fused}

	case OpDecay:
		w, f := regs[n.Arg0], regs[n.Arg1]
		if w.err != nil {
			regs[id] = regSlot{err: w.err}
			return
		}
		if f.err != nil {
			regs[id] = regSlot{err: f.err}
			return
		}
		if w.kind != regOpinion {
			regs[id] = regSlot{err: fmt.Errorf("expected opinion, got %s", w.kind)}
			return
		}
		if f.kind != regInt {
			regs[id] = regSlot{err: fmt.Errorf("expected int64, got %s", f.kind)}
			return
		}
		regs[id] = regSlot{kind: regOpinion, op: OpinionDecay(w.op, f.i64)}

	case OpPromoteQuorum:
		extra := bc.Unit.ExtraArgs
		valID := extra[n.Arg0]
		opR := regs[extra[n.Arg0+1]]
		minBR := regs[extra[n.Arg0+2]]
		maxUR := regs[extra[n.Arg0+3]]
		if opR.err != nil {
			regs[id] = regSlot{err: opR.err}
			return
		}
		if opR.kind != regOpinion {
			regs[id] = regSlot{err: fmt.Errorf("expected opinion, got %s", opR.kind)}
			return
		}
		if minBR.err != nil {
			regs[id] = regSlot{err: minBR.err}
			return
		}
		if minBR.kind != regInt {
			regs[id] = regSlot{err: fmt.Errorf("expected int64, got %s", minBR.kind)}
			return
		}
		if maxUR.err != nil {
			regs[id] = regSlot{err: maxUR.err}
			return
		}
		if maxUR.kind != regInt {
			regs[id] = regSlot{err: fmt.Errorf("expected int64, got %s", maxUR.kind)}
			return
		}
		if opR.op.B < minBR.i64 || opR.op.U > maxUR.i64 {
			regs[id] = regSlot{err: fmt.Errorf("E_UNPROVEN_PROMOTION_GATE: promote_quorum threshold not met (belief=%d<%d or uncertainty=%d>%d)", opR.op.B, minBR.i64, opR.op.U, maxUR.i64)}
			return
		}
		regs[id] = regs[valID]

	case OpPromoteVerified:
		guard := regs[n.Arg1]
		if guard.err != nil {
			regs[id] = regSlot{err: guard.err}
			return
		}
		if guard.kind != regBool {
			regs[id] = regSlot{err: fmt.Errorf("expected bool, got %s", guard.kind)}
			return
		}
		if !guard.b {
			regs[id] = regSlot{err: fmt.Errorf("E_UNPROVEN_PROMOTION_GATE: promote_verified guard evaluated to false")}
			return
		}
		regs[id] = regs[n.Arg0]

	case OpVecLit:
		extra := bc.Unit.ExtraArgs
		elems := make([]any, n.Arg1)
		for k := uint32(0); k < n.Arg1; k++ {
			el := regs[extra[n.Arg0+k]]
			if el.err != nil {
				regs[id] = regSlot{err: el.err}
				return
			}
			elems[k] = el.toAny()
		}
		regs[id] = regSlot{kind: regVec, vec: elems}

	case OpAt:
		v, idx := regs[n.Arg0], regs[n.Arg1]
		if v.err != nil {
			regs[id] = regSlot{err: v.err}
			return
		}
		if idx.err != nil {
			regs[id] = regSlot{err: idx.err}
			return
		}
		if v.kind != regVec {
			regs[id] = regSlot{err: fmt.Errorf("at expects vec, got %s", v.kind)}
			return
		}
		if idx.kind != regInt {
			regs[id] = regSlot{err: fmt.Errorf("at index expects int64, got %s", idx.kind)}
			return
		}
		if idx.i64 < 0 || idx.i64 >= int64(len(v.vec)) {
			regs[id] = regSlot{err: fmt.Errorf("E_INDEX_OUT_OF_BOUNDS: index %d out of bounds for vec length %d", idx.i64, len(v.vec))}
			return
		}
		regs[id] = anyToRegSlot(v.vec[idx.i64])

	case OpVecSum:
		v := regs[n.Arg0]
		if v.err != nil {
			regs[id] = regSlot{err: v.err}
			return
		}
		if v.kind != regVec {
			regs[id] = regSlot{err: fmt.Errorf("vec_sum expects vec, got %s", v.kind)}
			return
		}
		var sum int64
		for _, el := range v.vec {
			nVal, ok := el.(int64)
			if !ok {
				nVal, ok = toInt64Strict(el)
				if !ok {
					regs[id] = regSlot{err: fmt.Errorf("vec_sum expects int64/decimal elements, got %T", el)}
					return
				}
			}
			var err error
			sum, err = checkedAddInt64(sum, nVal)
			if err != nil {
				regs[id] = regSlot{err: err}
				return
			}
		}
		regs[id] = regSlot{kind: regInt, i64: sum}

	case OpVecMapSum:
		v := regs[n.Arg0]
		if v.err != nil {
			regs[id] = regSlot{err: v.err}
			return
		}
		if v.kind != regVec {
			regs[id] = regSlot{err: fmt.Errorf("vec_map_sum expects vec, got %s", v.kind)}
			return
		}
		fn := bc.Unit.StrPool[n.Arg2]
		var sum int64
		for _, el := range v.vec {
			rec, ok := el.(map[string]any)
			if !ok || rec == nil {
				regs[id] = regSlot{err: fmt.Errorf("vec_map_sum expects record elements, got %T", el)}
				return
			}
			fv, exists := rec[fn]
			if !exists {
				regs[id] = regSlot{err: fmt.Errorf("record missing field %q", fn)}
				return
			}
			nVal, ok := fv.(int64)
			if !ok {
				nVal, ok = toInt64Strict(fv)
				if !ok {
					regs[id] = regSlot{err: fmt.Errorf("vec_map_sum field %q expects int64/decimal, got %T", fn, fv)}
					return
				}
			}
			var err error
			sum, err = checkedAddInt64(sum, nVal)
			if err != nil {
				regs[id] = regSlot{err: err}
				return
			}
		}
		regs[id] = regSlot{kind: regInt, i64: sum}

	case OpLet:
		v := regs[n.Arg0]
		if v.err != nil {
			regs[id] = regSlot{err: v.err}
			return
		}
		varName := bc.Unit.StrPool[n.Arg2]
		bodyID := int(n.Arg1)
		bodyNodes := bc.quantBodyNodes[id]
		subRegs := make([]regSlot, bodyID+1)
		childLocals := make([]bcLocalBinding, len(locals)+1)
		copy(childLocals, locals)
		childLocals[len(locals)] = bcLocalBinding{name: varName, val: v}
		for _, nid := range bodyNodes {
			execBytecodeNode(bc, nid, subRegs, inRegs, outRegs, useOutputs, childLocals)
		}
		regs[id] = subRegs[bodyID]

	case OpForallVec, OpExistsVec:
		v := regs[n.Arg0]
		if v.err != nil {
			regs[id] = regSlot{err: v.err}
			return
		}
		if v.kind != regVec {
			regs[id] = regSlot{err: fmt.Errorf("%s expects vec, got %s", opToName[n.Opcode], v.kind)}
			return
		}
		isForall := n.Opcode == OpForallVec
		if len(v.vec) == 0 {
			regs[id] = regSlot{kind: regBool, b: isForall}
			return
		}
		varName := bc.Unit.StrPool[n.Arg2]
		bodyID := int(n.Arg1)
		bodyNodes := bc.quantBodyNodes[id]
		subRegs := make([]regSlot, bodyID+1)
		childLocals := make([]bcLocalBinding, len(locals)+1)
		copy(childLocals, locals)
		childLocals[len(locals)].name = varName
		for _, el := range v.vec {
			childLocals[len(locals)].val = anyToRegSlot(el)
			for _, nid := range bodyNodes {
				execBytecodeNode(bc, nid, subRegs, inRegs, outRegs, useOutputs, childLocals)
			}
			res := subRegs[bodyID]
			if res.err != nil {
				regs[id] = regSlot{err: res.err}
				return
			}
			if res.kind != regBool {
				regs[id] = regSlot{err: fmt.Errorf("%s body expects bool, got %s", opToName[n.Opcode], res.kind)}
				return
			}
			if isForall && !res.b {
				regs[id] = regSlot{kind: regBool, b: false}
				return
			}
			if !isForall && res.b {
				regs[id] = regSlot{kind: regBool, b: true}
				return
			}
		}
		regs[id] = regSlot{kind: regBool, b: isForall}

	default:
		regs[id] = regSlot{err: fmt.Errorf("unsupported ALIR opcode %d", n.Opcode)}
	}
}

func checkBytecodeClauses(clauses []AlirClauseRef, regs []regSlot) []string {
	var errs []string
	for _, cl := range clauses {
		s := regs[cl.NodeID]
		if s.err != nil {
			errs = append(errs, s.err.Error())
		} else if s.kind != regBool {
			errs = append(errs, fmt.Sprintf("expected bool, got %s", s.kind))
		} else if !s.b {
			errs = append(errs, cl.Code)
		}
	}
	return errs
}

// ExecBytecodeRule executes a rule or memory unit in the flat-register SSA bytecode VM,
// maintaining 100% bit-identical semantics with EvalRuleVM / EvalMemoryVM.
func ExecBytecodeRule(bc *CompiledBytecodeUnit, input map[string]any) VMEvalResult {
	if bc == nil {
		return VMEvalResult{Ok: false, Errors: []string{"nil_bytecode_unit"}}
	}
	inRegs, errs := validateInputsToSlots(bc.Inputs, input)
	if len(errs) > 0 {
		return VMEvalResult{Ok: false, Errors: errs}
	}
	nNodes := len(bc.Unit.Nodes)
	regs := make([]regSlot, nNodes)
	for i := 0; i < nNodes; i++ {
		if bc.nodePhase[i] != bcPhaseUnused {
			execBytecodeNode(bc, i, regs, inRegs, nil, false, nil)
		}
	}
	if reqErrs := checkBytecodeClauses(bc.Unit.Requires, regs); len(reqErrs) > 0 {
		return VMEvalResult{Ok: false, Errors: reqErrs}
	}
	return VMEvalResult{Ok: true}
}

// ExecBytecodeTransform executes a transform unit in the flat-register SSA bytecode VM,
// running input validation, require checks, linear emit evaluation, output bounds validation, and ensures checks with 100% bit-identical semantics to EvalTransformVM.
func ExecBytecodeTransform(bc *CompiledBytecodeUnit, input map[string]any) VMTransformResult {
	if bc == nil {
		return VMTransformResult{Ok: false, Errors: []string{"nil_bytecode_unit"}}
	}
	if bc.Kind != "transform" {
		return VMTransformResult{Ok: false, Errors: []string{"unknown_transform:" + bc.Name}}
	}
	inRegs, errs := validateInputsToSlots(bc.Inputs, input)
	if len(errs) > 0 {
		return VMTransformResult{Ok: false, Errors: errs}
	}

	nNodes := len(bc.Unit.Nodes)
	regs := make([]regSlot, nNodes)

	// Phase 1: evaluate Require phase nodes and check preconditions
	if bc.contiguous {
		for i := 0; i < bc.reqEnd; i++ {
			execBytecodeNode(bc, i, regs, inRegs, nil, false, nil)
		}
	} else {
		for i := 0; i < nNodes; i++ {
			if bc.nodePhase[i] == bcPhaseReq {
				execBytecodeNode(bc, i, regs, inRegs, nil, false, nil)
			}
		}
	}
	if reqErrs := checkBytecodeClauses(bc.Unit.Requires, regs); len(reqErrs) > 0 {
		return VMTransformResult{Ok: false, Errors: reqErrs}
	}

	// Phase 2: evaluate Emit phase nodes and collect internal and external outputs
	if bc.contiguous {
		for i := bc.reqEnd; i < bc.emitEnd; i++ {
			execBytecodeNode(bc, i, regs, inRegs, nil, false, nil)
		}
	} else {
		for i := 0; i < nNodes; i++ {
			if bc.nodePhase[i] == bcPhaseEmit {
				execBytecodeNode(bc, i, regs, inRegs, nil, false, nil)
			}
		}
	}

	outRegs := make([]regSlot, len(bc.Outputs))
	externalOut := make(map[string]any, len(bc.Unit.Emits))
	var emitErrs []string
	for i, em := range bc.Unit.Emits {
		slot := regs[em.NodeID]
		if slot.err != nil {
			emitErrs = append(emitErrs, slot.err.Error())
			continue
		}
		oi := bc.emitOutIdx[i]
		if oi >= 0 {
			outRegs[oi] = slot
			externalOut[em.Field] = slotToExternal(slot, bc.Outputs[oi].Ty)
		} else {
			externalOut[em.Field] = slot.toAny()
		}
	}
	if len(emitErrs) > 0 {
		return VMTransformResult{Ok: false, Errors: emitErrs}
	}

	// Phase 3: strictly validate all output types and bounds
	var outErrs []string
	for i, f := range bc.Outputs {
		validateOutputSlotVM(outRegs[i], externalOut[f.Name], "output:"+f.Name, f.Ty, &outErrs)
	}
	if len(outErrs) > 0 {
		return VMTransformResult{Ok: false, Errors: outErrs}
	}

	// Phase 4: check Ensures postconditions (output fields automatically shadow same-named variable slots)
	if len(bc.Unit.Ensures) > 0 {
		if bc.shadowedOutput {
			ensRegs := make([]regSlot, nNodes)
			for i := 0; i < nNodes; i++ {
				if bc.ensureMask[i] {
					execBytecodeNode(bc, i, ensRegs, inRegs, outRegs, true, nil)
				}
			}
			if ensErrs := checkBytecodeClauses(bc.Unit.Ensures, ensRegs); len(ensErrs) > 0 {
				return VMTransformResult{Ok: false, Errors: ensErrs}
			}
		} else if bc.contiguous {
			for i := bc.emitEnd; i < nNodes; i++ {
				if bc.nodePhase[i] == bcPhaseEnsure {
					execBytecodeNode(bc, i, regs, inRegs, outRegs, true, nil)
				}
			}
			if ensErrs := checkBytecodeClauses(bc.Unit.Ensures, regs); len(ensErrs) > 0 {
				return VMTransformResult{Ok: false, Errors: ensErrs}
			}
		} else {
			for i := 0; i < nNodes; i++ {
				if bc.nodePhase[i] == bcPhaseEnsure {
					execBytecodeNode(bc, i, regs, inRegs, outRegs, true, nil)
				}
			}
			if ensErrs := checkBytecodeClauses(bc.Unit.Ensures, regs); len(ensErrs) > 0 {
				return VMTransformResult{Ok: false, Errors: ensErrs}
			}
		}
	}

	return VMTransformResult{Ok: true, Value: externalOut}
}
