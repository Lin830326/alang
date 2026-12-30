package alang

import (
	"bytes"
	"compress/flate"
	"crypto/sha256"
	"encoding/binary"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"sort"
)

const (
	albcMagic          = "ALBC"
	albcVersion        = uint16(2)
	albcFlagCompressed = uint16(0x0001)
	albcFlagHasWorlds  = uint16(0x0002)
	albcHeaderSize     = 44
	albcMaxDecompSize  = 64 << 20 // 64 MiB safety cap to prevent decompression bombs
)

// Compact single-byte tag table for TypeKind.
const (
	albcTyCustom  uint8 = 0
	albcTyInt     uint8 = 1
	albcTyDecimal uint8 = 2
	albcTyStr     uint8 = 3
	albcTyBool    uint8 = 4
	albcTyDate    uint8 = 5
	albcTyEnum    uint8 = 6
	albcTyStrLit  uint8 = 7
	albcTyDecLit  uint8 = 8
	albcTyRecord  uint8 = 9
	albcTyVec     uint8 = 10
	albcTyOpinion uint8 = 11
)

// Single-byte tag tables for AlirUnit.Kind and ProtoNode.Kind.
const (
	albcUnitRule      uint8 = 0
	albcUnitTransform uint8 = 1
	albcUnitMemory    uint8 = 2
	albcUnitCustom    uint8 = 255

	albcProtoCustom uint8 = 0
	albcProtoStep   uint8 = 1
	albcProtoChoice uint8 = 2
	albcProtoLoopTo uint8 = 3
)

func typeKindToByte(k TypeKind) uint8 {
	switch k {
	case TyInt:
		return albcTyInt
	case TyDecimal:
		return albcTyDecimal
	case TyStr:
		return albcTyStr
	case TyBool:
		return albcTyBool
	case TyDate:
		return albcTyDate
	case TyEnum:
		return albcTyEnum
	case TyStrLit:
		return albcTyStrLit
	case TyDecLit:
		return albcTyDecLit
	case TyRecord:
		return albcTyRecord
	case TyVec:
		return albcTyVec
	case TyOpinion:
		return albcTyOpinion
	default:
		return albcTyCustom
	}
}

func byteToTypeKind(b uint8) (TypeKind, bool) {
	switch b {
	case albcTyInt:
		return TyInt, true
	case albcTyDecimal:
		return TyDecimal, true
	case albcTyStr:
		return TyStr, true
	case albcTyBool:
		return TyBool, true
	case albcTyDate:
		return TyDate, true
	case albcTyEnum:
		return TyEnum, true
	case albcTyStrLit:
		return TyStrLit, true
	case albcTyDecLit:
		return TyDecLit, true
	case albcTyRecord:
		return TyRecord, true
	case albcTyVec:
		return TyVec, true
	case albcTyOpinion:
		return TyOpinion, true
	default:
		return "", false
	}
}

// ---------- Zero-JSON Deterministic Binary Encoder ----------

type albcEncoder struct {
	pool   []string
	strMap map[string]uint32
	buf    bytes.Buffer
	tmp    [binary.MaxVarintLen64]byte
}

func newAlbcEncoder() *albcEncoder {
	// Index 0 is permanently reserved for the empty string "", avoiding duplicate writes
	return &albcEncoder{
		pool:   []string{""},
		strMap: map[string]uint32{"": 0},
	}
}

func (e *albcEncoder) intern(s string) uint32 {
	if id, ok := e.strMap[s]; ok {
		return id
	}
	id := uint32(len(e.pool))
	e.pool = append(e.pool, s)
	e.strMap[s] = id
	return id
}

func (e *albcEncoder) writeByte(b uint8) {
	_ = e.buf.WriteByte(b)
}

func (e *albcEncoder) writeUvarint(v uint64) {
	n := binary.PutUvarint(e.tmp[:], v)
	_, _ = e.buf.Write(e.tmp[:n])
}

func (e *albcEncoder) writeVarint(v int64) {
	n := binary.PutVarint(e.tmp[:], v)
	_, _ = e.buf.Write(e.tmp[:n])
}

func (e *albcEncoder) writeStr(s string) {
	e.writeUvarint(uint64(e.intern(s)))
}

func (e *albcEncoder) writeStrSlice(ss []string) {
	e.writeUvarint(uint64(len(ss)))
	for _, s := range ss {
		e.writeStr(s)
	}
}

func (e *albcEncoder) writeTypeRef(ref TypeRef) {
	// flags: bit7=IsNamed, bit6=ExplicitEpistemic, bits0..5=Epistemic
	flags := uint8(ref.Epistemic) & 0x3F
	if ref.IsNamed {
		flags |= 0x80
	}
	if ref.ExplicitEpistemic {
		flags |= 0x40
	}
	e.writeByte(flags)
	if ref.IsNamed {
		e.writeStr(ref.Name)
		return
	}
	s := ref.Spec
	kb := typeKindToByte(s.Kind)
	e.writeByte(kb)
	switch kb {
	case albcTyInt, albcTyStr:
		e.writeVarint(s.Min)
		e.writeVarint(s.Max)
	case albcTyDecimal:
		e.writeStr(s.MinRaw)
		e.writeStr(s.MaxRaw)
		e.writeUvarint(uint64(s.Scale))
	case albcTyBool, albcTyDate, albcTyOpinion, albcTyStrLit, albcTyDecLit:
		// No extra fields
	case albcTyEnum:
		e.writeStrSlice(s.Values)
	case albcTyVec:
		e.writeVarint(s.Min)
		e.writeVarint(s.Max)
		if s.Elem != nil {
			e.writeByte(1)
			e.writeTypeRef(*s.Elem)
		} else {
			e.writeByte(0)
		}
	case albcTyRecord:
		e.writeUvarint(uint64(len(s.Fields)))
		for _, f := range s.Fields {
			e.writeStr(f.Name)
			e.writeTypeRef(f.Type)
		}
	default:
		e.writeStr(string(s.Kind))
	}
}

func (e *albcEncoder) writeInputDecls(decls []InputDecl) {
	e.writeUvarint(uint64(len(decls)))
	for _, d := range decls {
		e.writeStr(d.Name)
		epFlags := uint8(d.Epistemic) & 0x7F
		if d.ExplicitEpistemic {
			epFlags |= 0x80
		}
		e.writeByte(epFlags)
		e.writeTypeRef(d.Type)
	}
}

func (e *albcEncoder) writeClauseRefs(refs []AlirClauseRef) {
	e.writeUvarint(uint64(len(refs)))
	for _, r := range refs {
		e.writeUvarint(uint64(r.NodeID))
		e.writeStr(r.Code)
		e.writeStr(r.Note)
		e.writeStr(r.Author)
	}
}

func (e *albcEncoder) writeUnit(u AlirUnit) {
	switch u.Kind {
	case "rule":
		e.writeByte(albcUnitRule)
	case "transform":
		e.writeByte(albcUnitTransform)
	case "memory":
		e.writeByte(albcUnitMemory)
	default:
		e.writeByte(albcUnitCustom)
		e.writeStr(u.Kind)
	}
	e.writeStr(u.Name)
	if u.Kind == "memory" || u.Epoch != 0 || u.ParentHash != "" || u.Evolution != "" {
		e.writeByte(1)
		e.writeVarint(u.Epoch)
		e.writeStr(u.ParentHash)
		e.writeStr(u.Evolution)
	} else {
		e.writeByte(0)
	}

	e.writeInputDecls(u.Inputs)
	e.writeInputDecls(u.Outputs)

	// Constant and auxiliary index pools
	e.writeUvarint(uint64(len(u.IntPool)))
	for _, v := range u.IntPool {
		e.writeVarint(v)
	}
	e.writeStrSlice(u.StrPool)
	e.writeStrSlice(u.FieldNames)
	e.writeUvarint(uint64(len(u.ExtraArgs)))
	for _, a := range u.ExtraArgs {
		e.writeUvarint(uint64(a))
	}

	// 16-byte fixed-width AlirNode binary section
	e.writeUvarint(uint64(len(u.Nodes)))
	var nodeBuf [16]byte
	for _, n := range u.Nodes {
		binary.LittleEndian.PutUint16(nodeBuf[0:2], uint16(n.Opcode))
		nodeBuf[2] = uint8(n.Epistemic)
		nodeBuf[3] = n.Flags
		binary.LittleEndian.PutUint32(nodeBuf[4:8], n.Arg0)
		binary.LittleEndian.PutUint32(nodeBuf[8:12], n.Arg1)
		binary.LittleEndian.PutUint32(nodeBuf[12:16], n.Arg2)
		_, _ = e.buf.Write(nodeBuf[:])
	}

	e.writeClauseRefs(u.Requires)
	e.writeUvarint(uint64(len(u.Emits)))
	for _, em := range u.Emits {
		e.writeStr(em.Field)
		e.writeUvarint(uint64(em.NodeID))
	}
	e.writeClauseRefs(u.Ensures)
}

func (e *albcEncoder) writeBudgets(budgets []BudgetDecl) {
	e.writeUvarint(uint64(len(budgets)))
	for _, b := range budgets {
		e.writeStr(b.Name)
		e.writeVarint(b.Limit)
	}
}

func (e *albcEncoder) writeFlow(fl FlowDecl) {
	e.writeStr(fl.Name)
	e.writeStrSlice(fl.States)
	e.writeStr(fl.Start)
	e.writeStrSlice(fl.Ends)
	e.writeStrSlice(fl.Effects)
	e.writeStrSlice(fl.Gates)

	// Write principal bindings in Gates order, then append any extra sorted keys for lossless bit-exact determinism
	inGates := make(map[string]bool, len(fl.Gates))
	for _, g := range fl.Gates {
		inGates[g] = true
		e.writeStr(fl.GatePrincipals[g])
	}
	var extraKeys []string
	for k := range fl.GatePrincipals {
		if !inGates[k] {
			extraKeys = append(extraKeys, k)
		}
	}
	sort.Strings(extraKeys)
	e.writeUvarint(uint64(len(extraKeys)))
	for _, k := range extraKeys {
		e.writeStr(k)
		e.writeStr(fl.GatePrincipals[k])
	}

	e.writeBudgets(fl.Budgets)
	e.writeUvarint(uint64(len(fl.RequireGates)))
	for _, rg := range fl.RequireGates {
		e.writeStr(rg.Effect)
		e.writeStr(rg.Gate)
	}
	e.writeUvarint(uint64(len(fl.RequireRules)))
	for _, rr := range fl.RequireRules {
		e.writeStr(rr.Effect)
		e.writeStr(rr.Rule)
	}
	e.writeUvarint(uint64(len(fl.Edges)))
	for _, ed := range fl.Edges {
		e.writeStr(ed.From)
		e.writeStr(ed.To)
		e.writeStr(ed.Action)
		var mask uint8
		if len(ed.Passes) > 0 {
			mask |= 1 << 0
		}
		if len(ed.ClearsGates) > 0 {
			mask |= 1 << 1
		}
		if len(ed.ClearsRules) > 0 {
			mask |= 1 << 2
		}
		if len(ed.Effects) > 0 {
			mask |= 1 << 3
		}
		if len(ed.RequiresRules) > 0 {
			mask |= 1 << 4
		}
		if len(ed.UsesBudgets) > 0 {
			mask |= 1 << 5
		}
		if ed.MaxLoops != nil {
			mask |= 1 << 6
		}
		e.writeByte(mask)
		if mask&(1<<0) != 0 {
			e.writeStrSlice(ed.Passes)
		}
		if mask&(1<<1) != 0 {
			e.writeStrSlice(ed.ClearsGates)
		}
		if mask&(1<<2) != 0 {
			e.writeStrSlice(ed.ClearsRules)
		}
		if mask&(1<<3) != 0 {
			e.writeStrSlice(ed.Effects)
		}
		if mask&(1<<4) != 0 {
			e.writeStrSlice(ed.RequiresRules)
		}
		if mask&(1<<5) != 0 {
			e.writeStrSlice(ed.UsesBudgets)
		}
		if mask&(1<<6) != 0 {
			e.writeVarint(*ed.MaxLoops)
		}
	}
}

func (e *albcEncoder) writeProtoNodes(nodes []ProtoNode) {
	e.writeUvarint(uint64(len(nodes)))
	for _, n := range nodes {
		switch n.Kind {
		case "step":
			e.writeByte(albcProtoStep)
			e.writeStr(n.ID)
			e.writeStr(n.From)
			e.writeStr(n.To)
			e.writeStr(n.MsgName)
			e.writeTypeRef(n.PayloadType)
			e.writeStrSlice(n.RequiresRules)
		case "choice":
			e.writeByte(albcProtoChoice)
			e.writeStr(n.AtRole)
			e.writeUvarint(uint64(len(n.Branches)))
			for _, br := range n.Branches {
				e.writeStr(br.Name)
				e.writeProtoNodes(br.Nodes)
			}
		case "loop_to":
			e.writeByte(albcProtoLoopTo)
			e.writeStr(n.LoopTarget)
			e.writeStrSlice(n.UsesBudgets)
		default:
			e.writeByte(albcProtoCustom)
			e.writeStr(n.Kind)
		}
	}
}

func (e *albcEncoder) writeProtocol(pr ProtocolDecl) {
	e.writeStr(pr.Name)
	e.writeStrSlice(pr.Roles)
	e.writeBudgets(pr.Budgets)
	e.writeVarint(pr.DeadlineMs)
	e.writeProtoNodes(pr.Nodes)
}

func (e *albcEncoder) encodeProgram(p *AlirProgram) []byte {
	// Write all sections first (automatically collecting the global deduplicated string pool)
	e.writeStr(p.Module)
	if p.Skill != nil {
		e.writeByte(1)
		e.writeStr(p.Skill.Name)
		e.writeStr(p.Skill.When)
	} else {
		e.writeByte(0)
	}

	e.writeUvarint(uint64(len(p.Types)))
	for _, td := range p.Types {
		e.writeStr(td.Name)
		e.writeTypeRef(td.Ref)
	}

	e.writeUvarint(uint64(len(p.Units)))
	for _, u := range p.Units {
		e.writeUnit(u)
	}

	e.writeUvarint(uint64(len(p.Flows)))
	for _, fl := range p.Flows {
		e.writeFlow(fl)
	}

	e.writeUvarint(uint64(len(p.Protocols)))
	for _, pr := range p.Protocols {
		e.writeProtocol(pr)
	}

	// Strict backward compatibility: append Worlds section and set albcFlagHasWorlds only when module contains (world ...)
	if len(p.Worlds) > 0 {
		if rawWorlds, err := json.Marshal(p.Worlds); err == nil {
			e.writeStr(string(rawWorlds))
		} else {
			e.writeStr("[]")
		}
	}

	// Assemble: [global string pool][binary section bodies]
	var raw bytes.Buffer
	var tmp [binary.MaxVarintLen64]byte
	// pool[0] is fixed to ""; only write pool[1:]
	n := binary.PutUvarint(tmp[:], uint64(len(e.pool)-1))
	_, _ = raw.Write(tmp[:n])
	for _, s := range e.pool[1:] {
		n = binary.PutUvarint(tmp[:], uint64(len(s)))
		_, _ = raw.Write(tmp[:n])
		_, _ = raw.WriteString(s)
	}
	_, _ = raw.Write(e.buf.Bytes())
	return raw.Bytes()
}

// ---------- Zero-JSON Deterministic Binary Decoder ----------

const (
	// albcMaxTotalAllocBytes caps total pre-allocated memory in a single DecodeALBC call, preventing small malicious .albc files from causing multi-GB OOM.
	albcMaxTotalAllocBytes int64 = 128 * 1024 * 1024
	albcMaxSectionCount    int   = 1_000_000
)

type albcDecoder struct {
	data       []byte
	pos        int
	pool       []string
	allocBytes int64
}

func newAlbcDecoder(data []byte) *albcDecoder {
	return &albcDecoder{data: data}
}

func (d *albcDecoder) reserveAlloc(cnt, approxItemBytes int) error {
	if cnt < 0 || cnt > albcMaxSectionCount {
		return fmt.Errorf("section count %d exceeds max limit %d", cnt, albcMaxSectionCount)
	}
	if cnt == 0 || approxItemBytes <= 0 {
		return nil
	}
	need := int64(cnt) * int64(approxItemBytes)
	if need < 0 || d.allocBytes+need > albcMaxTotalAllocBytes {
		return fmt.Errorf("allocation budget exceeded (%d + %d > %d bytes)", d.allocBytes, need, albcMaxTotalAllocBytes)
	}
	d.allocBytes += need
	return nil
}

func (d *albcDecoder) remaining() int {
	return len(d.data) - d.pos
}

func (d *albcDecoder) readByte() (uint8, error) {
	if d.pos >= len(d.data) {
		return 0, errors.New("unexpected EOF reading byte")
	}
	b := d.data[d.pos]
	d.pos++
	return b, nil
}

func (d *albcDecoder) readBytes(n int) ([]byte, error) {
	if n < 0 || n > d.remaining() {
		return nil, fmt.Errorf("unexpected EOF reading %d bytes", n)
	}
	out := d.data[d.pos : d.pos+n]
	d.pos += n
	return out, nil
}

func (d *albcDecoder) readUvarint() (uint64, error) {
	v, n := binary.Uvarint(d.data[d.pos:])
	if n <= 0 {
		return 0, errors.New("corrupt uvarint")
	}
	d.pos += n
	return v, nil
}

func (d *albcDecoder) readVarint() (int64, error) {
	v, n := binary.Varint(d.data[d.pos:])
	if n <= 0 {
		return 0, errors.New("corrupt varint")
	}
	d.pos += n
	return v, nil
}

func (d *albcDecoder) readCount(minBytesPerItem int) (int, error) {
	return d.readCountBounded(minBytesPerItem, 16)
}

func (d *albcDecoder) readCountBounded(minBytesPerItem, approxItemBytes int) (int, error) {
	v, err := d.readUvarint()
	if err != nil {
		return 0, err
	}
	rem := uint64(d.remaining())
	if minBytesPerItem > 0 && v > rem/uint64(minBytesPerItem) {
		return 0, fmt.Errorf("section count %d exceeds remaining payload %d", v, rem)
	}
	if v > uint64(albcMaxSectionCount) {
		return 0, fmt.Errorf("section count %d exceeds max limit %d", v, albcMaxSectionCount)
	}
	cnt := int(v)
	if err := d.reserveAlloc(cnt, approxItemBytes); err != nil {
		return 0, err
	}
	return cnt, nil
}

func (d *albcDecoder) readStr() (string, error) {
	idx, err := d.readUvarint()
	if err != nil {
		return "", err
	}
	if idx >= uint64(len(d.pool)) {
		return "", fmt.Errorf("string pool index %d out of range (%d)", idx, len(d.pool))
	}
	return d.pool[idx], nil
}

func (d *albcDecoder) readStrSlice() ([]string, error) {
	cnt, err := d.readCount(1)
	if err != nil {
		return nil, err
	}
	if cnt == 0 {
		return nil, nil
	}
	out := make([]string, cnt)
	for i := 0; i < cnt; i++ {
		s, err := d.readStr()
		if err != nil {
			return nil, err
		}
		out[i] = s
	}
	return out, nil
}

func (d *albcDecoder) readStringPool() error {
	cnt, err := d.readCountBounded(1, 16)
	if err != nil {
		return err
	}
	d.pool = make([]string, cnt+1)
	d.pool[0] = ""
	for i := 1; i <= cnt; i++ {
		slen, err := d.readCountBounded(1, 1)
		if err != nil {
			return err
		}
		raw, err := d.readBytes(slen)
		if err != nil {
			return err
		}
		d.pool[i] = string(raw)
	}
	return nil
}

func (d *albcDecoder) readTypeRef(depth int) (TypeRef, error) {
	if depth > 64 {
		return TypeRef{}, errors.New("type recursion depth exceeded")
	}
	flags, err := d.readByte()
	if err != nil {
		return TypeRef{}, err
	}
	ref := TypeRef{
		IsNamed:           flags&0x80 != 0,
		ExplicitEpistemic: flags&0x40 != 0,
		Epistemic:         EpistemicLevel(flags & 0x3F),
	}
	if ref.IsNamed {
		name, err := d.readStr()
		if err != nil {
			return TypeRef{}, err
		}
		ref.Name = name
		return ref, nil
	}
	kb, err := d.readByte()
	if err != nil {
		return TypeRef{}, err
	}
	if kind, ok := byteToTypeKind(kb); ok {
		ref.Spec.Kind = kind
	} else if kb == albcTyCustom {
		ks, err := d.readStr()
		if err != nil {
			return TypeRef{}, err
		}
		ref.Spec.Kind = TypeKind(ks)
		return ref, nil
	} else {
		return TypeRef{}, fmt.Errorf("unknown TypeKind tag %d", kb)
	}

	switch kb {
	case albcTyInt, albcTyStr:
		mn, err := d.readVarint()
		if err != nil {
			return TypeRef{}, err
		}
		mx, err := d.readVarint()
		if err != nil {
			return TypeRef{}, err
		}
		ref.Spec.Min = mn
		ref.Spec.Max = mx
	case albcTyDecimal:
		minRaw, err := d.readStr()
		if err != nil {
			return TypeRef{}, err
		}
		maxRaw, err := d.readStr()
		if err != nil {
			return TypeRef{}, err
		}
		sc, err := d.readUvarint()
		if err != nil {
			return TypeRef{}, err
		}
		ref.Spec.MinRaw = minRaw
		ref.Spec.MaxRaw = maxRaw
		ref.Spec.Scale = int(sc)
	case albcTyBool, albcTyDate, albcTyOpinion, albcTyStrLit, albcTyDecLit:
		// No extra fields
	case albcTyEnum:
		vals, err := d.readStrSlice()
		if err != nil {
			return TypeRef{}, err
		}
		ref.Spec.Values = vals
	case albcTyVec:
		mn, err := d.readVarint()
		if err != nil {
			return TypeRef{}, err
		}
		mx, err := d.readVarint()
		if err != nil {
			return TypeRef{}, err
		}
		hasElem, err := d.readByte()
		if err != nil {
			return TypeRef{}, err
		}
		ref.Spec.Min = mn
		ref.Spec.Max = mx
		if hasElem == 1 {
			elem, err := d.readTypeRef(depth + 1)
			if err != nil {
				return TypeRef{}, err
			}
			ref.Spec.Elem = &elem
		} else if hasElem != 0 {
			return TypeRef{}, fmt.Errorf("invalid vec hasElem flag %d", hasElem)
		}
	case albcTyRecord:
		fcnt, err := d.readCountBounded(3, 128)
		if err != nil {
			return TypeRef{}, err
		}
		if fcnt > 0 {
			fields := make([]RecordFieldSpec, fcnt)
			for i := 0; i < fcnt; i++ {
				fn, err := d.readStr()
				if err != nil {
					return TypeRef{}, err
				}
				ft, err := d.readTypeRef(depth + 1)
				if err != nil {
					return TypeRef{}, err
				}
				fields[i] = RecordFieldSpec{Name: fn, Type: ft}
			}
			ref.Spec.Fields = fields
		}
	}
	return ref, nil
}

func (d *albcDecoder) readInputDecls() ([]InputDecl, error) {
	cnt, err := d.readCountBounded(4, 128)
	if err != nil {
		return nil, err
	}
	if cnt == 0 {
		return nil, nil
	}
	out := make([]InputDecl, cnt)
	for i := 0; i < cnt; i++ {
		name, err := d.readStr()
		if err != nil {
			return nil, err
		}
		epFlags, err := d.readByte()
		if err != nil {
			return nil, err
		}
		tr, err := d.readTypeRef(0)
		if err != nil {
			return nil, err
		}
		out[i] = InputDecl{
			Name:              name,
			Type:              tr,
			Epistemic:         EpistemicLevel(epFlags & 0x7F),
			ExplicitEpistemic: epFlags&0x80 != 0,
		}
	}
	return out, nil
}

func (d *albcDecoder) readClauseRefs() ([]AlirClauseRef, error) {
	cnt, err := d.readCountBounded(4, 64)
	if err != nil {
		return nil, err
	}
	if cnt == 0 {
		return nil, nil
	}
	out := make([]AlirClauseRef, cnt)
	for i := 0; i < cnt; i++ {
		nid, err := d.readUvarint()
		if err != nil {
			return nil, err
		}
		code, err := d.readStr()
		if err != nil {
			return nil, err
		}
		note, err := d.readStr()
		if err != nil {
			return nil, err
		}
		author, err := d.readStr()
		if err != nil {
			return nil, err
		}
		out[i] = AlirClauseRef{
			NodeID: uint32(nid),
			Code:   code,
			Note:   note,
			Author: author,
		}
	}
	return out, nil
}

func (d *albcDecoder) readUnit() (AlirUnit, error) {
	var u AlirUnit
	kb, err := d.readByte()
	if err != nil {
		return u, err
	}
	switch kb {
	case albcUnitRule:
		u.Kind = "rule"
	case albcUnitTransform:
		u.Kind = "transform"
	case albcUnitMemory:
		u.Kind = "memory"
	case albcUnitCustom:
		ks, err := d.readStr()
		if err != nil {
			return u, err
		}
		u.Kind = ks
	default:
		return u, fmt.Errorf("unknown unit kind tag %d", kb)
	}
	if u.Name, err = d.readStr(); err != nil {
		return u, err
	}
	hasMemMeta, err := d.readByte()
	if err != nil {
		return u, err
	}
	if hasMemMeta == 1 {
		if u.Epoch, err = d.readVarint(); err != nil {
			return u, err
		}
		if u.ParentHash, err = d.readStr(); err != nil {
			return u, err
		}
		if u.Evolution, err = d.readStr(); err != nil {
			return u, err
		}
	} else if hasMemMeta != 0 {
		return u, fmt.Errorf("invalid memory metadata flag %d", hasMemMeta)
	}

	if u.Inputs, err = d.readInputDecls(); err != nil {
		return u, err
	}
	if u.Outputs, err = d.readInputDecls(); err != nil {
		return u, err
	}

	intCnt, err := d.readCountBounded(1, 8)
	if err != nil {
		return u, err
	}
	if intCnt > 0 {
		u.IntPool = make([]int64, intCnt)
		for i := 0; i < intCnt; i++ {
			if u.IntPool[i], err = d.readVarint(); err != nil {
				return u, err
			}
		}
	}
	if u.StrPool, err = d.readStrSlice(); err != nil {
		return u, err
	}
	if u.FieldNames, err = d.readStrSlice(); err != nil {
		return u, err
	}
	extraCnt, err := d.readCountBounded(1, 4)
	if err != nil {
		return u, err
	}
	if extraCnt > 0 {
		u.ExtraArgs = make([]uint32, extraCnt)
		for i := 0; i < extraCnt; i++ {
			v, err := d.readUvarint()
			if err != nil {
				return u, err
			}
			u.ExtraArgs[i] = uint32(v)
		}
	}

	// 16-byte fixed-width AlirNode binary section
	nodeCnt, err := d.readCountBounded(16, 24)
	if err != nil {
		return u, err
	}
	if nodeCnt > 0 {
		rawNodes, err := d.readBytes(nodeCnt * 16)
		if err != nil {
			return u, err
		}
		u.Nodes = make([]AlirNode, nodeCnt)
		for i := 0; i < nodeCnt; i++ {
			b := rawNodes[i*16 : (i+1)*16]
			u.Nodes[i] = AlirNode{
				Opcode:    AlirOpcode(binary.LittleEndian.Uint16(b[0:2])),
				Epistemic: EpistemicLevel(b[2]),
				Flags:     b[3],
				Arg0:      binary.LittleEndian.Uint32(b[4:8]),
				Arg1:      binary.LittleEndian.Uint32(b[8:12]),
				Arg2:      binary.LittleEndian.Uint32(b[12:16]),
			}
		}
	}

	if u.Requires, err = d.readClauseRefs(); err != nil {
		return u, err
	}
	emitCnt, err := d.readCountBounded(2, 24)
	if err != nil {
		return u, err
	}
	if emitCnt > 0 {
		u.Emits = make([]AlirEmitRef, emitCnt)
		for i := 0; i < emitCnt; i++ {
			fn, err := d.readStr()
			if err != nil {
				return u, err
			}
			nid, err := d.readUvarint()
			if err != nil {
				return u, err
			}
			u.Emits[i] = AlirEmitRef{Field: fn, NodeID: uint32(nid)}
		}
	}
	if u.Ensures, err = d.readClauseRefs(); err != nil {
		return u, err
	}

	// Must validate all node/pool indices, ExtraArgs, and opcode bounds before calling formatALIRUnit to prevent out-of-bounds panics or OOM on malicious .albc inputs
	if err := validateAlirUnitBounds(u); err != nil {
		return u, fmt.Errorf("corrupt ALBC unit %q: %w", u.Name, err)
	}

	u.Digest = sha256.Sum256([]byte(formatALIRUnit(u)))
	return u, nil
}

func (d *albcDecoder) readBudgets() ([]BudgetDecl, error) {
	cnt, err := d.readCountBounded(2, 32)
	if err != nil {
		return nil, err
	}
	if cnt == 0 {
		return nil, nil
	}
	out := make([]BudgetDecl, cnt)
	for i := 0; i < cnt; i++ {
		name, err := d.readStr()
		if err != nil {
			return nil, err
		}
		lim, err := d.readVarint()
		if err != nil {
			return nil, err
		}
		out[i] = BudgetDecl{Name: name, Limit: lim}
	}
	return out, nil
}

func (d *albcDecoder) readFlow() (FlowDecl, error) {
	var fl FlowDecl
	var err error
	if fl.Name, err = d.readStr(); err != nil {
		return fl, err
	}
	if fl.States, err = d.readStrSlice(); err != nil {
		return fl, err
	}
	fl.StateSpans = make(map[string]Span, len(fl.States))
	for _, s := range fl.States {
		fl.StateSpans[s] = Span{}
	}
	if fl.Start, err = d.readStr(); err != nil {
		return fl, err
	}
	if fl.Ends, err = d.readStrSlice(); err != nil {
		return fl, err
	}
	if fl.Effects, err = d.readStrSlice(); err != nil {
		return fl, err
	}
	if fl.Gates, err = d.readStrSlice(); err != nil {
		return fl, err
	}
	fl.GatePrincipals = make(map[string]string, len(fl.Gates))
	for _, g := range fl.Gates {
		pr, err := d.readStr()
		if err != nil {
			return fl, err
		}
		if pr != "" {
			fl.GatePrincipals[g] = pr
		}
	}
	extraCnt, err := d.readCount(2)
	if err != nil {
		return fl, err
	}
	for i := 0; i < extraCnt; i++ {
		k, err := d.readStr()
		if err != nil {
			return fl, err
		}
		v, err := d.readStr()
		if err != nil {
			return fl, err
		}
		fl.GatePrincipals[k] = v
	}

	if fl.Budgets, err = d.readBudgets(); err != nil {
		return fl, err
	}
	rgCnt, err := d.readCountBounded(2, 48)
	if err != nil {
		return fl, err
	}
	if rgCnt > 0 {
		fl.RequireGates = make([]RequireGate, rgCnt)
		for i := 0; i < rgCnt; i++ {
			eff, err := d.readStr()
			if err != nil {
				return fl, err
			}
			gate, err := d.readStr()
			if err != nil {
				return fl, err
			}
			fl.RequireGates[i] = RequireGate{Effect: eff, Gate: gate}
		}
	}
	rrCnt, err := d.readCountBounded(2, 48)
	if err != nil {
		return fl, err
	}
	if rrCnt > 0 {
		fl.RequireRules = make([]RequireRule, rrCnt)
		for i := 0; i < rrCnt; i++ {
			eff, err := d.readStr()
			if err != nil {
				return fl, err
			}
			rule, err := d.readStr()
			if err != nil {
				return fl, err
			}
			fl.RequireRules[i] = RequireRule{Effect: eff, Rule: rule}
		}
	}
	edgeCnt, err := d.readCountBounded(4, 192)
	if err != nil {
		return fl, err
	}
	if edgeCnt > 0 {
		fl.Edges = make([]EdgeDecl, edgeCnt)
		for i := 0; i < edgeCnt; i++ {
			var ed EdgeDecl
			if ed.From, err = d.readStr(); err != nil {
				return fl, err
			}
			if ed.To, err = d.readStr(); err != nil {
				return fl, err
			}
			if ed.Action, err = d.readStr(); err != nil {
				return fl, err
			}
			mask, err := d.readByte()
			if err != nil {
				return fl, err
			}
			if mask&0x80 != 0 {
				return fl, fmt.Errorf("corrupt edge mask 0x%x", mask)
			}
			if mask&(1<<0) != 0 {
				if ed.Passes, err = d.readStrSlice(); err != nil {
					return fl, err
				}
			}
			if mask&(1<<1) != 0 {
				if ed.ClearsGates, err = d.readStrSlice(); err != nil {
					return fl, err
				}
			}
			if mask&(1<<2) != 0 {
				if ed.ClearsRules, err = d.readStrSlice(); err != nil {
					return fl, err
				}
			}
			if mask&(1<<3) != 0 {
				if ed.Effects, err = d.readStrSlice(); err != nil {
					return fl, err
				}
			}
			if mask&(1<<4) != 0 {
				if ed.RequiresRules, err = d.readStrSlice(); err != nil {
					return fl, err
				}
			}
			if mask&(1<<5) != 0 {
				if ed.UsesBudgets, err = d.readStrSlice(); err != nil {
					return fl, err
				}
			}
			if mask&(1<<6) != 0 {
				mv, err := d.readVarint()
				if err != nil {
					return fl, err
				}
				ed.MaxLoops = &mv
			}
			fl.Edges[i] = ed
		}
	}
	return fl, nil
}

func (d *albcDecoder) readProtoNodes(depth int) ([]ProtoNode, error) {
	if depth > 64 {
		return nil, errors.New("protocol nesting depth exceeded")
	}
	cnt, err := d.readCountBounded(2, 160)
	if err != nil {
		return nil, err
	}
	if cnt == 0 {
		return nil, nil
	}
	out := make([]ProtoNode, cnt)
	for i := 0; i < cnt; i++ {
		kb, err := d.readByte()
		if err != nil {
			return nil, err
		}
		var n ProtoNode
		switch kb {
		case albcProtoStep:
			n.Kind = "step"
			if n.ID, err = d.readStr(); err != nil {
				return nil, err
			}
			if n.From, err = d.readStr(); err != nil {
				return nil, err
			}
			if n.To, err = d.readStr(); err != nil {
				return nil, err
			}
			if n.MsgName, err = d.readStr(); err != nil {
				return nil, err
			}
			if n.PayloadType, err = d.readTypeRef(0); err != nil {
				return nil, err
			}
			if n.RequiresRules, err = d.readStrSlice(); err != nil {
				return nil, err
			}
		case albcProtoChoice:
			n.Kind = "choice"
			if n.AtRole, err = d.readStr(); err != nil {
				return nil, err
			}
			bCnt, err := d.readCountBounded(2, 48)
			if err != nil {
				return nil, err
			}
			if bCnt > 0 {
				n.Branches = make([]ProtoBranch, bCnt)
				for j := 0; j < bCnt; j++ {
					bName, err := d.readStr()
					if err != nil {
						return nil, err
					}
					bNodes, err := d.readProtoNodes(depth + 1)
					if err != nil {
						return nil, err
					}
					n.Branches[j] = ProtoBranch{Name: bName, Nodes: bNodes}
				}
			}
		case albcProtoLoopTo:
			n.Kind = "loop_to"
			if n.LoopTarget, err = d.readStr(); err != nil {
				return nil, err
			}
			if n.UsesBudgets, err = d.readStrSlice(); err != nil {
				return nil, err
			}
		case albcProtoCustom:
			if n.Kind, err = d.readStr(); err != nil {
				return nil, err
			}
		default:
			return nil, fmt.Errorf("unknown protocol node kind tag %d", kb)
		}
		out[i] = n
	}
	return out, nil
}

func (d *albcDecoder) readProtocol() (ProtocolDecl, error) {
	var pr ProtocolDecl
	var err error
	if pr.Name, err = d.readStr(); err != nil {
		return pr, err
	}
	if pr.Roles, err = d.readStrSlice(); err != nil {
		return pr, err
	}
	if pr.Budgets, err = d.readBudgets(); err != nil {
		return pr, err
	}
	if pr.DeadlineMs, err = d.readVarint(); err != nil {
		return pr, err
	}
	if pr.Nodes, err = d.readProtoNodes(0); err != nil {
		return pr, err
	}
	return pr, nil
}

func (d *albcDecoder) decodeProgram(hasWorlds bool) (*AlirProgram, error) {
	if err := d.readStringPool(); err != nil {
		return nil, err
	}
	prog := &AlirProgram{}
	var err error
	if prog.Module, err = d.readStr(); err != nil {
		return nil, err
	}
	hasSkill, err := d.readByte()
	if err != nil {
		return nil, err
	}
	if hasSkill == 1 {
		sName, err := d.readStr()
		if err != nil {
			return nil, err
		}
		sWhen, err := d.readStr()
		if err != nil {
			return nil, err
		}
		prog.Skill = &SkillDecl{Name: sName, When: sWhen}
	} else if hasSkill != 0 {
		return nil, fmt.Errorf("invalid skill presence flag %d", hasSkill)
	}

	typeCnt, err := d.readCountBounded(3, 128)
	if err != nil {
		return nil, err
	}
	if typeCnt > 0 {
		prog.Types = make([]TypeDecl, typeCnt)
		for i := 0; i < typeCnt; i++ {
			tn, err := d.readStr()
			if err != nil {
				return nil, err
			}
			tr, err := d.readTypeRef(0)
			if err != nil {
				return nil, err
			}
			prog.Types[i] = TypeDecl{Name: tn, Ref: tr}
		}
	}

	unitCnt, err := d.readCountBounded(12, 256)
	if err != nil {
		return nil, err
	}
	if unitCnt > 0 {
		prog.Units = make([]AlirUnit, unitCnt)
		for i := 0; i < unitCnt; i++ {
			if prog.Units[i], err = d.readUnit(); err != nil {
				return nil, err
			}
		}
	}

	flowCnt, err := d.readCountBounded(11, 224)
	if err != nil {
		return nil, err
	}
	if flowCnt > 0 {
		prog.Flows = make([]FlowDecl, flowCnt)
		for i := 0; i < flowCnt; i++ {
			if prog.Flows[i], err = d.readFlow(); err != nil {
				return nil, err
			}
		}
	}

	protoCnt, err := d.readCountBounded(5, 96)
	if err != nil {
		return nil, err
	}
	if protoCnt > 0 {
		prog.Protocols = make([]ProtocolDecl, protoCnt)
		for i := 0; i < protoCnt; i++ {
			if prog.Protocols[i], err = d.readProtocol(); err != nil {
				return nil, err
			}
		}
	}

	if hasWorlds {
		rawWorlds, err := d.readStr()
		if err != nil {
			return nil, err
		}
		if err := json.Unmarshal([]byte(rawWorlds), &prog.Worlds); err != nil {
			return nil, fmt.Errorf("invalid worlds payload: %w", err)
		}
	}

	if d.remaining() != 0 {
		return nil, fmt.Errorf("unexpected %d trailing bytes in payload", d.remaining())
	}
	return prog, nil
}

// ---------- Public API ----------

// EncodeALBC encodes an AlirProgram into zero-JSON compact binary format v2 (.albc):
// Header (44 bytes): Magic "ALBC"(4) | Version uint16(2) | Flags uint16(0x0001) | PayloadLen uint32 | SHA256(32)
// Payload: global string pool + binary TypeRef/AlirUnit (with 16-byte fixed-width AlirNode)/Flow/Protocol sections, deterministically compressed with flate(BestCompression).
func EncodeALBC(p *AlirProgram) ([]byte, [32]byte, error) {
	if p == nil {
		return nil, [32]byte{}, errors.New("nil AlirProgram")
	}

	enc := newAlbcEncoder()
	uncompressed := enc.encodeProgram(p)

	var compBuf bytes.Buffer
	fw, err := flate.NewWriter(&compBuf, flate.BestCompression)
	if err != nil {
		return nil, [32]byte{}, err
	}
	if _, err := fw.Write(uncompressed); err != nil {
		_ = fw.Close()
		return nil, [32]byte{}, err
	}
	if err := fw.Close(); err != nil {
		return nil, [32]byte{}, err
	}

	body := compBuf.Bytes()
	sum := sha256.Sum256(body)

	flags := albcFlagCompressed
	if len(p.Worlds) > 0 {
		flags |= albcFlagHasWorlds
	}
	out := make([]byte, albcHeaderSize+len(body))
	copy(out[0:4], albcMagic)
	binary.LittleEndian.PutUint16(out[4:6], albcVersion)
	binary.LittleEndian.PutUint16(out[6:8], flags)
	binary.LittleEndian.PutUint32(out[8:12], uint32(len(body)))
	copy(out[12:44], sum[:])
	copy(out[44:], body)
	return out, sum, nil
}

// DecodeALBC verifies .albc v2 file integrity (Header + SHA-256 hash check) and deserializes it into an AlirProgram.
// Any 1-bit tampering, bad Magic, unsupported version, corrupted flags, or truncation returns an error containing E_ALBC_INTEGRITY_MISMATCH.
func DecodeALBC(data []byte) (*AlirProgram, [32]byte, error) {
	if len(data) < albcHeaderSize {
		return nil, [32]byte{}, errors.New("E_ALBC_INTEGRITY_MISMATCH: truncated ALBC header")
	}
	if string(data[0:4]) != albcMagic {
		return nil, [32]byte{}, fmt.Errorf("E_ALBC_INTEGRITY_MISMATCH: invalid magic %q", string(data[0:4]))
	}
	ver := binary.LittleEndian.Uint16(data[4:6])
	if ver != albcVersion {
		return nil, [32]byte{}, fmt.Errorf("E_ALBC_INTEGRITY_MISMATCH: unsupported version %d", ver)
	}
	flags := binary.LittleEndian.Uint16(data[6:8])
	if flags != albcFlagCompressed && flags != (albcFlagCompressed|albcFlagHasWorlds) {
		return nil, [32]byte{}, fmt.Errorf("E_ALBC_INTEGRITY_MISMATCH: unsupported flags 0x%04x", flags)
	}
	hasWorlds := (flags & albcFlagHasWorlds) != 0
	payloadLen := binary.LittleEndian.Uint32(data[8:12])
	var expected [32]byte
	copy(expected[:], data[12:44])

	body := data[44:]
	if uint32(len(body)) != payloadLen {
		return nil, [32]byte{}, fmt.Errorf("E_ALBC_INTEGRITY_MISMATCH: payload length mismatch (%d != %d)", len(body), payloadLen)
	}
	actual := sha256.Sum256(body)
	if actual != expected {
		return nil, [32]byte{}, errors.New("E_ALBC_INTEGRITY_MISMATCH: SHA-256 digest verification failed")
	}

	fr := flate.NewReader(bytes.NewReader(body))
	limited := io.LimitReader(fr, albcMaxDecompSize+1)
	uncompressed, err := io.ReadAll(limited)
	closeErr := fr.Close()
	if err != nil {
		return nil, [32]byte{}, fmt.Errorf("E_ALBC_INTEGRITY_MISMATCH: flate decode failed: %w", err)
	}
	if closeErr != nil {
		return nil, [32]byte{}, fmt.Errorf("E_ALBC_INTEGRITY_MISMATCH: flate close failed: %w", closeErr)
	}
	if len(uncompressed) > albcMaxDecompSize {
		return nil, [32]byte{}, errors.New("E_ALBC_INTEGRITY_MISMATCH: decompressed payload exceeds limit")
	}

	dec := newAlbcDecoder(uncompressed)
	prog, err := dec.decodeProgram(hasWorlds)
	if err != nil {
		return nil, [32]byte{}, fmt.Errorf("E_ALBC_INTEGRITY_MISMATCH: %w", err)
	}
	prog.Digest = actual
	return prog, actual, nil
}
