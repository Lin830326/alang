package alang

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"math"
	"path/filepath"
	"slices"
	"strings"
)

// ---------- W3C WebAssembly MVP (v1) Binary Constants & LEB128 Encoders ----------

var wasmMagicVersion = []byte{0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00}

const (
	// Section IDs (WASM MVP)
	wasmSecType     byte = 1
	wasmSecFunction byte = 3
	wasmSecMemory   byte = 5
	wasmSecExport   byte = 7
	wasmSecCode     byte = 10

	// Value / Block Types
	wasmValI32   byte = 0x7F
	wasmValI64   byte = 0x7E
	wasmBlockEnd byte = 0x40
	wasmFuncType byte = 0x60

	// Export kinds
	wasmExportFunc byte = 0x00

	// Control flow opcodes
	wasmOpUnreachable byte = 0x00
	wasmOpNop         byte = 0x01
	wasmOpBlock       byte = 0x02
	wasmOpLoop        byte = 0x03
	wasmOpIf          byte = 0x04
	wasmOpElse        byte = 0x05
	wasmOpEnd         byte = 0x0B
	wasmOpBr          byte = 0x0C
	wasmOpBrIf        byte = 0x0D
	wasmOpReturn      byte = 0x0F
	wasmOpCall        byte = 0x10
	wasmOpDrop        byte = 0x1A
	wasmOpSelect      byte = 0x1B

	// Variable & memory opcodes
	wasmOpLocalGet byte = 0x20
	wasmOpLocalSet byte = 0x21
	wasmOpLocalTee byte = 0x22
	wasmOpI32Load  byte = 0x28
	wasmOpI64Load  byte = 0x29
	wasmOpI32Store byte = 0x36
	wasmOpI64Store byte = 0x37

	// Constant opcodes
	wasmOpI32Const byte = 0x41
	wasmOpI64Const byte = 0x42

	// i32 comparison & logic opcodes
	wasmOpI32Eqz byte = 0x45
	wasmOpI32Eq  byte = 0x46
	wasmOpI32Ne  byte = 0x47
	wasmOpI32LtS byte = 0x48
	wasmOpI32GtS byte = 0x4A
	wasmOpI32LeS byte = 0x4C
	wasmOpI32GeS byte = 0x4E
	wasmOpI32Add byte = 0x6A
	wasmOpI32Sub byte = 0x6B
	wasmOpI32And byte = 0x71
	wasmOpI32Or  byte = 0x72
	wasmOpI32Xor byte = 0x73

	// i64 comparison & arithmetic opcodes
	wasmOpI64Eqz  byte = 0x50
	wasmOpI64Eq   byte = 0x51
	wasmOpI64Ne   byte = 0x52
	wasmOpI64LtS  byte = 0x53
	wasmOpI64LtU  byte = 0x54
	wasmOpI64GtS  byte = 0x55
	wasmOpI64GtU  byte = 0x56
	wasmOpI64LeS  byte = 0x57
	wasmOpI64LeU  byte = 0x58
	wasmOpI64GeS  byte = 0x59
	wasmOpI64GeU  byte = 0x5A
	wasmOpI64Add  byte = 0x7C
	wasmOpI64Sub  byte = 0x7D
	wasmOpI64Mul  byte = 0x7E
	wasmOpI64DivS byte = 0x7F
	wasmOpI64DivU byte = 0x80
	wasmOpI64RemS byte = 0x81
	wasmOpI64RemU byte = 0x82
	wasmOpI64And  byte = 0x83
	wasmOpI64Or   byte = 0x84
	wasmOpI64Xor  byte = 0x85
	wasmOpI64Shl  byte = 0x86
	wasmOpI64ShrS byte = 0x87
	wasmOpI64ShrU byte = 0x88

	// Conversion opcodes
	wasmOpI32WrapI64    byte = 0xA7
	wasmOpI64ExtendI32S byte = 0xAC
	wasmOpI64ExtendI32U byte = 0xAD
)

// encodeU32 encodes uint32 using unsigned LEB128.
func encodeU32(v uint32) []byte {
	var out []byte
	for {
		b := byte(v & 0x7F)
		v >>= 7
		if v != 0 {
			b |= 0x80
		}
		out = append(out, b)
		if v == 0 {
			break
		}
	}
	return out
}

// encodeS32 encodes int32 using signed LEB128.
func encodeS32(v int32) []byte {
	var out []byte
	for {
		b := byte(v & 0x7F)
		v >>= 7
		done := (v == 0 && (b&0x40) == 0) || (v == -1 && (b&0x40) != 0)
		if !done {
			b |= 0x80
		}
		out = append(out, b)
		if done {
			break
		}
	}
	return out
}

// encodeS64 encodes int64 using signed LEB128.
func encodeS64(v int64) []byte {
	var out []byte
	for {
		b := byte(v & 0x7F)
		v >>= 7
		done := (v == 0 && (b&0x40) == 0) || (v == -1 && (b&0x40) != 0)
		if !done {
			b |= 0x80
		}
		out = append(out, b)
		if done {
			break
		}
	}
	return out
}

func wasmAppendSection(dst []byte, secID byte, payload []byte) []byte {
	dst = append(dst, secID)
	dst = append(dst, encodeU32(uint32(len(payload)))...)
	dst = append(dst, payload...)
	return dst
}

func wasmAppendName(dst []byte, name string) []byte {
	dst = append(dst, encodeU32(uint32(len(name)))...)
	dst = append(dst, name...)
	return dst
}

// ---------- WASM Module & Function Builders ----------

type wasmSig struct {
	params  []byte
	results []byte
}

func (s wasmSig) equal(o wasmSig) bool {
	if len(s.params) != len(o.params) || len(s.results) != len(o.results) {
		return false
	}
	for i := range s.params {
		if s.params[i] != o.params[i] {
			return false
		}
	}
	for i := range s.results {
		if s.results[i] != o.results[i] {
			return false
		}
	}
	return true
}

type wasmExport struct {
	name    string
	funcIdx uint32
}

type wasmFuncDef struct {
	typeIdx uint32
	body    []byte // includes locals declaration and trailing 0x0B, excludes leading bodySize
}

type wasmExportNamer struct {
	used map[string]bool
}

func newWasmExportNamer() *wasmExportNamer {
	return &wasmExportNamer{used: map[string]bool{}}
}

// claim allocates a unique, deterministic WASM export name to avoid collisions with output field "ok" or "__"-flattened names.
func (n *wasmExportNamer) claim(preferred string) string {
	if !n.used[preferred] {
		n.used[preferred] = true
		return preferred
	}
	for i := 2; ; i++ {
		cand := fmt.Sprintf("%s__%d", preferred, i)
		if !n.used[cand] {
			n.used[cand] = true
			return cand
		}
	}
}

type wasmModule struct {
	types       []wasmSig
	funcs       []wasmFuncDef
	exports     []wasmExport
	namer       *wasmExportNamer
	scaleMulIdx int // -1 means internal $scale_mul helper is not yet registered

	ancestrySlots int // max wasmAncestrySlots across all units; exports wasmSetAncestry when > 0
}

func newWasmModule() *wasmModule {
	return &wasmModule{
		namer:       newWasmExportNamer(),
		scaleMulIdx: -1,
	}
}

func (m *wasmModule) internType(params, results []byte) uint32 {
	sig := wasmSig{params: params, results: results}
	for i, existing := range m.types {
		if existing.equal(sig) {
			return uint32(i)
		}
	}
	idx := uint32(len(m.types))
	m.types = append(m.types, sig)
	return idx
}

func (m *wasmModule) addFunc(params, results []byte, body []byte) uint32 {
	tIdx := m.internType(params, results)
	fIdx := uint32(len(m.funcs))
	m.funcs = append(m.funcs, wasmFuncDef{typeIdx: tIdx, body: body})
	return fIdx
}

func (m *wasmModule) addExport(name string, funcIdx uint32) string {
	unique := m.namer.claim(name)
	m.exports = append(m.exports, wasmExport{name: unique, funcIdx: funcIdx})
	return unique
}

// ensureScaleMul lazily registers the internal 128-bit exact Euclidean division helper:
// $scale_mul(val: i64, num: i64, denom: i64, mode: i32) -> i64
// mode: 0 = round_floor, 1 = round_ceil, 2 = round_half_even
func (m *wasmModule) ensureScaleMul() uint32 {
	if m.scaleMulIdx >= 0 {
		return uint32(m.scaleMulIdx)
	}
	params := []byte{wasmValI64, wasmValI64, wasmValI64, wasmValI32}
	results := []byte{wasmValI64}
	body := buildScaleMulBody()
	idx := m.addFunc(params, results, body)
	m.scaleMulIdx = int(idx)
	return idx
}

// bytes emits a complete, valid W3C WebAssembly MVP binary module.
func (m *wasmModule) bytes() []byte {
	var out []byte
	out = append(out, wasmMagicVersion...)

	// Section 1: Type
	{
		var sec []byte
		sec = append(sec, encodeU32(uint32(len(m.types)))...)
		for _, t := range m.types {
			sec = append(sec, wasmFuncType)
			sec = append(sec, encodeU32(uint32(len(t.params)))...)
			sec = append(sec, t.params...)
			sec = append(sec, encodeU32(uint32(len(t.results)))...)
			sec = append(sec, t.results...)
		}
		out = wasmAppendSection(out, wasmSecType, sec)
	}

	// Section 3: Function
	{
		var sec []byte
		sec = append(sec, encodeU32(uint32(len(m.funcs)))...)
		for _, f := range m.funcs {
			sec = append(sec, encodeU32(f.typeIdx)...)
		}
		out = wasmAppendSection(out, wasmSecFunction, sec)
	}

	// Section 5: Memory (1 page = 64 KiB)
	{
		var sec []byte
		sec = append(sec, encodeU32(1)...)    // 1 linear memory
		sec = append(sec, 0x00)               // limits flag: min only (no max)
		sec = append(sec, encodeU32(1)...)    // initial = 1 page
		out = wasmAppendSection(out, wasmSecMemory, sec)
	}

	// Section 7: Export
	{
		var sec []byte
		sec = append(sec, encodeU32(uint32(len(m.exports)))...)
		for _, ex := range m.exports {
			sec = wasmAppendName(sec, ex.name)
			sec = append(sec, wasmExportFunc)
			sec = append(sec, encodeU32(ex.funcIdx)...)
		}
		out = wasmAppendSection(out, wasmSecExport, sec)
	}

	// Section 10: Code
	{
		var sec []byte
		sec = append(sec, encodeU32(uint32(len(m.funcs)))...)
		for _, f := range m.funcs {
			sec = append(sec, encodeU32(uint32(len(f.body)))...)
			sec = append(sec, f.body...)
		}
		out = wasmAppendSection(out, wasmSecCode, sec)
	}

	return out
}

// wasmFuncBuilder incrementally assembles locals and instruction bytecode for a single WASM function.
type wasmFuncBuilder struct {
	numParams   uint32
	extraLocals []byte
	code        []byte
}

func newWasmFuncBuilder(numParams uint32) *wasmFuncBuilder {
	return &wasmFuncBuilder{numParams: numParams}
}

func (fb *wasmFuncBuilder) allocLocal(valType byte) uint32 {
	idx := fb.numParams + uint32(len(fb.extraLocals))
	fb.extraLocals = append(fb.extraLocals, valType)
	return idx
}

func (fb *wasmFuncBuilder) op(b byte) {
	fb.code = append(fb.code, b)
}

func (fb *wasmFuncBuilder) i32Const(v int32) {
	fb.code = append(fb.code, wasmOpI32Const)
	fb.code = append(fb.code, encodeS32(v)...)
}

func (fb *wasmFuncBuilder) i64Const(v int64) {
	fb.code = append(fb.code, wasmOpI64Const)
	fb.code = append(fb.code, encodeS64(v)...)
}

func (fb *wasmFuncBuilder) localGet(idx uint32) {
	fb.code = append(fb.code, wasmOpLocalGet)
	fb.code = append(fb.code, encodeU32(idx)...)
}

func (fb *wasmFuncBuilder) localSet(idx uint32) {
	fb.code = append(fb.code, wasmOpLocalSet)
	fb.code = append(fb.code, encodeU32(idx)...)
}

func (fb *wasmFuncBuilder) localTee(idx uint32) {
	fb.code = append(fb.code, wasmOpLocalTee)
	fb.code = append(fb.code, encodeU32(idx)...)
}

func (fb *wasmFuncBuilder) call(funcIdx uint32) {
	fb.code = append(fb.code, wasmOpCall)
	fb.code = append(fb.code, encodeU32(funcIdx)...)
}

func (fb *wasmFuncBuilder) ifVoid()  { fb.code = append(fb.code, wasmOpIf, wasmBlockEnd) }
func (fb *wasmFuncBuilder) ifI32()   { fb.code = append(fb.code, wasmOpIf, wasmValI32) }
func (fb *wasmFuncBuilder) ifI64()   { fb.code = append(fb.code, wasmOpIf, wasmValI64) }
func (fb *wasmFuncBuilder) elseOp()  { fb.code = append(fb.code, wasmOpElse) }
func (fb *wasmFuncBuilder) endOp()   { fb.code = append(fb.code, wasmOpEnd) }
func (fb *wasmFuncBuilder) loopV()   { fb.code = append(fb.code, wasmOpLoop, wasmBlockEnd) }
func (fb *wasmFuncBuilder) brIf(d uint32) {
	fb.code = append(fb.code, wasmOpBrIf)
	fb.code = append(fb.code, encodeU32(d)...)
}
func (fb *wasmFuncBuilder) ret() { fb.code = append(fb.code, wasmOpReturn) }

func (fb *wasmFuncBuilder) i32Load0() {
	fb.i32Const(0)
	fb.code = append(fb.code, wasmOpI32Load, 0x02, 0x00)
}

func (fb *wasmFuncBuilder) i32Store0(val int32) {
	fb.i32Const(0)
	fb.i32Const(val)
	fb.code = append(fb.code, wasmOpI32Store, 0x02, 0x00)
}

// i64Mem follows the address (and value to store) to read/write evidence ancestry for the slot-th opinion input. Address 0 holds the $scale_mul overflow flag, so slots start at 8.
func (fb *wasmFuncBuilder) i64Mem(op byte, slot int) {
	fb.code = append(fb.code, op, 0x03)
	fb.code = append(fb.code, encodeU32(uint32(8+8*slot))...)
}

// finish combines RLE-compressed local declarations with the instruction stream and appends the trailing 0x0B end opcode.
func (fb *wasmFuncBuilder) finish() []byte {
	type localGroup struct {
		count uint32
		ty    byte
	}
	var groups []localGroup
	for _, t := range fb.extraLocals {
		if len(groups) > 0 && groups[len(groups)-1].ty == t {
			groups[len(groups)-1].count++
		} else {
			groups = append(groups, localGroup{count: 1, ty: t})
		}
	}
	var body []byte
	body = append(body, encodeU32(uint32(len(groups)))...)
	for _, g := range groups {
		body = append(body, encodeU32(g.count)...)
		body = append(body, g.ty)
	}
	body = append(body, fb.code...)
	body = append(body, wasmOpEnd)
	return body
}

// ---------- Internal 128-bit Exact Euclidean $scale_mul Helper ----------

// buildScaleMulBody constructs a WASM function body bit-identical to ScaleMulExact:
//   - safely returns 0 when denom <= 0
//   - takes an i64 fast path when |val| < 3e9 and |num| < 3e9, adjusting negative remainders to Euclidean remainder (0 <= r < denom)
//   - falls back to 64x64->128-bit split multiplication and 64-step overflow-free binary restoring division, supporting full MinInt64/MaxInt64
//   - supports round_floor(0), round_ceil(1), and round_half_even(2) (banker's rounding ties to even)
func buildScaleMulBody() []byte {
	const (
		pVal   uint32 = 0 // i64
		pNum   uint32 = 1 // i64
		pDenom uint32 = 2 // i64
		pMode  uint32 = 3 // i32
	)
	fb := newWasmFuncBuilder(4)

	lQ := fb.allocLocal(wasmValI64)
	lR := fb.allocLocal(wasmValI64)
	lP := fb.allocLocal(wasmValI64)
	lUval := fb.allocLocal(wasmValI64)
	lUnum := fb.allocLocal(wasmValI64)
	lA0 := fb.allocLocal(wasmValI64)
	lA1 := fb.allocLocal(wasmValI64)
	lB0 := fb.allocLocal(wasmValI64)
	lB1 := fb.allocLocal(wasmValI64)
	lP00 := fb.allocLocal(wasmValI64)
	lP01 := fb.allocLocal(wasmValI64)
	lP10 := fb.allocLocal(wasmValI64)
	lP11 := fb.allocLocal(wasmValI64)
	lMid := fb.allocLocal(wasmValI64)
	lLo := fb.allocLocal(wasmValI64)
	lHi := fb.allocLocal(wasmValI64)
	lRem := fb.allocLocal(wasmValI64)
	lUq := fb.allocLocal(wasmValI64)
	lTwoR := fb.allocLocal(wasmValI64)
	lNeg := fb.allocLocal(wasmValI32)
	lCnt := fb.allocLocal(wasmValI32)
	lRoundUp := fb.allocLocal(wasmValI32)

	// Clear linear memory [0] overflow flag
	fb.i32Store0(0)

	// Guard against denom <= 0
	fb.localGet(pDenom)
	fb.i64Const(0)
	fb.op(wasmOpI64LeS)
	fb.ifVoid()
	fb.i32Store0(1)
	fb.i64Const(0)
	fb.ret()
	fb.endOp()

	// Fast path condition: -3e9 < val < 3e9 && -3e9 < num < 3e9 => |val*num| < 9e18 < MaxInt64
	const fastLimit int64 = 3_000_000_000
	fb.localGet(pVal)
	fb.i64Const(-fastLimit)
	fb.op(wasmOpI64GtS)
	fb.localGet(pVal)
	fb.i64Const(fastLimit)
	fb.op(wasmOpI64LtS)
	fb.op(wasmOpI32And)
	fb.localGet(pNum)
	fb.i64Const(-fastLimit)
	fb.op(wasmOpI64GtS)
	fb.op(wasmOpI32And)
	fb.localGet(pNum)
	fb.i64Const(fastLimit)
	fb.op(wasmOpI64LtS)
	fb.op(wasmOpI32And)

	fb.ifVoid()
	{
		// Fast path: q = trunc(p / d), r = trunc(p % d); if r < 0 then r += d, q -= 1
		fb.localGet(pVal)
		fb.localGet(pNum)
		fb.op(wasmOpI64Mul)
		fb.localTee(lP)
		fb.localGet(pDenom)
		fb.op(wasmOpI64DivS)
		fb.localSet(lQ)

		fb.localGet(lP)
		fb.localGet(pDenom)
		fb.op(wasmOpI64RemS)
		fb.localTee(lR)
		fb.i64Const(0)
		fb.op(wasmOpI64LtS)
		fb.ifVoid()
		{
			fb.localGet(lR)
			fb.localGet(pDenom)
			fb.op(wasmOpI64Add)
			fb.localSet(lR)
			fb.localGet(lQ)
			fb.i64Const(1)
			fb.op(wasmOpI64Sub)
			fb.localSet(lQ)
		}
		fb.endOp()
	}
	fb.elseOp()
	{
		// 128-bit exact fallback path
		// neg = (val < 0) ^ (num < 0)
		fb.localGet(pVal)
		fb.i64Const(0)
		fb.op(wasmOpI64LtS)
		fb.localGet(pNum)
		fb.i64Const(0)
		fb.op(wasmOpI64LtS)
		fb.op(wasmOpI32Xor)
		fb.localSet(lNeg)

		// uval = val < 0 ? (0 - val) : val (in two's complement, accurately yields 2^63 for MinInt64)
		fb.localGet(pVal)
		fb.i64Const(0)
		fb.op(wasmOpI64LtS)
		fb.ifI64()
		fb.i64Const(0)
		fb.localGet(pVal)
		fb.op(wasmOpI64Sub)
		fb.elseOp()
		fb.localGet(pVal)
		fb.endOp()
		fb.localSet(lUval)

		// unum = num < 0 ? (0 - num) : num
		fb.localGet(pNum)
		fb.i64Const(0)
		fb.op(wasmOpI64LtS)
		fb.ifI64()
		fb.i64Const(0)
		fb.localGet(pNum)
		fb.op(wasmOpI64Sub)
		fb.elseOp()
		fb.localGet(pNum)
		fb.endOp()
		fb.localSet(lUnum)

		// 32-bit split
		const mask32 int64 = 0xFFFFFFFF
		fb.localGet(lUval)
		fb.i64Const(mask32)
		fb.op(wasmOpI64And)
		fb.localSet(lA0)
		fb.localGet(lUval)
		fb.i64Const(32)
		fb.op(wasmOpI64ShrU)
		fb.localSet(lA1)

		fb.localGet(lUnum)
		fb.i64Const(mask32)
		fb.op(wasmOpI64And)
		fb.localSet(lB0)
		fb.localGet(lUnum)
		fb.i64Const(32)
		fb.op(wasmOpI64ShrU)
		fb.localSet(lB1)

		// Four 32x32->64 partial products
		fb.localGet(lA0)
		fb.localGet(lB0)
		fb.op(wasmOpI64Mul)
		fb.localSet(lP00)

		fb.localGet(lA0)
		fb.localGet(lB1)
		fb.op(wasmOpI64Mul)
		fb.localSet(lP01)

		fb.localGet(lA1)
		fb.localGet(lB0)
		fb.op(wasmOpI64Mul)
		fb.localSet(lP10)

		fb.localGet(lA1)
		fb.localGet(lB1)
		fb.op(wasmOpI64Mul)
		fb.localSet(lP11)

		// mid = (p00 >>> 32) + (p01 & mask32) + (p10 & mask32)
		fb.localGet(lP00)
		fb.i64Const(32)
		fb.op(wasmOpI64ShrU)
		fb.localGet(lP01)
		fb.i64Const(mask32)
		fb.op(wasmOpI64And)
		fb.op(wasmOpI64Add)
		fb.localGet(lP10)
		fb.i64Const(mask32)
		fb.op(wasmOpI64And)
		fb.op(wasmOpI64Add)
		fb.localSet(lMid)

		// lo = (p00 & mask32) | (mid << 32)
		fb.localGet(lP00)
		fb.i64Const(mask32)
		fb.op(wasmOpI64And)
		fb.localGet(lMid)
		fb.i64Const(32)
		fb.op(wasmOpI64Shl)
		fb.op(wasmOpI64Or)
		fb.localSet(lLo)

		// hi = p11 + (p01 >>> 32) + (p10 >>> 32) + (mid >>> 32)
		fb.localGet(lP11)
		fb.localGet(lP01)
		fb.i64Const(32)
		fb.op(wasmOpI64ShrU)
		fb.op(wasmOpI64Add)
		fb.localGet(lP10)
		fb.i64Const(32)
		fb.op(wasmOpI64ShrU)
		fb.op(wasmOpI64Add)
		fb.localGet(lMid)
		fb.i64Const(32)
		fb.op(wasmOpI64ShrU)
		fb.op(wasmOpI64Add)
		fb.localSet(lHi)

		// 128-bit unsigned long division: (hi*2^64 + lo) / denom
		// If hi >=_u denom then quotient >= 2^64, guaranteed outside signed i64 -> set overflow flag and return 0
		fb.localGet(lHi)
		fb.localGet(pDenom)
		fb.op(wasmOpI64GeU)
		fb.ifVoid()
		{
			fb.i32Store0(1)
			fb.i64Const(0)
			fb.ret()
		}
		fb.endOp()

		// Here 0 <= hi < denom <= 2^63-1, so at every step (rem << 1) | bit <= 2*denom - 1 < 2^64 never overflows
		fb.localGet(lHi)
		fb.localSet(lRem)

		fb.i64Const(0)
		fb.localSet(lUq)

		fb.i32Const(64)
		fb.localSet(lCnt)

		fb.loopV()
		{
			// rem = (rem << 1) | (lo >>> 63)
			fb.localGet(lRem)
			fb.i64Const(1)
			fb.op(wasmOpI64Shl)
			fb.localGet(lLo)
			fb.i64Const(63)
			fb.op(wasmOpI64ShrU)
			fb.op(wasmOpI64Or)
			fb.localSet(lRem)

			// lo <<= 1; uq <<= 1
			fb.localGet(lLo)
			fb.i64Const(1)
			fb.op(wasmOpI64Shl)
			fb.localSet(lLo)

			fb.localGet(lUq)
			fb.i64Const(1)
			fb.op(wasmOpI64Shl)
			fb.localSet(lUq)

			// if rem >=_u denom { rem -= denom; uq |= 1 }
			fb.localGet(lRem)
			fb.localGet(pDenom)
			fb.op(wasmOpI64GeU)
			fb.ifVoid()
			{
				fb.localGet(lRem)
				fb.localGet(pDenom)
				fb.op(wasmOpI64Sub)
				fb.localSet(lRem)

				fb.localGet(lUq)
				fb.i64Const(1)
				fb.op(wasmOpI64Or)
				fb.localSet(lUq)
			}
			fb.endOp()

			// cnt--; if cnt != 0 continue
			fb.localGet(lCnt)
			fb.i32Const(1)
			fb.op(wasmOpI32Sub)
			fb.localTee(lCnt)
			fb.brIf(0)
		}
		fb.endOp()

		// 128-bit slow path performs Euclidean rounding and exact signed i64 overflow checking directly before returning
		fb.localGet(lNeg)
		fb.ifVoid()
		{
			// Negative product: |p| = uq * denom + rem
			fb.localGet(lRem)
			fb.op(wasmOpI64Eqz)
			fb.ifVoid()
			{
				// Exact division: true value = -uq, valid range uq <=_u 2^63 (MinInt64)
				fb.localGet(lUq)
				fb.i64Const(math.MinInt64)
				fb.op(wasmOpI64GtU)
				fb.ifVoid()
				{
					fb.i32Store0(1)
					fb.i64Const(0)
					fb.ret()
				}
				fb.endOp()
				fb.i64Const(0)
				fb.localGet(lUq)
				fb.op(wasmOpI64Sub)
				fb.ret()
			}
			fb.endOp()

			// Negative product with remainder: Euclidean remainder r = denom - rem (0 < r < denom), q_floor = -(uq + 1)
			fb.localGet(pDenom)
			fb.localGet(lRem)
			fb.op(wasmOpI64Sub)
			fb.localSet(lR)

			fb.i32Const(0)
			fb.localSet(lRoundUp)

			// mode == 1 (round_ceil): r > 0 always rounds up
			fb.localGet(pMode)
			fb.i32Const(1)
			fb.op(wasmOpI32Eq)
			fb.ifVoid()
			{
				fb.i32Const(1)
				fb.localSet(lRoundUp)
			}
			fb.endOp()

			// mode == 2 (round_half_even): 2*r > denom or (2*r == denom && q_floor is odd <=> (uq & 1) == 0)
			fb.localGet(pMode)
			fb.i32Const(2)
			fb.op(wasmOpI32Eq)
			fb.ifVoid()
			{
				fb.localGet(lR)
				fb.i64Const(1)
				fb.op(wasmOpI64Shl)
				fb.localSet(lTwoR)

				fb.localGet(lTwoR)
				fb.localGet(pDenom)
				fb.op(wasmOpI64GtU)
				fb.ifVoid()
				{
					fb.i32Const(1)
					fb.localSet(lRoundUp)
				}
				fb.elseOp()
				{
					fb.localGet(lTwoR)
					fb.localGet(pDenom)
					fb.op(wasmOpI64Eq)
					fb.localGet(lUq)
					fb.i64Const(1)
					fb.op(wasmOpI64And)
					fb.op(wasmOpI64Eqz)
					fb.op(wasmOpI32And)
					fb.ifVoid()
					{
						fb.i32Const(1)
						fb.localSet(lRoundUp)
					}
					fb.endOp()
				}
				fb.endOp()
			}
			fb.endOp()

			fb.localGet(lRoundUp)
			fb.ifVoid()
			{
				// Rounded up value = -uq, valid range uq <=_u 2^63
				fb.localGet(lUq)
				fb.i64Const(math.MinInt64)
				fb.op(wasmOpI64GtU)
				fb.ifVoid()
				{
					fb.i32Store0(1)
					fb.i64Const(0)
					fb.ret()
				}
				fb.endOp()
				fb.i64Const(0)
				fb.localGet(lUq)
				fb.op(wasmOpI64Sub)
				fb.ret()
			}
			fb.elseOp()
			{
				// Unrounded value = -(uq + 1), valid range uq <_u 2^63 (i.e., uq <=_u MaxInt64)
				fb.localGet(lUq)
				fb.i64Const(math.MaxInt64)
				fb.op(wasmOpI64GtU)
				fb.ifVoid()
				{
					fb.i32Store0(1)
					fb.i64Const(0)
					fb.ret()
				}
				fb.endOp()
				fb.i64Const(0)
				fb.localGet(lUq)
				fb.op(wasmOpI64Sub)
				fb.i64Const(1)
				fb.op(wasmOpI64Sub)
				fb.ret()
			}
			fb.endOp()
		}
		fb.elseOp()
		{
			// Non-negative product: r = rem, q_floor = uq
			fb.localGet(lRem)
			fb.localSet(lR)

			fb.i32Const(0)
			fb.localSet(lRoundUp)

			fb.localGet(pMode)
			fb.i32Const(1)
			fb.op(wasmOpI32Eq)
			fb.ifVoid()
			{
				fb.localGet(lR)
				fb.i64Const(0)
				fb.op(wasmOpI64Ne)
				fb.ifVoid()
				{
					fb.i32Const(1)
					fb.localSet(lRoundUp)
				}
				fb.endOp()
			}
			fb.endOp()

			fb.localGet(pMode)
			fb.i32Const(2)
			fb.op(wasmOpI32Eq)
			fb.ifVoid()
			{
				fb.localGet(lR)
				fb.i64Const(1)
				fb.op(wasmOpI64Shl)
				fb.localSet(lTwoR)

				fb.localGet(lTwoR)
				fb.localGet(pDenom)
				fb.op(wasmOpI64GtU)
				fb.ifVoid()
				{
					fb.i32Const(1)
					fb.localSet(lRoundUp)
				}
				fb.elseOp()
				{
					fb.localGet(lTwoR)
					fb.localGet(pDenom)
					fb.op(wasmOpI64Eq)
					fb.localGet(lUq)
					fb.i64Const(1)
					fb.op(wasmOpI64And)
					fb.i64Const(0)
					fb.op(wasmOpI64Ne)
					fb.op(wasmOpI32And)
					fb.ifVoid()
					{
						fb.i32Const(1)
						fb.localSet(lRoundUp)
					}
					fb.endOp()
				}
				fb.endOp()
			}
			fb.endOp()

			fb.localGet(lRoundUp)
			fb.ifVoid()
			{
				// Rounded up value = uq + 1, valid range uq <_u MaxInt64
				fb.localGet(lUq)
				fb.i64Const(math.MaxInt64)
				fb.op(wasmOpI64GeU)
				fb.ifVoid()
				{
					fb.i32Store0(1)
					fb.i64Const(0)
					fb.ret()
				}
				fb.endOp()
				fb.localGet(lUq)
				fb.i64Const(1)
				fb.op(wasmOpI64Add)
				fb.ret()
			}
			fb.elseOp()
			{
				// Unrounded value = uq, valid range uq <=_u MaxInt64
				fb.localGet(lUq)
				fb.i64Const(math.MaxInt64)
				fb.op(wasmOpI64GtU)
				fb.ifVoid()
				{
					fb.i32Store0(1)
					fb.i64Const(0)
					fb.ret()
				}
				fb.endOp()
				fb.localGet(lUq)
				fb.ret()
			}
			fb.endOp()
		}
		fb.endOp()
	}
	fb.endOp()

	// mode == 1 (round_ceil)
	fb.localGet(pMode)
	fb.i32Const(1)
	fb.op(wasmOpI32Eq)
	fb.ifVoid()
	{
		fb.localGet(lR)
		fb.i64Const(0)
		fb.op(wasmOpI64Ne)
		fb.ifVoid()
		{
			fb.localGet(lQ)
			fb.i64Const(1)
			fb.op(wasmOpI64Add)
			fb.ret()
		}
		fb.endOp()
		fb.localGet(lQ)
		fb.ret()
	}
	fb.endOp()

	// mode == 2 (round_half_even): compare twoR = r << 1 against denom unsigned to avoid overflow when denom > MaxInt64/2
	fb.localGet(pMode)
	fb.i32Const(2)
	fb.op(wasmOpI32Eq)
	fb.ifVoid()
	{
		fb.localGet(lR)
		fb.i64Const(1)
		fb.op(wasmOpI64Shl)
		fb.localSet(lTwoR)

		fb.localGet(lTwoR)
		fb.localGet(pDenom)
		fb.op(wasmOpI64LtU)
		fb.ifVoid()
		{
			fb.localGet(lQ)
			fb.ret()
		}
		fb.endOp()

		fb.localGet(lTwoR)
		fb.localGet(pDenom)
		fb.op(wasmOpI64GtU)
		fb.ifVoid()
		{
			fb.localGet(lQ)
			fb.i64Const(1)
			fb.op(wasmOpI64Add)
			fb.ret()
		}
		fb.endOp()

		// Tie (2*r == denom): round up to even if q is odd
		fb.localGet(lQ)
		fb.i64Const(1)
		fb.op(wasmOpI64And)
		fb.i64Const(0)
		fb.op(wasmOpI64Ne)
		fb.ifVoid()
		{
			fb.localGet(lQ)
			fb.i64Const(1)
			fb.op(wasmOpI64Add)
			fb.ret()
		}
		fb.endOp()
		fb.localGet(lQ)
		fb.ret()
	}
	fb.endOp()

	// mode == 0 (round_floor) / default
	fb.localGet(lQ)
	return fb.finish()
}

// ---------- Type Exportability Check & Numeric ABI Flattening ----------

func wasmTypeExportable(ty RType) bool {
	switch ty.Kind {
	case TyInt, TyDecimal, TyBool, TyDate, TyOpinion:
		return true
	case TyRecord:
		for _, f := range ty.Fields {
			if !wasmTypeExportable(f.Ty) {
				return false
			}
		}
		return true
	default:
		return false
	}
}

func wasmExprSupported(e *Expr) bool {
	if e == nil {
		return false
	}
	switch e.Kind {
	case ExprInt, ExprDec, ExprBool:
		return true
	case ExprVar:
		if e.Ty != nil && !wasmTypeExportable(*e.Ty) {
			return false
		}
		return true
	case ExprStr:
		// String literals are only valid inside (date "YYYY-MM-DD"); standalone strings cannot be compiled to numeric WASM
		return false
	case ExprCall:
		switch e.Op {
		case "date":
			return len(e.Args) == 1 && e.Args[0] != nil && e.Args[0].Kind == ExprStr
		case "date_diff", "get", "record_lit",
			"=", "!=", "<", "<=", ">", ">=", "+", "-", "mul_bounded", "let",
			"and", "or", "not", "implies", "if",
			"min", "max", "abs", "in", "scale_mul",
			"opinion", "belief", "disbelief", "uncertainty",
			"expected_prob", "decay", "consensus",
			"promote_quorum", "promote_verified":
			if e.Ty != nil && e.Ty.Kind != TyDecLit && !wasmTypeExportable(*e.Ty) {
				return false
			}
			for _, a := range e.Args {
				if !wasmExprSupported(a) {
					return false
				}
			}
			return true
		default:
			return false
		}
	default:
		return false
	}
}

func wasmFieldsExportable(fields []ResolvedField, declCount int) bool {
	if declCount > 0 && len(fields) == 0 {
		return false
	}
	for _, f := range fields {
		if !wasmTypeExportable(f.Ty) {
			return false
		}
	}
	return true
}

func wasmClausesSupported(clauses []RequireClause) bool {
	for _, cl := range clauses {
		if !wasmExprSupported(cl.Expr) {
			return false
		}
	}
	return true
}

func wasmRuleExportable(r RuleDecl) bool {
	return wasmFieldsExportable(r.Resolved, len(r.Inputs)) && wasmClausesSupported(r.Requires)
}

func wasmMemoryExportable(m MemoryDecl) bool {
	return wasmFieldsExportable(m.Resolved, len(m.Inputs)) && wasmClausesSupported(m.Invariants)
}

func wasmTransformExportable(t TransformDecl) bool {
	if !wasmFieldsExportable(t.ResolvedInputs, len(t.Inputs)) {
		return false
	}
	if !wasmFieldsExportable(t.ResolvedOutputs, len(t.Outputs)) {
		return false
	}
	if !wasmClausesSupported(t.Requires) || !wasmClausesSupported(t.Ensures) {
		return false
	}
	for _, em := range t.Emits {
		if !wasmExprSupported(em.Expr) {
			return false
		}
	}
	return true
}

// wasmBinding records the i64 parameter or local indices assigned to a flattened variable/field in a WASM function.
type wasmBinding struct {
	ty        RType
	localIdx  uint32                  // used for scalars (int / decimal / bool / date)
	opLocals  [4]uint32               // used for opinion: [0]=b, [1]=d, [2]=u, [3]=a
	ancLocal  uint32                  // internal V8 opinion ancestry bitmask local (zero ABI change)
	hasAnc    bool                    // whether ancLocal is allocated
	recFields map[string]*wasmBinding // sub-bindings for record fields
}

// wasmSetAncestry is the exported function for passing evidence ancestry: (slot i64, mask i64),
// where slot is the 0-based index of the unit's opinion input.
// Existing export signatures do not include ancestry, so it is passed out-of-band to keep direct .wasm callers compatible.
// The value applies only to the next call; if unset or 0, each input defaults to its own unique bit.
const wasmSetAncestry = "alang_set_ancestry"

// wasmAncestrySlots returns the number of opinion inputs requiring external ancestry for a unit; units without consensus need 0.
func wasmAncestrySlots(fields []ResolvedField, exprs ...*Expr) int {
	if !slices.ContainsFunc(exprs, func(e *Expr) bool { return usesExprOp(e, map[string]bool{"consensus": true}) }) {
		return 0
	}
	n := 0
	var count func(ty RType)
	count = func(ty RType) {
		if ty.Kind == TyOpinion {
			n++
		}
		for _, f := range ty.Fields {
			count(f.Ty)
		}
	}
	for _, f := range fields {
		count(f.Ty)
	}
	return n
}

func wasmCheckAncestrySlots(fields []ResolvedField, clauses []RequireClause) int {
	exprs := make([]*Expr, len(clauses))
	for i, c := range clauses {
		exprs[i] = c.Expr
	}
	return wasmAncestrySlots(fields, exprs...)
}

func wasmTransformAncestrySlots(tr TransformDecl) int {
	var exprs []*Expr
	for _, c := range slices.Concat(tr.Requires, tr.Ensures) {
		exprs = append(exprs, c.Expr)
	}
	for _, em := range tr.Emits {
		exprs = append(exprs, em.Expr)
	}
	return wasmAncestrySlots(tr.ResolvedInputs, exprs...)
}

// addSetAncestry appends wasmSetAncestry after all units so existing export order stays unchanged.
func (m *wasmModule) addSetAncestry() {
	if m.ancestrySlots == 0 {
		return
	}
	fb := newWasmFuncBuilder(2)
	fb.localGet(0)
	fb.i64Const(int64(m.ancestrySlots))
	fb.op(wasmOpI64GeU)
	fb.ifVoid()
	fb.op(wasmOpUnreachable)
	fb.endOp()
	fb.localGet(0)
	fb.i64Const(8)
	fb.op(wasmOpI64Mul)
	fb.op(wasmOpI32WrapI64)
	fb.localGet(1)
	fb.i64Mem(wasmOpI64Store, 0)
	m.addExport(wasmSetAncestry, m.addFunc(makeI64Params(2), nil, fb.finish()))
}

// initInputAncestryRecursive initializes evidence ancestry for input opinion bindings: uses externally set value (clearing it on read) or falls back to 1 << slotIdx.
func initInputAncestryRecursive(fb *wasmFuncBuilder, b *wasmBinding, slotIdx *int, external bool) {
	if b == nil {
		return
	}
	switch b.ty.Kind {
	case TyOpinion:
		loc := fb.allocLocal(wasmValI64)
		b.ancLocal = loc
		b.hasAnc = true
		slot := *slotIdx
		*slotIdx++
		if external {
			fb.i32Const(0)
			fb.i64Mem(wasmOpI64Load, slot)
			fb.localSet(loc)
			fb.i32Const(0)
			fb.i64Const(0)
			fb.i64Mem(wasmOpI64Store, slot)
			fb.localGet(loc)
			fb.op(wasmOpI64Eqz)
			fb.ifVoid()
		}
		fb.i64Const(int64(uint64(1) << uint(slot%64)))
		fb.localSet(loc)
		if external {
			fb.endOp()
		}
	case TyRecord:
		for _, f := range b.ty.Fields {
			if sub, ok := b.recFields[f.Name]; ok {
				initInputAncestryRecursive(fb, sub, slotIdx, external)
			}
		}
	}
}

// bindParamRecursive assigns consecutive i64 parameter indices in field declaration order.
func bindParamRecursive(ty RType, nextIdx *uint32) *wasmBinding {
	b := &wasmBinding{ty: ty}
	switch ty.Kind {
	case TyOpinion:
		for i := 0; i < 4; i++ {
			b.opLocals[i] = *nextIdx
			*nextIdx++
		}
	case TyRecord:
		b.recFields = make(map[string]*wasmBinding, len(ty.Fields))
		for _, f := range ty.Fields {
			b.recFields[f.Name] = bindParamRecursive(f.Ty, nextIdx)
		}
	default:
		b.localIdx = *nextIdx
		*nextIdx++
	}
	return b
}

// bindLocalRecursive allocates matching i64 locals in the function body (for transform outputs and ensures checks).
func bindLocalRecursive(ty RType, fb *wasmFuncBuilder) *wasmBinding {
	b := &wasmBinding{ty: ty}
	switch ty.Kind {
	case TyOpinion:
		for i := 0; i < 4; i++ {
			b.opLocals[i] = fb.allocLocal(wasmValI64)
		}
		b.ancLocal = fb.allocLocal(wasmValI64)
		b.hasAnc = true
	case TyRecord:
		b.recFields = make(map[string]*wasmBinding, len(ty.Fields))
		for _, f := range ty.Fields {
			b.recFields[f.Name] = bindLocalRecursive(f.Ty, fb)
		}
	default:
		b.localIdx = fb.allocLocal(wasmValI64)
	}
	return b
}

// wasmOutputLeaf describes a single i64 leaf exported by a transform (scalar field, or flattened opinion/record leaf).
type wasmOutputLeaf struct {
	exportSuffix string
	topField     string
	fieldPath    []string // nested record access path (excluding top-level field name)
	opinionComp  string   // "" or "b" | "d" | "u" | "a"
	leafTy       RType
}

func flattenOutputLeaves(topField string, path []string, prefix string, ty RType, out *[]wasmOutputLeaf) {
	switch ty.Kind {
	case TyOpinion:
		for _, comp := range []string{"b", "d", "u", "a"} {
			*out = append(*out, wasmOutputLeaf{
				exportSuffix: prefix + "__" + comp,
				topField:     topField,
				fieldPath:    append([]string(nil), path...),
				opinionComp:  comp,
				leafTy:       RType{Kind: TyInt, Min: 0, Max: OpinionScale},
			})
		}
	case TyRecord:
		for _, f := range ty.Fields {
			nextPath := append(append([]string(nil), path...), f.Name)
			flattenOutputLeaves(topField, nextPath, prefix+"__"+f.Name, f.Ty, out)
		}
	default:
		*out = append(*out, wasmOutputLeaf{
			exportSuffix: prefix,
			topField:     topField,
			fieldPath:    append([]string(nil), path...),
			leafTy:       ty,
		})
	}
}

func collectTransformOutputLeaves(outputs []ResolvedField) []wasmOutputLeaf {
	var leaves []wasmOutputLeaf
	for _, f := range outputs {
		flattenOutputLeaves(f.Name, nil, f.Name, f.Ty, &leaves)
	}
	return leaves
}

// ---------- Input/Output Domain & Simplex Validation ----------

// emitFailIfFalse assumes an i32 condition is on top of the stack and immediately returns i32(0) if it is 0.
func emitFailIfFalse(fb *wasmFuncBuilder) {
	fb.op(wasmOpI32Eqz)
	fb.ifVoid()
	fb.i32Const(0)
	fb.ret()
	fb.endOp()
}

// emitDomainCheck emits complete bounds / bool 0|1 / date range / opinion simplex checks for a binding, returning 0 on any failure.
func emitDomainCheck(fb *wasmFuncBuilder, b *wasmBinding, ty RType) {
	switch ty.Kind {
	case TyInt, TyDecimal:
		// ty.Min <= v && v <= ty.Max
		fb.localGet(b.localIdx)
		fb.i64Const(ty.Min)
		fb.op(wasmOpI64GeS)
		fb.localGet(b.localIdx)
		fb.i64Const(ty.Max)
		fb.op(wasmOpI64LeS)
		fb.op(wasmOpI32And)
		emitFailIfFalse(fb)

	case TyBool:
		// v == 0 || v == 1 (unsigned <= 1 simultaneously rejects negative values and >= 2)
		fb.localGet(b.localIdx)
		fb.i64Const(1)
		fb.op(wasmOpI64LeU)
		emitFailIfFalse(fb)

	case TyDate:
		// dayMin <= v && v <= dayMax, matching the VM's isIsoDateVM
		fb.localGet(b.localIdx)
		fb.i64Const(dayMin)
		fb.op(wasmOpI64GeS)
		fb.localGet(b.localIdx)
		fb.i64Const(dayMax)
		fb.op(wasmOpI64LeS)
		fb.op(wasmOpI32And)
		emitFailIfFalse(fb)

	case TyOpinion:
		// 0 <= b,d,u,a <= 1_000_000 (checked via unsigned <= 1_000_000) and b + d + u == 1_000_000
		for i := 0; i < 4; i++ {
			fb.localGet(b.opLocals[i])
			fb.i64Const(OpinionScale)
			fb.op(wasmOpI64LeU)
			if i > 0 {
				fb.op(wasmOpI32And)
			}
		}
		emitFailIfFalse(fb)
		fb.localGet(b.opLocals[0])
		fb.localGet(b.opLocals[1])
		fb.op(wasmOpI64Add)
		fb.localGet(b.opLocals[2])
		fb.op(wasmOpI64Add)
		fb.i64Const(OpinionScale)
		fb.op(wasmOpI64Eq)
		emitFailIfFalse(fb)

	case TyRecord:
		for _, f := range ty.Fields {
			if sub, ok := b.recFields[f.Name]; ok {
				emitDomainCheck(fb, sub, f.Ty)
			}
		}
	}
}

// ---------- Expression WASM Bytecode Emitter ----------

type wasmCodegen struct {
	mod          *wasmModule
	fb           *wasmFuncBuilder
	vars         map[string]*wasmBinding
	trackPromoOk bool
	promoOkLocal uint32 // used when trackPromoOk is true (i32, initialized to 1)
}

func (cg *wasmCodegen) clearPromoOkIfFalse() {
	if !cg.trackPromoOk {
		cg.fb.op(wasmOpDrop)
		return
	}
	cg.fb.op(wasmOpI32Eqz)
	cg.fb.ifVoid()
	cg.fb.i32Const(0)
	cg.fb.localSet(cg.promoOkLocal)
	cg.fb.endOp()
}

func roundModeCode(mode string) int32 {
	switch mode {
	case "round_ceil":
		return 1
	case "round_half_even":
		return 2
	default:
		return 0 // round_floor
	}
}

func exprIsBool(e *Expr) bool {
	if e == nil {
		return false
	}
	if e.Ty != nil {
		return e.Ty.Kind == TyBool
	}
	switch e.Kind {
	case ExprBool:
		return true
	case ExprCall:
		switch e.Op {
		case "=", "!=", "<", "<=", ">", ">=", "and", "or", "not", "implies", "in":
			return true
		case "if":
			if len(e.Args) >= 2 {
				return exprIsBool(e.Args[1])
			}
		case "let":
			if len(e.Args) >= 2 {
				return exprIsBool(e.Args[1])
			}
		case "promote_quorum", "promote_verified":
			if len(e.Args) >= 1 {
				return exprIsBool(e.Args[0])
			}
		}
	}
	return false
}

func decimalLiteralScaled(e *Expr) int64 {
	if e.Ty != nil && e.Ty.Kind == TyDecimal {
		return e.Ty.Min
	}
	scale := max(fracLength(e.Str), 1)
	v, _ := scaleDecimalRaw(e.Str, scale)
	return v
}

// withLetBinding evaluates a local binding (let ((name valExpr)) body), binds it in scope, and restores any shadowed outer binding afterward.
func (cg *wasmCodegen) withLetBinding(name string, valExpr *Expr, emitBody func() error) error {
	var ty RType
	if valExpr != nil && valExpr.Ty != nil {
		ty = *valExpr.Ty
	} else if exprIsBool(valExpr) {
		ty = RType{Kind: TyBool}
	} else {
		ty = RType{Kind: TyInt}
	}
	b := bindLocalRecursive(ty, cg.fb)
	if err := cg.emitExprToBinding(valExpr, b, ty); err != nil {
		return err
	}
	prev, hadPrev := cg.vars[name]
	cg.vars[name] = b
	err := emitBody()
	if hadPrev {
		cg.vars[name] = prev
	} else {
		delete(cg.vars, name)
	}
	return err
}

// resolveBinding attempts to map a static path (variable or nested get) directly to an existing wasmBinding.
func (cg *wasmCodegen) resolveBinding(e *Expr) (*wasmBinding, bool) {
	if e == nil {
		return nil, false
	}
	if e.Kind == ExprVar {
		b, ok := cg.vars[e.Name]
		return b, ok
	}
	if e.Kind == ExprCall && e.Op == "get" && len(e.Args) == 1 {
		parent, ok := cg.resolveBinding(e.Args[0])
		if !ok || parent.recFields == nil {
			return nil, false
		}
		sub, ok := parent.recFields[e.Name]
		return sub, ok
	}
	return nil, false
}

// emitPromoGate checks promote_quorum / promote_verified conditions when trackPromoOk is enabled.
func (cg *wasmCodegen) emitPromoGate(e *Expr) error {
	if !cg.trackPromoOk {
		return nil
	}
	switch e.Op {
	case "promote_quorum":
		if len(e.Args) != 4 {
			return fmt.Errorf("promote_quorum expects 4 args")
		}
		lb := cg.fb.allocLocal(wasmValI64)
		ld := cg.fb.allocLocal(wasmValI64)
		lu := cg.fb.allocLocal(wasmValI64)
		la := cg.fb.allocLocal(wasmValI64)
		if err := cg.emitOpinionToLocals(e.Args[1], lb, ld, lu, la); err != nil {
			return err
		}
		cg.fb.localGet(lb)
		if err := cg.emitI64(e.Args[2]); err != nil {
			return err
		}
		cg.fb.op(wasmOpI64GeS)
		cg.fb.localGet(lu)
		if err := cg.emitI64(e.Args[3]); err != nil {
			return err
		}
		cg.fb.op(wasmOpI64LeS)
		cg.fb.op(wasmOpI32And)
		cg.clearPromoOkIfFalse()
	case "promote_verified":
		if len(e.Args) != 2 {
			return fmt.Errorf("promote_verified expects 2 args")
		}
		if err := cg.emitBool(e.Args[1]); err != nil {
			return err
		}
		cg.clearPromoOkIfFalse()
	}
	return nil
}

// emitRecordField extracts the target field along a path from any record expression and emits its value (i32 for bool, i64 for other scalars).
func (cg *wasmCodegen) emitRecordField(recExpr *Expr, path []string, expectBool bool) error {
	if len(path) == 0 {
		if expectBool {
			return cg.emitBool(recExpr)
		}
		return cg.emitI64(recExpr)
	}
	if b, ok := cg.resolveBinding(recExpr); ok {
		cur := b
		for _, seg := range path {
			if cur.recFields == nil {
				return fmt.Errorf("record field %q not found", seg)
			}
			next, exists := cur.recFields[seg]
			if !exists {
				return fmt.Errorf("record field %q not found", seg)
			}
			cur = next
		}
		cg.fb.localGet(cur.localIdx)
		if expectBool {
			cg.fb.i64Const(0)
			cg.fb.op(wasmOpI64Ne)
		}
		return nil
	}
	if recExpr.Kind == ExprCall {
		switch recExpr.Op {
		case "record_lit":
			for i, fn := range recExpr.FieldNames {
				if fn == path[0] {
					return cg.emitRecordField(recExpr.Args[i], path[1:], expectBool)
				}
			}
			return fmt.Errorf("record_lit missing field %q", path[0])
		case "get":
			fullPath := append([]string{recExpr.Name}, path...)
			return cg.emitRecordField(recExpr.Args[0], fullPath, expectBool)
		case "if":
			if err := cg.emitBool(recExpr.Args[0]); err != nil {
				return err
			}
			if expectBool {
				cg.fb.ifI32()
			} else {
				cg.fb.ifI64()
			}
			if err := cg.emitRecordField(recExpr.Args[1], path, expectBool); err != nil {
				return err
			}
			cg.fb.elseOp()
			if err := cg.emitRecordField(recExpr.Args[2], path, expectBool); err != nil {
				return err
			}
			cg.fb.endOp()
			return nil
		case "let":
			return cg.withLetBinding(recExpr.Name, recExpr.Args[0], func() error {
				return cg.emitRecordField(recExpr.Args[1], path, expectBool)
			})
		case "promote_quorum", "promote_verified":
			if err := cg.emitPromoGate(recExpr); err != nil {
				return err
			}
			return cg.emitRecordField(recExpr.Args[0], path, expectBool)
		}
	}
	return fmt.Errorf("cannot extract record field %v from expr kind %s", path, recExpr.Kind)
}

// emitRecordOpinionToLocals extracts an opinion field along a path from a record expression into (lb, ld, lu, la) and an optional ancestry local.
func (cg *wasmCodegen) emitRecordOpinionToLocals(recExpr *Expr, path []string, lb, ld, lu, la uint32) error {
	return cg.emitRecordOpinionToLocalsAnc(recExpr, path, lb, ld, lu, la, nil)
}

func (cg *wasmCodegen) emitRecordOpinionToLocalsAnc(recExpr *Expr, path []string, lb, ld, lu, la uint32, lanc *uint32) error {
	if len(path) == 0 {
		return cg.emitOpinionToLocalsAnc(recExpr, lb, ld, lu, la, lanc)
	}
	if b, ok := cg.resolveBinding(recExpr); ok {
		cur := b
		for _, seg := range path {
			if cur.recFields == nil {
				return fmt.Errorf("record opinion field %q not found", seg)
			}
			next, exists := cur.recFields[seg]
			if !exists {
				return fmt.Errorf("record opinion field %q not found", seg)
			}
			cur = next
		}
		cg.fb.localGet(cur.opLocals[0])
		cg.fb.localSet(lb)
		cg.fb.localGet(cur.opLocals[1])
		cg.fb.localSet(ld)
		cg.fb.localGet(cur.opLocals[2])
		cg.fb.localSet(lu)
		cg.fb.localGet(cur.opLocals[3])
		cg.fb.localSet(la)
		if lanc != nil {
			if cur.hasAnc {
				cg.fb.localGet(cur.ancLocal)
			} else {
				cg.fb.i64Const(0)
			}
			cg.fb.localSet(*lanc)
		}
		return nil
	}
	if recExpr.Kind == ExprCall {
		switch recExpr.Op {
		case "record_lit":
			for i, fn := range recExpr.FieldNames {
				if fn == path[0] {
					return cg.emitRecordOpinionToLocalsAnc(recExpr.Args[i], path[1:], lb, ld, lu, la, lanc)
				}
			}
			return fmt.Errorf("record_lit missing field %q", path[0])
		case "get":
			fullPath := append([]string{recExpr.Name}, path...)
			return cg.emitRecordOpinionToLocalsAnc(recExpr.Args[0], fullPath, lb, ld, lu, la, lanc)
		case "if":
			if err := cg.emitBool(recExpr.Args[0]); err != nil {
				return err
			}
			cg.fb.ifVoid()
			if err := cg.emitRecordOpinionToLocalsAnc(recExpr.Args[1], path, lb, ld, lu, la, lanc); err != nil {
				return err
			}
			cg.fb.elseOp()
			if err := cg.emitRecordOpinionToLocalsAnc(recExpr.Args[2], path, lb, ld, lu, la, lanc); err != nil {
				return err
			}
			cg.fb.endOp()
			return nil
		case "let":
			return cg.withLetBinding(recExpr.Name, recExpr.Args[0], func() error {
				return cg.emitRecordOpinionToLocalsAnc(recExpr.Args[1], path, lb, ld, lu, la, lanc)
			})
		case "promote_quorum", "promote_verified":
			if err := cg.emitPromoGate(recExpr); err != nil {
				return err
			}
			return cg.emitRecordOpinionToLocalsAnc(recExpr.Args[0], path, lb, ld, lu, la, lanc)
		}
	}
	return fmt.Errorf("cannot extract opinion field %v", path)
}

// emitOpinionToLocals writes the four components (b, d, u, a) of an opinion expression into the target i64 locals.
func (cg *wasmCodegen) emitOpinionToLocals(e *Expr, lb, ld, lu, la uint32) error {
	return cg.emitOpinionToLocalsAnc(e, lb, ld, lu, la, nil)
}

func (cg *wasmCodegen) emitOpinionToLocalsAnc(e *Expr, lb, ld, lu, la uint32, lanc *uint32) error {
	if b, ok := cg.resolveBinding(e); ok {
		cg.fb.localGet(b.opLocals[0])
		cg.fb.localSet(lb)
		cg.fb.localGet(b.opLocals[1])
		cg.fb.localSet(ld)
		cg.fb.localGet(b.opLocals[2])
		cg.fb.localSet(lu)
		cg.fb.localGet(b.opLocals[3])
		cg.fb.localSet(la)
		if lanc != nil {
			if b.hasAnc {
				cg.fb.localGet(b.ancLocal)
			} else {
				cg.fb.i64Const(0)
			}
			cg.fb.localSet(*lanc)
		}
		return nil
	}
	if e.Kind != ExprCall {
		return fmt.Errorf("expected opinion expression, got %s", e.Kind)
	}
	switch e.Op {
	case "get":
		return cg.emitRecordOpinionToLocalsAnc(e.Args[0], []string{e.Name}, lb, ld, lu, la, lanc)

	case "opinion":
		if len(e.Args) != 4 {
			return fmt.Errorf("opinion expects 4 args")
		}
		if err := cg.emitI64(e.Args[0]); err != nil {
			return err
		}
		cg.fb.localSet(lb)
		if err := cg.emitI64(e.Args[1]); err != nil {
			return err
		}
		cg.fb.localSet(ld)
		if err := cg.emitI64(e.Args[2]); err != nil {
			return err
		}
		cg.fb.localSet(lu)
		if err := cg.emitI64(e.Args[3]); err != nil {
			return err
		}
		cg.fb.localSet(la)
		if lanc != nil {
			cg.fb.i64Const(0)
			cg.fb.localSet(*lanc)
		}
		// Validate simplex axiom for dynamically constructed opinion
		if cg.trackPromoOk {
			cg.fb.localGet(lb)
			cg.fb.i64Const(OpinionScale)
			cg.fb.op(wasmOpI64LeU)
			cg.fb.localGet(ld)
			cg.fb.i64Const(OpinionScale)
			cg.fb.op(wasmOpI64LeU)
			cg.fb.op(wasmOpI32And)
			cg.fb.localGet(lu)
			cg.fb.i64Const(OpinionScale)
			cg.fb.op(wasmOpI64LeU)
			cg.fb.op(wasmOpI32And)
			cg.fb.localGet(la)
			cg.fb.i64Const(OpinionScale)
			cg.fb.op(wasmOpI64LeU)
			cg.fb.op(wasmOpI32And)
			cg.fb.localGet(lb)
			cg.fb.localGet(ld)
			cg.fb.op(wasmOpI64Add)
			cg.fb.localGet(lu)
			cg.fb.op(wasmOpI64Add)
			cg.fb.i64Const(OpinionScale)
			cg.fb.op(wasmOpI64Eq)
			cg.fb.op(wasmOpI32And)
			cg.clearPromoOkIfFalse()
		}
		return nil

	case "decay":
		if len(e.Args) != 2 {
			return fmt.Errorf("decay expects 2 args")
		}
		sb := cg.fb.allocLocal(wasmValI64)
		sd := cg.fb.allocLocal(wasmValI64)
		su := cg.fb.allocLocal(wasmValI64)
		sa := cg.fb.allocLocal(wasmValI64)
		if err := cg.emitOpinionToLocalsAnc(e.Args[0], sb, sd, su, sa, lanc); err != nil {
			return err
		}
		// Clamp factorPPM to [0..OpinionScale] (matching OpinionDecay)
		lf := cg.fb.allocLocal(wasmValI64)
		if err := cg.emitI64(e.Args[1]); err != nil {
			return err
		}
		cg.fb.localTee(lf)
		cg.fb.i64Const(0)
		cg.fb.op(wasmOpI64LtS)
		cg.fb.ifVoid()
		cg.fb.i64Const(0)
		cg.fb.localSet(lf)
		cg.fb.endOp()
		cg.fb.localGet(lf)
		cg.fb.i64Const(OpinionScale)
		cg.fb.op(wasmOpI64GtS)
		cg.fb.ifVoid()
		cg.fb.i64Const(OpinionScale)
		cg.fb.localSet(lf)
		cg.fb.endOp()

		scaleMulFn := cg.mod.ensureScaleMul()
		// nb = scale_mul(sb, lf, OpinionScale, round_floor)
		cg.fb.localGet(sb)
		cg.fb.localGet(lf)
		cg.fb.i64Const(OpinionScale)
		cg.fb.i32Const(0)
		cg.fb.call(scaleMulFn)
		cg.fb.localSet(lb)

		// nd = scale_mul(sd, lf, OpinionScale, round_floor)
		cg.fb.localGet(sd)
		cg.fb.localGet(lf)
		cg.fb.i64Const(OpinionScale)
		cg.fb.i32Const(0)
		cg.fb.call(scaleMulFn)
		cg.fb.localSet(ld)

		// nu = max(0, OpinionScale - nb - nd)
		cg.fb.i64Const(OpinionScale)
		cg.fb.localGet(lb)
		cg.fb.op(wasmOpI64Sub)
		cg.fb.localGet(ld)
		fbSub := cg.fb
		fbSub.op(wasmOpI64Sub)
		fbSub.localTee(lu)
		fbSub.i64Const(0)
		fbSub.op(wasmOpI64LtS)
		fbSub.ifVoid()
		fbSub.i64Const(0)
		fbSub.localSet(lu)
		fbSub.endOp()

		// na = sa
		cg.fb.localGet(sa)
		cg.fb.localSet(la)
		return nil

	case "consensus":
		if len(e.Args) != 2 {
			return fmt.Errorf("consensus expects 2 args")
		}
		b1 := cg.fb.allocLocal(wasmValI64)
		d1 := cg.fb.allocLocal(wasmValI64)
		u1 := cg.fb.allocLocal(wasmValI64)
		a1 := cg.fb.allocLocal(wasmValI64)
		anc1 := cg.fb.allocLocal(wasmValI64)
		b2 := cg.fb.allocLocal(wasmValI64)
		d2 := cg.fb.allocLocal(wasmValI64)
		u2 := cg.fb.allocLocal(wasmValI64)
		a2 := cg.fb.allocLocal(wasmValI64)
		anc2 := cg.fb.allocLocal(wasmValI64)
		lk := cg.fb.allocLocal(wasmValI64)
		if err := cg.emitOpinionToLocalsAnc(e.Args[0], b1, d1, u1, a1, &anc1); err != nil {
			return err
		}
		if err := cg.emitOpinionToLocalsAnc(e.Args[1], b2, d2, u2, a2, &anc2); err != nil {
			return err
		}
		if cg.trackPromoOk {
			// V8 echo-chamber check: anc1 != 0 && anc2 != 0 && (anc1 & anc2) != 0 => clear promoOk
			cg.fb.localGet(anc1)
			cg.fb.i64Const(0)
			cg.fb.op(wasmOpI64Ne)
			cg.fb.localGet(anc2)
			cg.fb.i64Const(0)
			cg.fb.op(wasmOpI64Ne)
			cg.fb.op(wasmOpI32And)
			cg.fb.localGet(anc1)
			cg.fb.localGet(anc2)
			cg.fb.op(wasmOpI64And)
			cg.fb.i64Const(0)
			cg.fb.op(wasmOpI64Ne)
			cg.fb.op(wasmOpI32And)
			cg.fb.op(wasmOpI32Eqz)
			cg.clearPromoOkIfFalse()
		}
		if lanc != nil {
			cg.fb.localGet(anc1)
			cg.fb.localGet(anc2)
			cg.fb.op(wasmOpI64Or)
			cg.fb.localSet(*lanc)
		}

		// k = u1*S + u2*S - u1*u2 (all <= 2e12, never overflows i64)
		cg.fb.localGet(u1)
		cg.fb.i64Const(OpinionScale)
		cg.fb.op(wasmOpI64Mul)
		cg.fb.localGet(u2)
		cg.fb.i64Const(OpinionScale)
		cg.fb.op(wasmOpI64Mul)
		cg.fb.op(wasmOpI64Add)
		cg.fb.localGet(u1)
		cg.fb.localGet(u2)
		cg.fb.op(wasmOpI64Mul)
		cg.fb.op(wasmOpI64Sub)
		cg.fb.localSet(lk)

		// na = (a1 + a2) / 2
		cg.fb.localGet(a1)
		cg.fb.localGet(a2)
		cg.fb.op(wasmOpI64Add)
		cg.fb.i64Const(2)
		cg.fb.op(wasmOpI64DivS)
		cg.fb.localSet(la)

		// If (u1 == 0 && u2 == 0) || k <= 0: take equal-weight average
		cg.fb.localGet(u1)
		cg.fb.op(wasmOpI64Eqz)
		cg.fb.localGet(u2)
		cg.fb.op(wasmOpI64Eqz)
		cg.fb.op(wasmOpI32And)
		cg.fb.localGet(lk)
		cg.fb.i64Const(0)
		cg.fb.op(wasmOpI64LeS)
		cg.fb.op(wasmOpI32Or)
		cg.fb.ifVoid()
		{
			cg.fb.localGet(b1)
			cg.fb.localGet(b2)
			cg.fb.op(wasmOpI64Add)
			cg.fb.i64Const(2)
			cg.fb.op(wasmOpI64DivS)
			cg.fb.localSet(lb)

			cg.fb.i64Const(OpinionScale)
			cg.fb.localGet(lb)
			cg.fb.op(wasmOpI64Sub)
			cg.fb.localSet(ld)

			cg.fb.i64Const(0)
			cg.fb.localSet(lu)
		}
		cg.fb.elseOp()
		{
			// nb = ((b1*u2 + b2*u1) * S) / k (max <= 1e18 < MaxInt64)
			cg.fb.localGet(b1)
			cg.fb.localGet(u2)
			cg.fb.op(wasmOpI64Mul)
			cg.fb.localGet(b2)
			cg.fb.localGet(u1)
			cg.fb.op(wasmOpI64Mul)
			cg.fb.op(wasmOpI64Add)
			cg.fb.i64Const(OpinionScale)
			cg.fb.op(wasmOpI64Mul)
			cg.fb.localGet(lk)
			cg.fb.op(wasmOpI64DivS)
			cg.fb.localSet(lb)

			// nd = ((d1*u2 + d2*u1) * S) / k
			cg.fb.localGet(d1)
			cg.fb.localGet(u2)
			cg.fb.op(wasmOpI64Mul)
			cg.fb.localGet(d2)
			cg.fb.localGet(u1)
			cg.fb.op(wasmOpI64Mul)
			cg.fb.op(wasmOpI64Add)
			cg.fb.i64Const(OpinionScale)
			cg.fb.op(wasmOpI64Mul)
			cg.fb.localGet(lk)
			cg.fb.op(wasmOpI64DivS)
			cg.fb.localSet(ld)

			// nu = S - nb - nd; if nu < 0 then clamp nu = 0 and set nd = S - nb if needed
			cg.fb.i64Const(OpinionScale)
			cg.fb.localGet(lb)
			cg.fb.op(wasmOpI64Sub)
			cg.fb.localGet(ld)
			cg.fb.op(wasmOpI64Sub)
			cg.fb.localTee(lu)
			cg.fb.i64Const(0)
			cg.fb.op(wasmOpI64LtS)
			cg.fb.ifVoid()
			{
				cg.fb.i64Const(0)
				cg.fb.localSet(lu)
				cg.fb.localGet(lb)
				cg.fb.localGet(ld)
				cg.fb.op(wasmOpI64Add)
				cg.fb.i64Const(OpinionScale)
				cg.fb.op(wasmOpI64GtS)
				cg.fb.ifVoid()
				{
					cg.fb.i64Const(OpinionScale)
					cg.fb.localGet(lb)
					cg.fb.op(wasmOpI64Sub)
					cg.fb.localSet(ld)
				}
				cg.fb.endOp()
			}
			cg.fb.endOp()
		}
		cg.fb.endOp()
		return nil

	case "if":
		if err := cg.emitBool(e.Args[0]); err != nil {
			return err
		}
		cg.fb.ifVoid()
		if err := cg.emitOpinionToLocalsAnc(e.Args[1], lb, ld, lu, la, lanc); err != nil {
			return err
		}
		cg.fb.elseOp()
		if err := cg.emitOpinionToLocalsAnc(e.Args[2], lb, ld, lu, la, lanc); err != nil {
			return err
		}
		cg.fb.endOp()
		return nil

	case "let":
		return cg.withLetBinding(e.Name, e.Args[0], func() error {
			return cg.emitOpinionToLocalsAnc(e.Args[1], lb, ld, lu, la, lanc)
		})

	case "promote_quorum", "promote_verified":
		if err := cg.emitPromoGate(e); err != nil {
			return err
		}
		return cg.emitOpinionToLocalsAnc(e.Args[0], lb, ld, lu, la, lanc)
	}
	return fmt.Errorf("unsupported opinion op %q", e.Op)
}

func opinionCompIndex(comp string) int {
	switch comp {
	case "b":
		return 0
	case "d":
		return 1
	case "u":
		return 2
	case "a":
		return 3
	default:
		return 0
	}
}

// emitOpinionComp computes a single component of an opinion expression and pushes it onto the stack (i64).
func (cg *wasmCodegen) emitOpinionComp(e *Expr, comp string) error {
	idx := opinionCompIndex(comp)
	if b, ok := cg.resolveBinding(e); ok {
		cg.fb.localGet(b.opLocals[idx])
		return nil
	}
	if e.Kind == ExprCall && e.Op == "opinion" && !cg.trackPromoOk && len(e.Args) == 4 {
		return cg.emitI64(e.Args[idx])
	}
	lb := cg.fb.allocLocal(wasmValI64)
	ld := cg.fb.allocLocal(wasmValI64)
	lu := cg.fb.allocLocal(wasmValI64)
	la := cg.fb.allocLocal(wasmValI64)
	if err := cg.emitOpinionToLocals(e, lb, ld, lu, la); err != nil {
		return err
	}
	locs := [4]uint32{lb, ld, lu, la}
	cg.fb.localGet(locs[idx])
	return nil
}

// emitI64 emits instructions for an int/decimal/date expression, pushing one i64 onto the stack.
func (cg *wasmCodegen) emitI64(e *Expr) error {
	if e == nil {
		return fmt.Errorf("nil i64 expression")
	}
	switch e.Kind {
	case ExprInt:
		cg.fb.i64Const(e.Int)
		return nil
	case ExprDec:
		cg.fb.i64Const(decimalLiteralScaled(e))
		return nil
	case ExprBool:
		if e.Bool {
			cg.fb.i64Const(1)
		} else {
			cg.fb.i64Const(0)
		}
		return nil
	case ExprVar:
		b, ok := cg.vars[e.Name]
		if !ok {
			return fmt.Errorf("undefined variable %q", e.Name)
		}
		cg.fb.localGet(b.localIdx)
		return nil
	case ExprCall:
		switch e.Op {
		case "date":
			cg.fb.i64Const(IsoToDay(e.Args[0].Str))
			return nil
		case "date_diff":
			if err := cg.emitI64(e.Args[0]); err != nil {
				return err
			}
			if err := cg.emitI64(e.Args[1]); err != nil {
				return err
			}
			cg.fb.op(wasmOpI64Sub)
			return nil
		case "let":
			return cg.withLetBinding(e.Name, e.Args[0], func() error {
				return cg.emitI64(e.Args[1])
			})
		case "get":
			return cg.emitRecordField(e.Args[0], []string{e.Name}, false)
		case "+":
			if !cg.trackPromoOk {
				if err := cg.emitI64(e.Args[0]); err != nil {
					return err
				}
				for i := 1; i < len(e.Args); i++ {
					if err := cg.emitI64(e.Args[i]); err != nil {
						return err
					}
					cg.fb.op(wasmOpI64Add)
				}
				return nil
			}
			la := cg.fb.allocLocal(wasmValI64)
			lb := cg.fb.allocLocal(wasmValI64)
			ls := cg.fb.allocLocal(wasmValI64)
			if err := cg.emitI64(e.Args[0]); err != nil {
				return err
			}
			cg.fb.localSet(la)
			for i := 1; i < len(e.Args); i++ {
				if err := cg.emitI64(e.Args[i]); err != nil {
					return err
				}
				cg.fb.localSet(lb)
				cg.fb.localGet(la)
				cg.fb.localGet(lb)
				cg.fb.op(wasmOpI64Add)
				cg.fb.localSet(ls)
				// signed add overflow <=> ((a ^ s) & (b ^ s)) < 0
				cg.fb.localGet(la)
				cg.fb.localGet(ls)
				cg.fb.op(wasmOpI64Xor)
				cg.fb.localGet(lb)
				cg.fb.localGet(ls)
				cg.fb.op(wasmOpI64Xor)
				cg.fb.op(wasmOpI64And)
				cg.fb.i64Const(0)
				cg.fb.op(wasmOpI64GeS)
				cg.clearPromoOkIfFalse()
				cg.fb.localGet(ls)
				cg.fb.localSet(la)
			}
			cg.fb.localGet(la)
			return nil
		case "mul_bounded":
			if !cg.trackPromoOk {
				if err := cg.emitI64(e.Args[0]); err != nil {
					return err
				}
				if err := cg.emitI64(e.Args[1]); err != nil {
					return err
				}
				cg.fb.op(wasmOpI64Mul)
				return nil
			}
			la := cg.fb.allocLocal(wasmValI64)
			lb := cg.fb.allocLocal(wasmValI64)
			lp := cg.fb.allocLocal(wasmValI64)
			if err := cg.emitI64(e.Args[0]); err != nil {
				return err
			}
			cg.fb.localSet(la)
			if err := cg.emitI64(e.Args[1]); err != nil {
				return err
			}
			cg.fb.localSet(lb)
			cg.fb.localGet(la)
			cg.fb.localGet(lb)
			cg.fb.op(wasmOpI64Mul)
			cg.fb.localSet(lp)
			// Trap-free signed 64-bit multiplication overflow check:
			// if lb == 0 -> ok; else if la == MinInt64 && lb == -1 -> overflow; else (lp / lb) == la
			cg.fb.localGet(lb)
			cg.fb.op(wasmOpI64Eqz)
			cg.fb.ifI32()
			{
				cg.fb.i32Const(1)
			}
			cg.fb.elseOp()
			{
				cg.fb.localGet(la)
				cg.fb.i64Const(math.MinInt64)
				cg.fb.op(wasmOpI64Eq)
				cg.fb.localGet(lb)
				cg.fb.i64Const(-1)
				cg.fb.op(wasmOpI64Eq)
				cg.fb.op(wasmOpI32And)
				cg.fb.ifI32()
				{
					cg.fb.i32Const(0)
				}
				cg.fb.elseOp()
				{
					cg.fb.localGet(lp)
					cg.fb.localGet(lb)
					cg.fb.op(wasmOpI64DivS)
					cg.fb.localGet(la)
					cg.fb.op(wasmOpI64Eq)
				}
				cg.fb.endOp()
			}
			cg.fb.endOp()
			cg.clearPromoOkIfFalse()
			cg.fb.localGet(lp)
			return nil
		case "-":
			if !cg.trackPromoOk {
				if err := cg.emitI64(e.Args[0]); err != nil {
					return err
				}
				if err := cg.emitI64(e.Args[1]); err != nil {
					return err
				}
				cg.fb.op(wasmOpI64Sub)
				return nil
			}
			la := cg.fb.allocLocal(wasmValI64)
			lb := cg.fb.allocLocal(wasmValI64)
			ld := cg.fb.allocLocal(wasmValI64)
			if err := cg.emitI64(e.Args[0]); err != nil {
				return err
			}
			cg.fb.localSet(la)
			if err := cg.emitI64(e.Args[1]); err != nil {
				return err
			}
			cg.fb.localSet(lb)
			cg.fb.localGet(la)
			cg.fb.localGet(lb)
			cg.fb.op(wasmOpI64Sub)
			cg.fb.localSet(ld)
			// signed sub overflow <=> ((a ^ b) & (a ^ d)) < 0
			cg.fb.localGet(la)
			cg.fb.localGet(lb)
			cg.fb.op(wasmOpI64Xor)
			cg.fb.localGet(la)
			cg.fb.localGet(ld)
			cg.fb.op(wasmOpI64Xor)
			cg.fb.op(wasmOpI64And)
			cg.fb.i64Const(0)
			cg.fb.op(wasmOpI64GeS)
			cg.clearPromoOkIfFalse()
			cg.fb.localGet(ld)
			return nil
		case "min":
			la := cg.fb.allocLocal(wasmValI64)
			lb := cg.fb.allocLocal(wasmValI64)
			if err := cg.emitI64(e.Args[0]); err != nil {
				return err
			}
			cg.fb.localTee(la)
			if err := cg.emitI64(e.Args[1]); err != nil {
				return err
			}
			cg.fb.localTee(lb)
			cg.fb.localGet(la)
			cg.fb.localGet(lb)
			cg.fb.op(wasmOpI64LeS)
			cg.fb.op(wasmOpSelect)
			return nil
		case "max":
			la := cg.fb.allocLocal(wasmValI64)
			lb := cg.fb.allocLocal(wasmValI64)
			if err := cg.emitI64(e.Args[0]); err != nil {
				return err
			}
			cg.fb.localTee(la)
			if err := cg.emitI64(e.Args[1]); err != nil {
				return err
			}
			cg.fb.localTee(lb)
			cg.fb.localGet(la)
			cg.fb.localGet(lb)
			cg.fb.op(wasmOpI64GeS)
			cg.fb.op(wasmOpSelect)
			return nil
		case "abs":
			lx := cg.fb.allocLocal(wasmValI64)
			if err := cg.emitI64(e.Args[0]); err != nil {
				return err
			}
			cg.fb.localTee(lx)
			cg.fb.i64Const(0)
			cg.fb.op(wasmOpI64LtS)
			cg.fb.ifI64()
			{
				cg.fb.localGet(lx)
				cg.fb.i64Const(math.MinInt64)
				cg.fb.op(wasmOpI64Eq)
				cg.fb.ifI64()
				if cg.trackPromoOk {
					cg.fb.i32Const(0)
					cg.fb.localSet(cg.promoOkLocal)
				}
				cg.fb.i64Const(0)
				cg.fb.elseOp()
				cg.fb.i64Const(0)
				cg.fb.localGet(lx)
				cg.fb.op(wasmOpI64Sub)
				cg.fb.endOp()
			}
			cg.fb.elseOp()
			cg.fb.localGet(lx)
			cg.fb.endOp()
			return nil
		case "if":
			if err := cg.emitBool(e.Args[0]); err != nil {
				return err
			}
			cg.fb.ifI64()
			if err := cg.emitI64(e.Args[1]); err != nil {
				return err
			}
			cg.fb.elseOp()
			if err := cg.emitI64(e.Args[2]); err != nil {
				return err
			}
			cg.fb.endOp()
			return nil
		case "scale_mul":
			if err := cg.emitI64(e.Args[0]); err != nil {
				return err
			}
			if err := cg.emitI64(e.Args[1]); err != nil {
				return err
			}
			if err := cg.emitI64(e.Args[2]); err != nil {
				return err
			}
			cg.fb.i32Const(roundModeCode(e.RoundMode))
			cg.fb.call(cg.mod.ensureScaleMul())
			if cg.trackPromoOk {
				lRes := cg.fb.allocLocal(wasmValI64)
				cg.fb.localSet(lRes)
				cg.fb.i32Load0()
				cg.fb.op(wasmOpI32Eqz)
				cg.clearPromoOkIfFalse()
				cg.fb.localGet(lRes)
			}
			return nil
		case "belief":
			return cg.emitOpinionComp(e.Args[0], "b")
		case "disbelief":
			return cg.emitOpinionComp(e.Args[0], "d")
		case "uncertainty":
			return cg.emitOpinionComp(e.Args[0], "u")
		case "expected_prob":
			lb := cg.fb.allocLocal(wasmValI64)
			ld := cg.fb.allocLocal(wasmValI64)
			lu := cg.fb.allocLocal(wasmValI64)
			la := cg.fb.allocLocal(wasmValI64)
			if err := cg.emitOpinionToLocals(e.Args[0], lb, ld, lu, la); err != nil {
				return err
			}
			// b + floor((u * a) / 1_000_000)
			cg.fb.localGet(lb)
			cg.fb.localGet(lu)
			cg.fb.localGet(la)
			cg.fb.i64Const(OpinionScale)
			cg.fb.i32Const(0)
			cg.fb.call(cg.mod.ensureScaleMul())
			cg.fb.op(wasmOpI64Add)
			return nil
		case "promote_quorum", "promote_verified":
			if err := cg.emitPromoGate(e); err != nil {
				return err
			}
			return cg.emitI64(e.Args[0])
		}
	}
	return fmt.Errorf("unsupported i64 expr kind=%s op=%s", e.Kind, e.Op)
}

// emitEqual compares two expressions of the same type (scalar, bool, opinion, nested record) and pushes i32 (0|1).
func (cg *wasmCodegen) emitEqual(l, r *Expr) error {
	if exprIsBool(l) || exprIsBool(r) {
		if err := cg.emitBool(l); err != nil {
			return err
		}
		if err := cg.emitBool(r); err != nil {
			return err
		}
		cg.fb.op(wasmOpI32Eq)
		return nil
	}
	if l.Ty != nil && l.Ty.Kind == TyOpinion {
		b1, d1, u1, a1 := cg.fb.allocLocal(wasmValI64), cg.fb.allocLocal(wasmValI64), cg.fb.allocLocal(wasmValI64), cg.fb.allocLocal(wasmValI64)
		b2, d2, u2, a2 := cg.fb.allocLocal(wasmValI64), cg.fb.allocLocal(wasmValI64), cg.fb.allocLocal(wasmValI64), cg.fb.allocLocal(wasmValI64)
		if err := cg.emitOpinionToLocals(l, b1, d1, u1, a1); err != nil {
			return err
		}
		if err := cg.emitOpinionToLocals(r, b2, d2, u2, a2); err != nil {
			return err
		}
		pairs := [][2]uint32{{b1, b2}, {d1, d2}, {u1, u2}, {a1, a2}}
		for i, p := range pairs {
			cg.fb.localGet(p[0])
			cg.fb.localGet(p[1])
			cg.fb.op(wasmOpI64Eq)
			if i > 0 {
				cg.fb.op(wasmOpI32And)
			}
		}
		return nil
	}
	if l.Ty != nil && l.Ty.Kind == TyRecord {
		// Flatten and compare all record leaf fields
		leaves := collectTransformOutputLeaves([]ResolvedField{{Name: "_", Ty: *l.Ty}})
		if len(leaves) == 0 {
			cg.fb.i32Const(1)
			return nil
		}
		for i, lf := range leaves {
			if lf.opinionComp != "" {
				lb1, ld1, lu1, la1 := cg.fb.allocLocal(wasmValI64), cg.fb.allocLocal(wasmValI64), cg.fb.allocLocal(wasmValI64), cg.fb.allocLocal(wasmValI64)
				lb2, ld2, lu2, la2 := cg.fb.allocLocal(wasmValI64), cg.fb.allocLocal(wasmValI64), cg.fb.allocLocal(wasmValI64), cg.fb.allocLocal(wasmValI64)
				if err := cg.emitRecordOpinionToLocals(l, lf.fieldPath, lb1, ld1, lu1, la1); err != nil {
					return err
				}
				if err := cg.emitRecordOpinionToLocals(r, lf.fieldPath, lb2, ld2, lu2, la2); err != nil {
					return err
				}
				idx := opinionCompIndex(lf.opinionComp)
				locs1 := [4]uint32{lb1, ld1, lu1, la1}
				locs2 := [4]uint32{lb2, ld2, lu2, la2}
				cg.fb.localGet(locs1[idx])
				cg.fb.localGet(locs2[idx])
				cg.fb.op(wasmOpI64Eq)
			} else if lf.leafTy.Kind == TyBool {
				if err := cg.emitRecordField(l, lf.fieldPath, true); err != nil {
					return err
				}
				if err := cg.emitRecordField(r, lf.fieldPath, true); err != nil {
					return err
				}
				cg.fb.op(wasmOpI32Eq)
			} else {
				if err := cg.emitRecordField(l, lf.fieldPath, false); err != nil {
					return err
				}
				if err := cg.emitRecordField(r, lf.fieldPath, false); err != nil {
					return err
				}
				cg.fb.op(wasmOpI64Eq)
			}
			if i > 0 {
				cg.fb.op(wasmOpI32And)
			}
		}
		return nil
	}
	if err := cg.emitI64(l); err != nil {
		return err
	}
	if err := cg.emitI64(r); err != nil {
		return err
	}
	cg.fb.op(wasmOpI64Eq)
	return nil
}

// emitAndChain emits short-circuiting (and a0 a1 ... ak) and pushes i32 (0|1).
func (cg *wasmCodegen) emitAndChain(args []*Expr) error {
	if len(args) == 0 {
		cg.fb.i32Const(1)
		return nil
	}
	if len(args) == 1 {
		return cg.emitBool(args[0])
	}
	if err := cg.emitBool(args[0]); err != nil {
		return err
	}
	cg.fb.ifI32()
	if err := cg.emitAndChain(args[1:]); err != nil {
		return err
	}
	cg.fb.elseOp()
	cg.fb.i32Const(0)
	cg.fb.endOp()
	return nil
}

// emitOrChain emits short-circuiting (or a0 a1 ... ak) and pushes i32 (0|1).
func (cg *wasmCodegen) emitOrChain(args []*Expr) error {
	if len(args) == 0 {
		cg.fb.i32Const(0)
		return nil
	}
	if len(args) == 1 {
		return cg.emitBool(args[0])
	}
	if err := cg.emitBool(args[0]); err != nil {
		return err
	}
	cg.fb.ifI32()
	cg.fb.i32Const(1)
	cg.fb.elseOp()
	if err := cg.emitOrChain(args[1:]); err != nil {
		return err
	}
	cg.fb.endOp()
	return nil
}

// emitBool emits instructions for a boolean expression, pushing one normalized i32 (0|1) onto the stack.
func (cg *wasmCodegen) emitBool(e *Expr) error {
	if e == nil {
		return fmt.Errorf("nil bool expression")
	}
	switch e.Kind {
	case ExprBool:
		if e.Bool {
			cg.fb.i32Const(1)
		} else {
			cg.fb.i32Const(0)
		}
		return nil
	case ExprVar:
		b, ok := cg.vars[e.Name]
		if !ok {
			return fmt.Errorf("undefined bool variable %q", e.Name)
		}
		cg.fb.localGet(b.localIdx)
		cg.fb.i64Const(0)
		cg.fb.op(wasmOpI64Ne)
		return nil
	case ExprCall:
		switch e.Op {
		case "let":
			return cg.withLetBinding(e.Name, e.Args[0], func() error {
				return cg.emitBool(e.Args[1])
			})
		case "get":
			return cg.emitRecordField(e.Args[0], []string{e.Name}, true)
		case "=":
			return cg.emitEqual(e.Args[0], e.Args[1])
		case "!=":
			if err := cg.emitEqual(e.Args[0], e.Args[1]); err != nil {
				return err
			}
			cg.fb.op(wasmOpI32Eqz)
			return nil
		case "<", "<=", ">", ">=":
			if err := cg.emitI64(e.Args[0]); err != nil {
				return err
			}
			if err := cg.emitI64(e.Args[1]); err != nil {
				return err
			}
			switch e.Op {
			case "<":
				cg.fb.op(wasmOpI64LtS)
			case "<=":
				cg.fb.op(wasmOpI64LeS)
			case ">":
				cg.fb.op(wasmOpI64GtS)
			case ">=":
				cg.fb.op(wasmOpI64GeS)
			}
			return nil
		case "and":
			return cg.emitAndChain(e.Args)
		case "or":
			return cg.emitOrChain(e.Args)
		case "not":
			if err := cg.emitBool(e.Args[0]); err != nil {
				return err
			}
			cg.fb.op(wasmOpI32Eqz)
			return nil
		case "implies":
			if err := cg.emitBool(e.Args[0]); err != nil {
				return err
			}
			cg.fb.ifI32()
			if err := cg.emitBool(e.Args[1]); err != nil {
				return err
			}
			cg.fb.elseOp()
			cg.fb.i32Const(1)
			cg.fb.endOp()
			return nil
		case "if":
			if err := cg.emitBool(e.Args[0]); err != nil {
				return err
			}
			cg.fb.ifI32()
			if err := cg.emitBool(e.Args[1]); err != nil {
				return err
			}
			cg.fb.elseOp()
			if err := cg.emitBool(e.Args[2]); err != nil {
				return err
			}
			cg.fb.endOp()
			return nil
		case "in":
			if len(e.Args) < 2 {
				cg.fb.i32Const(0)
				return nil
			}
			target := e.Args[0]
			if exprIsBool(target) {
				lt := cg.fb.allocLocal(wasmValI32)
				if err := cg.emitBool(target); err != nil {
					return err
				}
				cg.fb.localSet(lt)
				for i := 1; i < len(e.Args); i++ {
					cg.fb.localGet(lt)
					if err := cg.emitBool(e.Args[i]); err != nil {
						return err
					}
					cg.fb.op(wasmOpI32Eq)
					if i > 1 {
						cg.fb.op(wasmOpI32Or)
					}
				}
				return nil
			}
			if target.Ty != nil && (target.Ty.Kind == TyOpinion || target.Ty.Kind == TyRecord) {
				for i := 1; i < len(e.Args); i++ {
					if err := cg.emitEqual(target, e.Args[i]); err != nil {
						return err
					}
					if i > 1 {
						cg.fb.op(wasmOpI32Or)
					}
				}
				return nil
			}
			// Scalar i64 membership test: evaluate target once into a temporary local
			lt := cg.fb.allocLocal(wasmValI64)
			if err := cg.emitI64(target); err != nil {
				return err
			}
			cg.fb.localSet(lt)
			for i := 1; i < len(e.Args); i++ {
				cg.fb.localGet(lt)
				if err := cg.emitI64(e.Args[i]); err != nil {
					return err
				}
				cg.fb.op(wasmOpI64Eq)
				if i > 1 {
					cg.fb.op(wasmOpI32Or)
				}
			}
			return nil
		case "promote_quorum", "promote_verified":
			if err := cg.emitPromoGate(e); err != nil {
				return err
			}
			return cg.emitBool(e.Args[0])
		}
	}
	return fmt.Errorf("unsupported bool expr kind=%s op=%s", e.Kind, e.Op)
}

// emitExprToBinding evaluates an expression and stores it into the target output binding (supports scalar, bool, opinion, nested record).
func (cg *wasmCodegen) emitExprToBinding(e *Expr, b *wasmBinding, ty RType) error {
	if e != nil && e.Kind == ExprCall && e.Op == "let" && len(e.Args) == 2 {
		return cg.withLetBinding(e.Name, e.Args[0], func() error {
			return cg.emitExprToBinding(e.Args[1], b, ty)
		})
	}
	switch ty.Kind {
	case TyBool:
		if err := cg.emitBool(e); err != nil {
			return err
		}
		cg.fb.op(wasmOpI64ExtendI32U)
		cg.fb.localSet(b.localIdx)
		return nil
	case TyOpinion:
		var lanc *uint32
		if b.hasAnc {
			lanc = &b.ancLocal
		}
		return cg.emitOpinionToLocalsAnc(e, b.opLocals[0], b.opLocals[1], b.opLocals[2], b.opLocals[3], lanc)
	case TyRecord:
		// Evaluate and store each target field in order
		for _, f := range ty.Fields {
			sub := b.recFields[f.Name]
			if err := cg.emitRecordSubToBinding(e, []string{f.Name}, sub, f.Ty); err != nil {
				return err
			}
		}
		return nil
	default:
		if err := cg.emitI64(e); err != nil {
			return err
		}
		cg.fb.localSet(b.localIdx)
		return nil
	}
}

func (cg *wasmCodegen) emitRecordSubToBinding(recExpr *Expr, path []string, b *wasmBinding, ty RType) error {
	switch ty.Kind {
	case TyBool:
		if err := cg.emitRecordField(recExpr, path, true); err != nil {
			return err
		}
		cg.fb.op(wasmOpI64ExtendI32U)
		cg.fb.localSet(b.localIdx)
		return nil
	case TyOpinion:
		var lanc *uint32
		if b.hasAnc {
			lanc = &b.ancLocal
		}
		return cg.emitRecordOpinionToLocalsAnc(recExpr, path, b.opLocals[0], b.opLocals[1], b.opLocals[2], b.opLocals[3], lanc)
	case TyRecord:
		for _, f := range ty.Fields {
			nextPath := append(append([]string(nil), path...), f.Name)
			if err := cg.emitRecordSubToBinding(recExpr, nextPath, b.recFields[f.Name], f.Ty); err != nil {
				return err
			}
		}
		return nil
	default:
		if err := cg.emitRecordField(recExpr, path, false); err != nil {
			return err
		}
		cg.fb.localSet(b.localIdx)
		return nil
	}
}

// ---------- Unit Compilation (Rule / Memory / Transform) ----------

func buildInputBindings(fields []ResolvedField) (map[string]*wasmBinding, uint32) {
	vars := make(map[string]*wasmBinding, len(fields))
	var nextParam uint32
	for _, f := range fields {
		vars[f.Name] = bindParamRecursive(f.Ty, &nextParam)
	}
	return vars, nextParam
}

func makeI64Params(n uint32) []byte {
	params := make([]byte, n)
	for i := range params {
		params[i] = wasmValI64
	}
	return params
}

func emitInputs(mod *wasmModule, fb *wasmFuncBuilder, vars map[string]*wasmBinding, fields []ResolvedField, ancestrySlots int) {
	mod.ancestrySlots = max(mod.ancestrySlots, ancestrySlots)
	opSlot := 0
	for _, f := range fields {
		initInputAncestryRecursive(fb, vars[f.Name], &opSlot, ancestrySlots > 0)
	}
	for _, f := range fields {
		emitDomainCheck(fb, vars[f.Name], f.Ty)
	}
}

func compileCheckUnit(mod *wasmModule, exportName string, fields []ResolvedField, clauses []RequireClause) error {
	vars, numParams := buildInputBindings(fields)
	fb := newWasmFuncBuilder(numParams)

	// 1. Consume evidence ancestry first (clearing even if inputs are invalid), then validate all input domains, bool 0|1, date range, and opinion simplex axioms
	emitInputs(mod, fb, vars, fields, wasmCheckAncestrySlots(fields, clauses))

	// 2. Initialize epistemic promotion guard flag $promo_ok = 1
	promoOk := fb.allocLocal(wasmValI32)
	fb.i32Const(1)
	fb.localSet(promoOk)

	cg := &wasmCodegen{
		mod:          mod,
		fb:           fb,
		vars:         vars,
		trackPromoOk: true,
		promoOkLocal: promoOk,
	}

	// 3. Check each require / invariant clause
	for _, cl := range clauses {
		if err := cg.emitBool(cl.Expr); err != nil {
			return fmt.Errorf("%s clause %q: %w", exportName, cl.Code, err)
		}
		emitFailIfFalse(fb)
		fb.localGet(promoOk)
		emitFailIfFalse(fb)
	}

	fb.localGet(promoOk)
	fIdx := mod.addFunc(makeI64Params(numParams), []byte{wasmValI32}, fb.finish())
	mod.addExport(exportName, fIdx)
	return nil
}

func compileTransformUnit(mod *wasmModule, tr TransformDecl) error {
	vars, numParams := buildInputBindings(tr.ResolvedInputs)
	paramTypes := makeI64Params(numParams)

	emitMap := make(map[string]*Expr, len(tr.Emits))
	for _, em := range tr.Emits {
		emitMap[em.Field] = em.Expr
	}

	// 1. Export transform_<name>__ok(...i64) -> i32
	{
		fb := newWasmFuncBuilder(numParams)
		emitInputs(mod, fb, vars, tr.ResolvedInputs, wasmTransformAncestrySlots(tr))

		promoOk := fb.allocLocal(wasmValI32)
		fb.i32Const(1)
		fb.localSet(promoOk)

		cg := &wasmCodegen{
			mod:          mod,
			fb:           fb,
			vars:         vars,
			trackPromoOk: true,
			promoOkLocal: promoOk,
		}

		// Check all require preconditions
		for _, req := range tr.Requires {
			if err := cg.emitBool(req.Expr); err != nil {
				return fmt.Errorf("transform %s require %q: %w", tr.Name, req.Code, err)
			}
			emitFailIfFalse(fb)
			fb.localGet(promoOk)
			emitFailIfFalse(fb)
		}

		// Evaluate all emit outputs into locals
		outBindings := make(map[string]*wasmBinding, len(tr.ResolvedOutputs))
		for _, of := range tr.ResolvedOutputs {
			ob := bindLocalRecursive(of.Ty, fb)
			outBindings[of.Name] = ob
			emExpr, ok := emitMap[of.Name]
			if !ok {
				return fmt.Errorf("transform %s missing emit for %q", tr.Name, of.Name)
			}
			if err := cg.emitExprToBinding(emExpr, ob, of.Ty); err != nil {
				return fmt.Errorf("transform %s emit %q: %w", tr.Name, of.Name, err)
			}
			fb.localGet(promoOk)
			emitFailIfFalse(fb)
		}

		// Validate all output field bounds and simplex axioms
		for _, of := range tr.ResolvedOutputs {
			emitDomainCheck(fb, outBindings[of.Name], of.Ty)
		}

		// Check all ensures postconditions (environment contains both inputs and computed outputs)
		if len(tr.Ensures) > 0 {
			ensVars := make(map[string]*wasmBinding, len(vars)+len(outBindings))
			for k, v := range vars {
				ensVars[k] = v
			}
			for k, v := range outBindings {
				ensVars[k] = v
			}
			ensCg := &wasmCodegen{
				mod:          mod,
				fb:           fb,
				vars:         ensVars,
				trackPromoOk: true,
				promoOkLocal: promoOk,
			}
			for _, ens := range tr.Ensures {
				if err := ensCg.emitBool(ens.Expr); err != nil {
					return fmt.Errorf("transform %s ensure %q: %w", tr.Name, ens.Code, err)
				}
				emitFailIfFalse(fb)
				fb.localGet(promoOk)
				emitFailIfFalse(fb)
			}
		}

		fb.localGet(promoOk)
		okIdx := mod.addFunc(paramTypes, []byte{wasmValI32}, fb.finish())
		mod.addExport("transform_"+sanitizeCodeIdent(tr.Name)+"__ok", okIdx)
	}

	// 2. Export transform_<name>__<field>(...i64) -> i64 for each output leaf
	leaves := collectTransformOutputLeaves(tr.ResolvedOutputs)
	for _, lf := range leaves {
		emExpr, ok := emitMap[lf.topField]
		if !ok {
			return fmt.Errorf("transform %s missing emit for %q", tr.Name, lf.topField)
		}
		fb := newWasmFuncBuilder(numParams)
		cg := &wasmCodegen{
			mod:          mod,
			fb:           fb,
			vars:         vars,
			trackPromoOk: false,
		}
		if lf.opinionComp != "" {
			if len(lf.fieldPath) == 0 {
				if err := cg.emitOpinionComp(emExpr, lf.opinionComp); err != nil {
					return fmt.Errorf("transform %s output %s: %w", tr.Name, lf.exportSuffix, err)
				}
			} else {
				lb := fb.allocLocal(wasmValI64)
				ld := fb.allocLocal(wasmValI64)
				lu := fb.allocLocal(wasmValI64)
				la := fb.allocLocal(wasmValI64)
				if err := cg.emitRecordOpinionToLocals(emExpr, lf.fieldPath, lb, ld, lu, la); err != nil {
					return fmt.Errorf("transform %s output %s: %w", tr.Name, lf.exportSuffix, err)
				}
				locs := [4]uint32{lb, ld, lu, la}
				fb.localGet(locs[opinionCompIndex(lf.opinionComp)])
			}
		} else if lf.leafTy.Kind == TyBool {
			if len(lf.fieldPath) == 0 {
				if err := cg.emitBool(emExpr); err != nil {
					return fmt.Errorf("transform %s output %s: %w", tr.Name, lf.exportSuffix, err)
				}
			} else {
				if err := cg.emitRecordField(emExpr, lf.fieldPath, true); err != nil {
					return fmt.Errorf("transform %s output %s: %w", tr.Name, lf.exportSuffix, err)
				}
			}
			fb.op(wasmOpI64ExtendI32U)
		} else {
			if len(lf.fieldPath) == 0 {
				if err := cg.emitI64(emExpr); err != nil {
					return fmt.Errorf("transform %s output %s: %w", tr.Name, lf.exportSuffix, err)
				}
			} else {
				if err := cg.emitRecordField(emExpr, lf.fieldPath, false); err != nil {
					return fmt.Errorf("transform %s output %s: %w", tr.Name, lf.exportSuffix, err)
				}
			}
		}
		fnIdx := mod.addFunc(paramTypes, []byte{wasmValI64}, fb.finish())
		mod.addExport("transform_"+sanitizeCodeIdent(tr.Name)+"__"+lf.exportSuffix, fnIdx)
	}
	return nil
}

// ---------- Public API ----------

// InspectWasmExports returns all export function names compilable to the numeric WASM ABI in this ProgramAst
// (matching Export Section order and collision-free naming).
func InspectWasmExports(ast ProgramAst) []string {
	namer := newWasmExportNamer()
	var names []string
	ancestrySlots := 0
	for _, r := range ast.Rules {
		if wasmRuleExportable(r) {
			names = append(names, namer.claim("check_"+sanitizeCodeIdent(r.Name)))
			ancestrySlots += wasmCheckAncestrySlots(r.Resolved, r.Requires)
		}
	}
	for _, m := range ast.Memories {
		if wasmMemoryExportable(m) {
			names = append(names, namer.claim("check_"+sanitizeCodeIdent(m.Name)))
			ancestrySlots += wasmCheckAncestrySlots(m.Resolved, m.Invariants)
		}
	}
	for _, t := range ast.Transforms {
		if wasmTransformExportable(t) {
			ancestrySlots += wasmTransformAncestrySlots(t)
			names = append(names, namer.claim("transform_"+sanitizeCodeIdent(t.Name)+"__ok"))
			for _, lf := range collectTransformOutputLeaves(t.ResolvedOutputs) {
				names = append(names, namer.claim("transform_"+sanitizeCodeIdent(t.Name)+"__"+lf.exportSuffix))
			}
		}
	}
	if ancestrySlots > 0 {
		names = append(names, wasmSetAncestry)
	}
	return names
}

// InspectWasmSkippedUnits returns unit names in this ProgramAst skipped from WASM MVP compilation due to non-numeric types (str / enum / vec).
func InspectWasmSkippedUnits(ast ProgramAst) []string {
	var skipped []string
	for _, r := range ast.Rules {
		if !wasmRuleExportable(r) {
			skipped = append(skipped, r.Name)
		}
	}
	for _, m := range ast.Memories {
		if !wasmMemoryExportable(m) {
			skipped = append(skipped, m.Name)
		}
	}
	for _, t := range ast.Transforms {
		if !wasmTransformExportable(t) {
			skipped = append(skipped, t.Name)
		}
	}
	return skipped
}

// EmitWasmBinary compiles all numeric/scalar units in ProgramAst directly into zero-dependency W3C WebAssembly MVP (.wasm) bytecode.
// Units containing str / enum / vec are safely skipped; even with 0 exportable units, a valid instantiable .wasm module is emitted.
func EmitWasmBinary(ast ProgramAst) ([]byte, error) {
	mod := newWasmModule()

	for _, r := range ast.Rules {
		if !wasmRuleExportable(r) {
			continue
		}
		if err := compileCheckUnit(mod, "check_"+sanitizeCodeIdent(r.Name), r.Resolved, r.Requires); err != nil {
			return nil, err
		}
	}
	for _, m := range ast.Memories {
		if !wasmMemoryExportable(m) {
			continue
		}
		if err := compileCheckUnit(mod, "check_"+sanitizeCodeIdent(m.Name), m.Resolved, m.Invariants); err != nil {
			return nil, err
		}
	}
	for _, t := range ast.Transforms {
		if !wasmTransformExportable(t) {
			continue
		}
		if err := compileTransformUnit(mod, t); err != nil {
			return nil, err
		}
	}

	mod.addSetAncestry()
	return mod.bytes(), nil
}

// ---------- Phase C3: WASM Companion Artifact Generators (.abi.json / .d.ts / .wasm.mjs) ----------

// WasmAbiField describes a high-level logical type field (used by TypeScript types and JS codecs).
type WasmAbiField struct {
	Name   string         `json:"name"`
	Kind   string         `json:"kind"`
	Scale  int            `json:"scale,omitempty"`
	Fields []WasmAbiField `json:"fields,omitempty"`
}

// WasmAbiParam describes a single flattened WASM i64 parameter slot.
type WasmAbiParam struct {
	Name     string   `json:"name"`
	Path     []string `json:"path"`
	Kind     string   `json:"kind"`
	Scale    int      `json:"scale,omitempty"`
	WasmType string   `json:"wasm_type"`
}

// WasmAbiOutputLeaf describes a single i64 output export function of a transform and its logical field path.
type WasmAbiOutputLeaf struct {
	Export      string   `json:"export"`
	Path        []string `json:"path"`
	Kind        string   `json:"kind"`
	Scale       int      `json:"scale,omitempty"`
	OpinionComp string   `json:"opinion_comp,omitempty"`
	WasmType    string   `json:"wasm_type"`
}

// WasmAbiUnit describes the complete WASM ABI for a single exported unit (rule / memory / transform).
type WasmAbiUnit struct {
	Name         string              `json:"name"`
	SafeName     string              `json:"safe_name"`
	Kind         string              `json:"kind"`
	ExportOk     string              `json:"export_ok"`
	Inputs       []WasmAbiField      `json:"inputs"`
	FlatParams   []WasmAbiParam      `json:"flat_params"`
	Outputs      []WasmAbiField      `json:"outputs,omitempty"`
	OutputLeaves []WasmAbiOutputLeaf `json:"output_leaves,omitempty"`
	// AncestrySlots is the number of opinion inputs configurable via alang_set_ancestry before calling
	AncestrySlots int `json:"ancestry_slots,omitempty"`
}

// WasmAbiManifest is the complete .abi.json structure binding the numeric WASM ABI to high-level A-Lang types.
type WasmAbiManifest struct {
	AbiVersion   string        `json:"abi_version"`
	Module       string        `json:"module,omitempty"`
	SourceName   string        `json:"source_name,omitempty"`
	WasmFile     string        `json:"wasm_file,omitempty"`
	WasmSHA256   string        `json:"wasm_sha256"`
	Exports      []string      `json:"exports"`
	SkippedUnits []string      `json:"skipped_units"`
	Units        []WasmAbiUnit `json:"units"`
}

func wasmAbiKindStr(k TypeKind) string {
	switch k {
	case TyInt:
		return "int"
	case TyDecimal, TyDecLit:
		return "decimal"
	case TyBool:
		return "bool"
	case TyDate:
		return "date"
	case TyOpinion:
		return "opinion"
	case TyRecord:
		return "record"
	default:
		return "int"
	}
}

func buildWasmAbiField(name string, ty RType) WasmAbiField {
	f := WasmAbiField{
		Name: name,
		Kind: wasmAbiKindStr(ty.Kind),
	}
	if ty.Kind == TyDecimal {
		f.Scale = ty.Scale
	}
	if ty.Kind == TyRecord {
		f.Fields = make([]WasmAbiField, 0, len(ty.Fields))
		for _, sub := range ty.Fields {
			f.Fields = append(f.Fields, buildWasmAbiField(sub.Name, sub.Ty))
		}
	}
	return f
}

func flattenWasmAbiParams(name string, path []string, ty RType, out *[]WasmAbiParam) {
	switch ty.Kind {
	case TyOpinion:
		for _, comp := range []string{"b", "d", "u", "a"} {
			p := append(append([]string(nil), path...), comp)
			*out = append(*out, WasmAbiParam{
				Name:     strings.Join(p, "."),
				Path:     p,
				Kind:     "opinion_" + comp,
				WasmType: "i64",
			})
		}
	case TyRecord:
		for _, sub := range ty.Fields {
			p := append(append([]string(nil), path...), sub.Name)
			flattenWasmAbiParams(sub.Name, p, sub.Ty, out)
		}
	default:
		p := append([]string(nil), path...)
		*out = append(*out, WasmAbiParam{
			Name:     strings.Join(p, "."),
			Path:     p,
			Kind:     wasmAbiKindStr(ty.Kind),
			Scale:    ty.Scale,
			WasmType: "i64",
		})
	}
}

// BuildWasmAbiManifest constructs the exact WASM ABI manifest from the AST and compiled .wasm bytes.
func BuildWasmAbiManifest(ast ProgramAst, wasmBytes []byte, sourceName, wasmFileName string) WasmAbiManifest {
	sum := sha256.Sum256(wasmBytes)
	namer := newWasmExportNamer()
	var exports []string
	var units []WasmAbiUnit

	addCheckUnit := func(kind, name string, resolved []ResolvedField, clauses []RequireClause) {
		safe := sanitizeCodeIdent(name)
		exOk := namer.claim("check_" + safe)
		exports = append(exports, exOk)
		inFields := make([]WasmAbiField, 0, len(resolved))
		var flat []WasmAbiParam
		for _, rf := range resolved {
			inFields = append(inFields, buildWasmAbiField(rf.Name, rf.Ty))
			flattenWasmAbiParams(rf.Name, []string{rf.Name}, rf.Ty, &flat)
		}
		if flat == nil {
			flat = []WasmAbiParam{}
		}
		units = append(units, WasmAbiUnit{
			Name:       name,
			SafeName:   safe,
			Kind:       kind,
			ExportOk:   exOk,
			Inputs:     inFields,
			FlatParams: flat,

			AncestrySlots: wasmCheckAncestrySlots(resolved, clauses),
		})
	}

	for _, r := range ast.Rules {
		if wasmRuleExportable(r) {
			addCheckUnit("rule", r.Name, r.Resolved, r.Requires)
		}
	}
	for _, m := range ast.Memories {
		if wasmMemoryExportable(m) {
			addCheckUnit("memory", m.Name, m.Resolved, m.Invariants)
		}
	}
	for _, t := range ast.Transforms {
		if !wasmTransformExportable(t) {
			continue
		}
		safe := sanitizeCodeIdent(t.Name)
		exOk := namer.claim("transform_" + safe + "__ok")
		exports = append(exports, exOk)

		inFields := make([]WasmAbiField, 0, len(t.ResolvedInputs))
		var flat []WasmAbiParam
		for _, rf := range t.ResolvedInputs {
			inFields = append(inFields, buildWasmAbiField(rf.Name, rf.Ty))
			flattenWasmAbiParams(rf.Name, []string{rf.Name}, rf.Ty, &flat)
		}
		if flat == nil {
			flat = []WasmAbiParam{}
		}

		outFields := make([]WasmAbiField, 0, len(t.ResolvedOutputs))
		for _, rf := range t.ResolvedOutputs {
			outFields = append(outFields, buildWasmAbiField(rf.Name, rf.Ty))
		}

		rawLeaves := collectTransformOutputLeaves(t.ResolvedOutputs)
		outLeaves := make([]WasmAbiOutputLeaf, 0, len(rawLeaves))
		for _, lf := range rawLeaves {
			exLeaf := namer.claim("transform_" + safe + "__" + lf.exportSuffix)
			exports = append(exports, exLeaf)
			fullPath := append([]string{lf.topField}, lf.fieldPath...)
			if lf.opinionComp != "" {
				fullPath = append(fullPath, lf.opinionComp)
			}
			outLeaves = append(outLeaves, WasmAbiOutputLeaf{
				Export:      exLeaf,
				Path:        fullPath,
				Kind:        wasmAbiKindStr(lf.leafTy.Kind),
				Scale:       lf.leafTy.Scale,
				OpinionComp: lf.opinionComp,
				WasmType:    "i64",
			})
		}

		units = append(units, WasmAbiUnit{
			Name:         t.Name,
			SafeName:     safe,
			Kind:         "transform",
			ExportOk:     exOk,
			Inputs:       inFields,
			FlatParams:   flat,
			Outputs:      outFields,
			OutputLeaves: outLeaves,

			AncestrySlots: wasmTransformAncestrySlots(t),
		})
	}

	if slices.ContainsFunc(units, func(u WasmAbiUnit) bool { return u.AncestrySlots > 0 }) {
		exports = append(exports, wasmSetAncestry)
	}
	if exports == nil {
		exports = []string{}
	}
	skipped := InspectWasmSkippedUnits(ast)
	if skipped == nil {
		skipped = []string{}
	}
	if units == nil {
		units = []WasmAbiUnit{}
	}

	return WasmAbiManifest{
		AbiVersion:   "1.0",
		Module:       sanitizeCommentText(ast.Module),
		SourceName:   sanitizeCommentText(sourceName),
		WasmFile:     sanitizeCommentText(filepath.Base(wasmFileName)),
		WasmSHA256:   hex.EncodeToString(sum[:]),
		Exports:      exports,
		SkippedUnits: skipped,
		Units:        units,
	}
}

// EmitWasmAbiJSON serializes WasmAbiManifest as formatted .abi.json text.
func EmitWasmAbiJSON(manifest WasmAbiManifest) (string, error) {
	b, err := json.MarshalIndent(manifest, "", "  ")
	if err != nil {
		return "", err
	}
	return string(b) + "\n", nil
}

func wasmDtsInputFieldType(f WasmAbiField) string {
	switch f.Kind {
	case "int":
		return "number | bigint"
	case "decimal":
		return "number | bigint | string"
	case "bool":
		return "boolean | number | bigint"
	case "date":
		return "string | number | bigint"
	case "opinion":
		return "WasmOpinionInput"
	case "record":
		if len(f.Fields) == 0 {
			return "Record<string, never>"
		}
		parts := make([]string, 0, len(f.Fields))
		for _, sub := range f.Fields {
			parts = append(parts, jsonQ(sub.Name)+": "+wasmDtsInputFieldType(sub))
		}
		return "{ " + strings.Join(parts, "; ") + " }"
	default:
		return "number | bigint"
	}
}

func wasmDtsOutputFieldType(f WasmAbiField) string {
	switch f.Kind {
	case "int":
		return "bigint"
	case "decimal":
		return "number"
	case "bool":
		return "boolean"
	case "date":
		return "string"
	case "opinion":
		return "WasmOpinionOutput"
	case "record":
		if len(f.Fields) == 0 {
			return "Record<string, never>"
		}
		parts := make([]string, 0, len(f.Fields))
		for _, sub := range f.Fields {
			parts = append(parts, jsonQ(sub.Name)+": "+wasmDtsOutputFieldType(sub))
		}
		return "{ " + strings.Join(parts, "; ") + " }"
	default:
		return "bigint"
	}
}

// EmitWasmDTS emits a TypeScript declaration file (.d.ts) aligned with .wasm and .wasm.mjs.
func EmitWasmDTS(manifest WasmAbiManifest) string {
	out := []string{
		"// Auto-generated by alang (WASM ABI TypeScript declarations). Do not edit manually.",
		"// Source: " + sanitizeCommentText(manifest.SourceName),
		"// Date fields accept YYYY-MM-DD strings or integers representing days since 2000-01-01 (day 0), matching .wasm exports.",
		"// Valid range: 0001-01-01 to 9999-12-31.",
		"",
		"export interface WasmOpinionInput {",
		"  b: number | bigint;",
		"  d: number | bigint;",
		"  u: number | bigint;",
		"  a: number | bigint;",
		"  /** Evidence ancestry bitmask (each bit represents one source). If omitted or 0, each input gets its own unique bit. */",
		"  ancestry?: number | bigint;",
		"}",
		"",
		"/** Does not include evidence ancestry. Pass ancestry explicitly when feeding a merged result into another consensus. */",
		"export interface WasmOpinionOutput {",
		"  b: number;",
		"  d: number;",
		"  u: number;",
		"  a: number;",
		"}",
		"",
		"export interface RawWasmExports extends WebAssembly.Exports {",
		"  readonly memory?: WebAssembly.Memory;",
	}
	for _, u := range manifest.Units {
		params := make([]string, len(u.FlatParams))
		for i, p := range u.FlatParams {
			params[i] = fmt.Sprintf("p%d: bigint", i)
			_ = p
		}
		out = append(out, fmt.Sprintf("  %s(%s): number;", u.ExportOk, strings.Join(params, ", ")))
		for _, lf := range u.OutputLeaves {
			out = append(out, fmt.Sprintf("  %s(%s): bigint;", lf.Export, strings.Join(params, ", ")))
		}
	}
	if slices.Contains(manifest.Exports, wasmSetAncestry) {
		out = append(out,
			"  /** Sets the evidence ancestry bitmask for the slot-th opinion input (0-based) on the next call. Cleared after one use. */",
			"  "+wasmSetAncestry+"(slot: bigint, mask: bigint): void;")
	}
	out = append(out, "}", "")

	for _, u := range manifest.Units {
		P := pascal(u.Name)
		out = append(out, "export interface "+P+"WasmInput {")
		for _, f := range u.Inputs {
			out = append(out, "  "+jsonQ(f.Name)+": "+wasmDtsInputFieldType(f)+";")
		}
		out = append(out, "}", "")
		if u.Kind == "transform" {
			out = append(out, "export interface "+P+"WasmOutput {")
			for _, f := range u.Outputs {
				out = append(out, "  "+jsonQ(f.Name)+": "+wasmDtsOutputFieldType(f)+";")
			}
			out = append(out, "}", "",
				"export interface "+P+"WasmResult {",
				"  ok: boolean;",
				"  value?: "+P+"WasmOutput;",
				"}", "")
		}
	}

	out = append(out, "export interface AlangWasmModule {",
		"  readonly instance: WebAssembly.Instance;",
		"  readonly exports: RawWasmExports;",
		"  readonly abi: Readonly<Record<string, unknown>>;",
	)
	for _, u := range manifest.Units {
		P := pascal(u.Name)
		fnName := "check_" + sanitizeCodeIdent(u.Name)
		if u.Kind == "transform" {
			fnName = "transform_" + sanitizeCodeIdent(u.Name)
			out = append(out, "  "+fnName+"(input: "+P+"WasmInput): "+P+"WasmResult;")
		} else {
			out = append(out, "  "+fnName+"(input: "+P+"WasmInput): boolean;")
		}
	}
	out = append(out, "}", "",
		"export function createWrapper(instance: WebAssembly.Instance): AlangWasmModule;",
		"export function loadWasm(wasmSource?: BufferSource | URL | string): Promise<AlangWasmModule>;",
		"")
	return strings.Join(out, "\n")
}

// EmitWasmMJS emits a zero-dependency ES Module host wrapper (.wasm.mjs) handling type flattening, fixed-point scaling, and ISO date conversion.
func EmitWasmMJS(manifest WasmAbiManifest) string {
	abiStr, _ := EmitWasmAbiJSON(manifest)
	abiCompact := strings.TrimSpace(abiStr)
	wasmFile := manifest.WasmFile
	if wasmFile == "" {
		wasmFile = "module.wasm"
	}

	out := []string{
		"// Auto-generated by alang (zero-dependency WASM runtime wrapper). Do not edit manually.",
		"// Source: " + sanitizeCommentText(manifest.SourceName),
		"",
		"export const ABI = " + abiCompact + ";",
		"",
		"const DAY_MS = 86_400_000;",
		"// Dates are converted to days since 2000-01-01 (day 0), matching .wasm exports; raw integers follow the same convention.",
		"const EPOCH_MS = Date.UTC(2000, 0, 1);",
		"",
		"function toI64Int(v, label) {",
		"  if (typeof v === 'bigint') return v;",
		"  if (typeof v === 'number' && Number.isInteger(v) && Number.isSafeInteger(v)) return BigInt(v);",
		"  if (typeof v === 'string' && /^-?\\d+$/.test(v.trim())) return BigInt(v.trim());",
		"  throw new TypeError(`WASM input ${label} expected integer/bigint, got ${typeof v}`);",
		"}",
		"",
		"function toScaledBigInt(v, scale, label) {",
		"  if (typeof v === 'bigint') return v;",
		"  let val;",
		"  if (typeof v === 'number') {",
		"    if (!Number.isFinite(v)) throw new TypeError(`WASM decimal ${label} is not finite`);",
		"    const raw = v * 10 ** scale;",
		"    const rounded = Math.sign(raw) * Math.round(Math.abs(raw));",
		"    // Tolerate only floating-point noise like 0.1+0.2; reject excess decimal precision instead of silently rounding",
		"    if (!Number.isFinite(raw) || Math.abs(raw - rounded) > Math.max(1e-9, Math.abs(raw) * 1e-12)) {",
		"      throw new RangeError(`WASM decimal ${label} precision exceeds scale ${scale}`);",
		"    }",
		"    val = BigInt(rounded);",
		"  } else if (typeof v === 'string') {",
		"    const m = /^(-?\\d+)(?:\\.(\\d+))?$/.exec(v);",
		"    if (!m) throw new TypeError(`WASM decimal ${label} invalid string: ${v}`);",
		"    const frac = (m[2] ?? '').replace(/0+$/, '');",
		"    if (frac.length > scale) throw new RangeError(`WASM decimal ${label} precision exceeds scale ${scale}`);",
		"    val = BigInt(m[1] + frac.padEnd(scale, '0'));",
		"  } else {",
		"    throw new TypeError(`WASM decimal ${label} expected number|string|bigint`);",
		"  }",
		"  if (BigInt.asIntN(64, val) !== val) throw new RangeError(`WASM decimal ${label} out of range`);",
		"  return val;",
		"}",
		"",
		"function toBoolI64(v, label) {",
		"  if (typeof v === 'boolean') return v ? 1n : 0n;",
		"  if (v === 1 || v === 1n) return 1n;",
		"  if (v === 0 || v === 0n) return 0n;",
		"  throw new TypeError(`WASM bool ${label} expected boolean|0|1`);",
		"}",
		"",
		"function isoDateToDaysI64(v, label) {",
		"  if (typeof v === 'bigint') return v;",
		"  if (typeof v === 'number' && Number.isSafeInteger(v)) return BigInt(v);",
		"  if (typeof v === 'string') {",
		"    const m = /^(\\d{4})-(\\d{2})-(\\d{2})$/.exec(v);",
		"    if (!m) throw new TypeError(`WASM date ${label} expected YYYY-MM-DD`);",
		"    const y = Number(m[1]), mo = Number(m[2]), d = Number(m[3]);",
		"    const dt = new Date(EPOCH_MS);",
		"    dt.setUTCFullYear(y, mo - 1, d); // Date.UTC maps years 0..99 to 1900..1999",
		"    if (y === 0 || dt.getUTCFullYear() !== y || dt.getUTCMonth() !== mo - 1 || dt.getUTCDate() !== d) {",
		"      throw new RangeError(`WASM date ${label} invalid calendar date: ${v}`);",
		"    }",
		"    return BigInt((dt.getTime() - EPOCH_MS) / DAY_MS);",
		"  }",
		"  throw new TypeError(`WASM date ${label} expected YYYY-MM-DD string or day integer`);",
		"}",
		"",
		"function daysI64ToIsoDate(days) {",
		"  const d = new Date(EPOCH_MS + Number(days) * DAY_MS);",
		"  return d.toISOString().slice(0, 10);",
		"}",
		"",
		"function toAncestryI64(v, label) {",
		"  if (v === undefined || v === null) return 0n;",
		"  const n = typeof v === 'number' && Number.isInteger(v) ? BigInt(v) : v;",
		"  if (typeof n !== 'bigint' || BigInt.asUintN(64, n) !== n) throw new TypeError(`WASM opinion ${label} expected 64-bit unsigned integer`);",
		"  return n;",
		"}",
		"",
		"function flattenValue(v, field, outArgs, ancestry, prefix) {",
		"  const label = prefix ? `${prefix}.${field.name}` : field.name;",
		"  switch (field.kind) {",
		"    case 'int':",
		"      outArgs.push(toI64Int(v, label));",
		"      return;",
		"    case 'decimal':",
		"      outArgs.push(toScaledBigInt(v, field.scale || 0, label));",
		"      return;",
		"    case 'bool':",
		"      outArgs.push(toBoolI64(v, label));",
		"      return;",
		"    case 'date':",
		"      outArgs.push(isoDateToDaysI64(v, label));",
		"      return;",
		"    case 'opinion':",
		"      if (!v || typeof v !== 'object') throw new TypeError(`WASM opinion ${label} expected object`);",
		"      outArgs.push(toI64Int(v.b, `${label}.b`), toI64Int(v.d, `${label}.d`), toI64Int(v.u, `${label}.u`), toI64Int(v.a, `${label}.a`));",
		"      ancestry.push(toAncestryI64(v.ancestry, `${label}.ancestry`));",
		"      return;",
		"    case 'record':",
		"      if (!v || typeof v !== 'object') throw new TypeError(`WASM record ${label} expected object`);",
		"      for (const sub of field.fields || []) {",
		"        flattenValue(v[sub.name], sub, outArgs, ancestry, label);",
		"      }",
		"      return;",
		"    default:",
		"      outArgs.push(toI64Int(v, label));",
		"  }",
		"}",
		"",
		"function flattenUnitInput(exports, unit, input) {",
		"  if (!input || typeof input !== 'object') throw new TypeError(`WASM unit ${unit.name} requires input object`);",
		"  const args = [];",
		"  const ancestry = [];",
		"  for (const field of unit.inputs || []) {",
		"    flattenValue(input[field.name], field, args, ancestry, '');",
		"  }",
		"  // Evidence ancestry is passed out-of-band before calling export_ok and applies only to that single call",
		"  if (unit.ancestry_slots) ancestry.forEach((mask, slot) => exports." + wasmSetAncestry + "(BigInt(slot), mask));",
		"  return args;",
		"}",
		"",
		"function decodeLeafValue(raw, leaf) {",
		"  if (leaf.opinion_comp) return Number(raw);",
		"  switch (leaf.kind) {",
		"    case 'decimal':",
		"      return Number(raw) / (10 ** (leaf.scale || 0));",
		"    case 'bool':",
		"      return raw !== 0n;",
		"    case 'date':",
		"      return daysI64ToIsoDate(raw);",
		"    default:",
		"      return raw;",
		"  }",
		"}",
		"",
		"function setAtPath(obj, path, val) {",
		"  let cur = obj;",
		"  for (let i = 0; i < path.length - 1; i += 1) {",
		"    const key = path[i];",
		"    if (!cur[key] || typeof cur[key] !== 'object') cur[key] = {};",
		"    cur = cur[key];",
		"  }",
		"  cur[path[path.length - 1]] = val;",
		"}",
		"",
		"export function createWrapper(instance) {",
		"  const exports = instance.exports;",
		"  const wrapper = { instance, exports, abi: ABI };",
		"  for (const unit of ABI.units) {",
		"    const safe = unit.safe_name || unit.name.replace(/[^a-zA-Z0-9_]/g, '_');",
		"    if (unit.kind === 'transform') {",
		"      const fnName = `transform_${safe}`;",
		"      wrapper[fnName] = (input) => {",
		"        const args = flattenUnitInput(exports, unit, input);",
		"        const ok = exports[unit.export_ok](...args) === 1;",
		"        if (!ok) return { ok: false };",
		"        const value = {};",
		"        for (const leaf of unit.output_leaves || []) {",
		"          const raw = exports[leaf.export](...args);",
		"          setAtPath(value, leaf.path, decodeLeafValue(raw, leaf));",
		"        }",
		"        return { ok: true, value };",
		"      };",
		"    } else {",
		"      const fnName = `check_${safe}`;",
		"      wrapper[fnName] = (input) => {",
		"        const args = flattenUnitInput(exports, unit, input);",
		"        return exports[unit.export_ok](...args) === 1;",
		"      };",
		"    }",
		"  }",
		"  return wrapper;",
		"}",
		"",
		"export async function loadWasm(wasmSource) {",
		"  let bytes;",
		"  if (wasmSource instanceof Uint8Array || wasmSource instanceof ArrayBuffer || ArrayBuffer.isView(wasmSource)) {",
		"    bytes = wasmSource;",
		"  } else if (typeof process !== 'undefined' && process.versions?.node) {",
		"    const { readFile } = await import('node:fs/promises');",
		"    const target = wasmSource ?? new URL(" + jsonQ("./"+wasmFile) + ", import.meta.url);",
		"    bytes = await readFile(target);",
		"  } else {",
		"    const target = wasmSource ?? new URL(" + jsonQ("./"+wasmFile) + ", import.meta.url);",
		"    const resp = await fetch(target);",
		"    bytes = await resp.arrayBuffer();",
		"  }",
		"  const { instance } = await WebAssembly.instantiate(bytes);",
		"  return createWrapper(instance);",
		"}",
		"",
	}
	return strings.Join(out, "\n")
}
