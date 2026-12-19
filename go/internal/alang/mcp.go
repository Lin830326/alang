package alang

import (
	"bufio"
	"bytes"
	"crypto/ed25519"
	"encoding/base64"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"math"
	"net/http"
	"net/url"
	"os"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
	"time"
)

type rpcRequest struct {
	JSONRPC string          `json:"jsonrpc"`
	ID      json.RawMessage `json:"id,omitempty"`
	Method  string          `json:"method"`
	Params  json.RawMessage `json:"params,omitempty"`
}

type rpcError struct {
	Code    int    `json:"code"`
	Message string `json:"message"`
}

type rpcResponse struct {
	JSONRPC string          `json:"jsonrpc"`
	ID      json.RawMessage `json:"id"`
	Result  any             `json:"result,omitempty"`
	Error   *rpcError       `json:"error,omitempty"`
}

type mcpTextContent struct {
	Type string `json:"type"`
	Text string `json:"text"`
}

type mcpCallResult struct {
	Content []mcpTextContent `json:"content"`
	IsError bool             `json:"isError,omitempty"`
}

type mcpToolDef struct {
	Name        string         `json:"name"`
	Description string         `json:"description"`
	InputSchema map[string]any `json:"inputSchema"`
}

const alangGuideSummary = `# A-Lang Ω 快速指南（alang v2.3.1）

## 觸發邊界
- **優先使用**：業務檢核規則（rule）、結晶記憶不變量（memory）、128-bit 定點計價與認知晉升（transform）、主體綁定高風險副作用狀態機（flow）、多方會話協定（protocol）、模組化匯入（import）、有界向量量詞（vec / forall_vec / exists_vec / vec_map_sum）、純數值 WebAssembly（--target wasm）、Farkas 零信任證明憑證、CAS Merkle-DAG 透明稽核與 Dual-Brain Agent Skill 封裝。
- **不要使用**：UI 排版樣式、純 CRUD 樣板、資料庫 Schema 或一次性腳本。

## 五大鐵則
1. **三態同構、零語法糖**：.alang（S-Expression）↔ .alir（零括號線性 SSA DAG）↔ .albc（SHA-256 內容定址二進位）無損互轉；無 quote、無巨集、無全域變數；支援 DAG 無環與 SHA-256 釘選 (import "path" (sha256 "..."))。
2. **嚴格型別與精準範圍**：int / (decimal min max scale) / (str min max) / bool / date / opinion / (enum ...) / (record ...) / (vec ...) 禁止隱式轉換；scale_mul（銀行家捨入）分子分母與 decay 係數必為常數；支援有界向量 vec_lit、at（Z3 越界證明）、vec_sum、vec_map_sum、forall_vec、exists_vec。
3. **五階認知安全格**：axiom < verified < grounded < claim < untrusted。claim/untrusted 須經 promote_quorum 或 promote_verified（由 Z3 證明前置條件充足）才可流入高可信輸出；consensus 禁止共享證據祖先（防回音室）。
4. **強局部隔離與主體不可自簽**：rule/transform/memory 僅讀自身 inputs；flow 中標註 human / verifier 的閘門嚴禁 AI 自簽，執行期須驗證 Ed25519 Capability Token 與單調遞增 Fencing Token。
5. **形式化閉環與零信任證明**：一律先呼叫 alang_check（預設 z3=true, strict=true），依 diagnostics[].counterexample / unsat_core / fix_hint 修正至 ok=true；並可簽發含 Farkas 引理代數 UNSAT 對偶證明的 Proof Certificate（alang_cert）與提交至 RFC-6962 透明稽核 CAS 儲存庫（alang_cas）。

## 13 支 MCP 工具閉環
1. **alang_guide**：取得本 v2.3.1 語法與操作鐵則速查。
2. **alang_check**：驗證 .alang / .alir / .albc 規格（語法、import DAG、型別、有界向量、認知格、Z3、乘積自動機與 MPST）。
3. **alang_build**：編譯為零依賴 ts / py / go（可選 emit_http_stub / emit_mcp_stub）、零外部 crate Rust（rust）、純數值 WebAssembly（wasm）、Dual-Brain skill、.alir 或 .albc。
4. **alang_explain**：產出人類與審計可讀 Markdown 驗收單（含 Z3 見證表與 Mermaid 圖）。
5. **alang_ir**：執行 .alang ↔ .alir ↔ .albc 轉換並量測詞元精簡率與括號深度。
6. **alang_run**：以零 LLM 原生 Go VM（支援暫存器位元組碼加速）直接執行 rule / memory / transform / flow 單步（支援 Capability Token）。
7. **alang_memory**：結晶記憶演化（evolve）、半格合併（merge）、區間索引查詢（query）與 E-Graph 原語合成（synthesize）。
8. **alang_a2a**：跨 Agent 符號殘差部分求值（partial_eval，預設自動淨空 known 私密欄位）、Z3 零 Token 最優解求解（solve）、Ed25519 金鑰產生（keygen）與能力憑證簽發（sign_token）。
9. **alang_grammar**：匯出 .alir 受約束解碼文法（gbnf / lark / json_schema），可依規格特化符號集。
10. **alang_complete**：以有狀態型別堆疊前綴自動機驗證 .alir 前綴並回傳嚴格型別過濾之合法下一個詞元（AllowedTokens）。
11. **alang_cert**：簽發（issue）與零 Z3 重驗（verify）含 Ed25519 簽章與 Farkas 對偶證明的 Proof Certificate。
12. **alang_cas**：操作持久化內容定址儲存庫與 RFC-6962 Merkle 透明稽核日誌（commit / audit / verify_proof）。
13. **alang_bus**：零信任多 Agent 協商匯流排客戶端（open / join / send / inbox / transcript），支援 Ed25519 角色金鑰釘選、自動 AL2A 二進位簽章封包與 RFC-6962 Merkle 對話稽核。`

func mcpMarshalPretty(v any) string {
	var buf bytes.Buffer
	enc := json.NewEncoder(&buf)
	enc.SetEscapeHTML(false)
	enc.SetIndent("", "  ")
	_ = enc.Encode(v)
	return strings.TrimRight(buf.String(), "\n")
}

func mcpWriteLine(out io.Writer, resp rpcResponse) error {
	var buf bytes.Buffer
	enc := json.NewEncoder(&buf)
	enc.SetEscapeHTML(false)
	if err := enc.Encode(resp); err != nil {
		return err
	}
	_, err := out.Write(buf.Bytes())
	return err
}

func mcpBoolDefault(p *bool, def bool) bool {
	if p == nil {
		return def
	}
	return *p
}

func mcpErrResult(msg string) mcpCallResult {
	return mcpCallResult{IsError: true, Content: []mcpTextContent{{Type: "text", Text: msg}}}
}

func mcpJSONResult(v any) mcpCallResult {
	return mcpCallResult{Content: []mcpTextContent{{Type: "text", Text: mcpMarshalPretty(v)}}}
}

func mcpHasSpecExt(name string) bool {
	low := strings.ToLower(name)
	return strings.HasSuffix(low, ".alang") || strings.HasSuffix(low, ".alir") || strings.HasSuffix(low, ".albc")
}

func mcpIsALBCBytes(data []byte) bool {
	return len(data) >= 4 && string(data[:4]) == albcMagic
}

func mcpReadSpecFile(filePath string) (string, error) {
	b, err := os.ReadFile(filePath)
	if err != nil {
		return "", fmt.Errorf("讀取檔案 %s 失敗：%w", filePath, err)
	}
	if strings.HasSuffix(strings.ToLower(filePath), ".albc") || mcpIsALBCBytes(b) {
		prog, _, err := DecodeALBC(b)
		if err != nil {
			return "", fmt.Errorf("解碼 .albc 檔案 %s 失敗：%w", filePath, err)
		}
		return ProjectToAlang(prog), nil
	}
	return string(b), nil
}

func mcpCollectFiles(targetPath string) (bool, []string, error) {
	info, err := os.Stat(targetPath)
	if err != nil {
		return false, nil, err
	}
	if !info.IsDir() {
		return false, []string{targetPath}, nil
	}
	var files []string
	err = filepath.WalkDir(targetPath, func(p string, d fs.DirEntry, wErr error) error {
		if wErr != nil {
			return wErr
		}
		if !d.IsDir() && mcpHasSpecExt(d.Name()) {
			files = append(files, p)
		}
		return nil
	})
	if err != nil {
		return true, nil, err
	}
	sort.Strings(files)
	return true, files, nil
}

func mcpReadSingleSource(source, filePath string) (string, string, error) {
	if source != "" {
		name := "inline.alang"
		if IsALIRSource(source) {
			name = "inline.alir"
		}
		if filePath != "" {
			name = filepath.Base(filePath)
		}
		return source, name, nil
	}
	if filePath == "" {
		return "", "", errors.New("請提供 source（規格內容）或 path（.alang / .alir / .albc 檔案路徑）")
	}
	info, err := os.Stat(filePath)
	if err != nil {
		return "", "", fmt.Errorf("無法讀取檔案 %s：%w", filePath, err)
	}
	if info.IsDir() {
		return "", "", fmt.Errorf("%s 是資料夾，此工具僅接受單檔 path 或 source", filePath)
	}
	src, err := mcpReadSpecFile(filePath)
	if err != nil {
		return "", "", err
	}
	return src, filepath.Base(filePath), nil
}

// mcpUnwrapJSONString 允許 MCP 客戶端傳入原始 JSON 物件/陣列或包在 JSON 字串中的 JSON 文字。
func mcpUnwrapJSONString(raw json.RawMessage) ([]byte, error) {
	trimmed := bytes.TrimSpace(raw)
	if len(trimmed) == 0 || bytes.Equal(trimmed, []byte("null")) {
		return nil, nil
	}
	if trimmed[0] == '"' {
		var s string
		if err := json.Unmarshal(trimmed, &s); err != nil {
			return nil, err
		}
		return []byte(strings.TrimSpace(s)), nil
	}
	return trimmed, nil
}

func mcpDecodeNumberJSON(data []byte, dst any) error {
	dec := json.NewDecoder(bytes.NewReader(data))
	dec.UseNumber()
	return dec.Decode(dst)
}

func mcpDecodeMap(raw json.RawMessage) (map[string]any, error) {
	data, err := mcpUnwrapJSONString(raw)
	if err != nil {
		return nil, err
	}
	if len(data) == 0 {
		return map[string]any{}, nil
	}
	var m map[string]any
	if err := mcpDecodeNumberJSON(data, &m); err != nil {
		return nil, err
	}
	if m == nil {
		m = map[string]any{}
	}
	return m, nil
}

func mcpDecodeRuleInputs(raw json.RawMessage) (map[string]map[string]any, error) {
	data, err := mcpUnwrapJSONString(raw)
	if err != nil {
		return nil, err
	}
	if len(data) == 0 {
		return nil, nil
	}
	var m map[string]map[string]any
	if err := mcpDecodeNumberJSON(data, &m); err != nil {
		return nil, err
	}
	return m, nil
}

func mcpDecodeStringMap(raw json.RawMessage) (map[string]string, error) {
	data, err := mcpUnwrapJSONString(raw)
	if err != nil {
		return nil, err
	}
	if len(data) == 0 {
		return nil, nil
	}
	var m map[string]string
	if err := json.Unmarshal(data, &m); err != nil {
		return nil, err
	}
	return m, nil
}

func mcpDecodeGates(raw json.RawMessage) ([]string, error) {
	trimmed := bytes.TrimSpace(raw)
	if len(trimmed) == 0 || bytes.Equal(trimmed, []byte("null")) {
		return []string{}, nil
	}
	if trimmed[0] == '[' {
		var list []string
		if err := json.Unmarshal(trimmed, &list); err != nil {
			return nil, err
		}
		return list, nil
	}
	if trimmed[0] == '"' {
		var s string
		if err := json.Unmarshal(trimmed, &s); err != nil {
			return nil, err
		}
		var out []string
		for _, part := range strings.Split(s, ",") {
			if p := strings.TrimSpace(part); p != "" {
				out = append(out, p)
			}
		}
		return out, nil
	}
	return nil, errors.New("gates 必須為字串陣列或逗號分隔字串")
}

func mcpToolDefs() []mcpToolDef {
	return []mcpToolDef{
		{
			Name:        "alang_guide",
			Description: "Look up A-Lang syntax before writing a specification. Omit topic for a Traditional Chinese overview and example index, or choose a feature such as flow for a focused example. Unknown topics return the available choices. This read-only reference does not validate code. Use alang_check to test your draft.",
			InputSchema: map[string]any{
				"type": "object",
				"properties": map[string]any{
					"topic": map[string]any{"type": "string", "description": "Optional topic. Choose all, rule, memory, transform, flow, protocol, world, a2a, or cas."},
				},
			},
		},
		{
			Name:        "alang_check",
			Description: "Validate a specification before building or running it. Pass inline source or a path to one file or a directory. Returns JSON with ok, summary, diagnostics and timing, plus proofs when available or per-file results for directories. Inspect diagnostics when ok is false. Z3 proofs can be slow. Set z3=false for a quick check, or strict=false to allow warnings. Read-only. Use alang_build to generate artifacts.",
			InputSchema: map[string]any{
				"type": "object",
				"properties": map[string]any{
					"source": map[string]any{"type": "string", "description": "Inline .alang or .alir source. Provide either source or path."},
					"path":   map[string]any{"type": "string", "description": "Path to a .alang, .alir, or .albc file or directory. Provide either path or source."},
					"z3":     map[string]any{"type": "boolean", "description": "Run formal proofs with Z3. Defaults to true."},
					"strict": map[string]any{"type": "boolean", "description": "Treat warnings as failures. Defaults to true."},
				},
			},
		},
		{
			Name:        "alang_build",
			Description: "Compile source or one file (path) to TypeScript by default. Choose target=py, go, rust, wasm, skill, alir or albc for other formats. Use alang_check for validation alone and alang_run for execution. Z3 proofs default on and strict mode rejects warnings. Failed validation returns ok=false and diagnostics before any writes. Success returns JSON containing code, skill files or Base64 binary data. Output paths can create directories and overwrite files. Tests require ts. HTTP and MCP stubs require ts, py or go.",
			InputSchema: map[string]any{
				"type": "object",
				"properties": map[string]any{
					"source":     map[string]any{"type": "string", "description": "Inline .alang or .alir source. Provide either source or path."},
					"path":       map[string]any{"type": "string", "description": "Path to one .alang, .alir, or .albc file. Provide either path or source."},
					"target":     map[string]any{"type": "string", "enum": []string{"ts", "py", "go", "rust", "wasm", "skill", "alir", "albc"}, "description": "Output format. Defaults to ts."},
					"z3":         map[string]any{"type": "boolean", "description": "Enable Z3 verification. Defaults to true."},
					"strict":     map[string]any{"type": "boolean", "description": "Treat warnings as validation failures. Defaults to true."},
					"emit_tests":     map[string]any{"type": "boolean", "description": "Generate automated tests for target=ts only. Defaults to false."},
					"emit_http_stub": map[string]any{"type": "boolean", "description": "Generate a zero-dependency HTTP router or handler for ts, py, or go. Defaults to false."},
					"out_http_stub":  map[string]any{"type": "string", "description": "Providing this file path enables HTTP stub generation even if emit_http_stub is false. Overrides out_dir for this stub."},
					"emit_mcp_stub":  map[string]any{"type": "boolean", "description": "Generate a zero-dependency MCP tool schema and JSON-RPC 2.0 stdio server for ts, py, or go. Defaults to false."},
					"out_mcp_stub":   map[string]any{"type": "string", "description": "Providing this file path enables MCP stub generation even if emit_mcp_stub is false. Overrides out_dir for this stub."},
					"out_path":       map[string]any{"type": "string", "description": "Optional output file path. For target=skill, this can be the root output directory."},
					"out_dir":        map[string]any{"type": "string", "description": "For target=skill, write under <out_dir>/<skill_name>/ and prefer this root over out_path. For code targets, use this directory for requested stubs without explicit paths."},
					"go_package":     map[string]any{"type": "string", "description": "Optional Go package name for target=go."},
				},
			},
		},
		{
			Name:        "alang_explain",
			Description: "Generate a Markdown review report with provenance, gates, diagrams and available Z3 witnesses. Pass inline source or one file directly. Validation runs first and returns JSON diagnostics instead of Markdown on failure. Use alang_check for machine-readable checks alone. The report is returned as text. Only out_path writes it to disk, creating directories and overwriting an existing file.",
			InputSchema: map[string]any{
				"type": "object",
				"properties": map[string]any{
					"source":   map[string]any{"type": "string", "description": "Inline .alang or .alir source. Provide either source or path."},
					"path":     map[string]any{"type": "string", "description": "Path to one .alang, .alir, or .albc file. Provide either path or source."},
					"z3":       map[string]any{"type": "boolean", "description": "Run Z3 proofs and include available witnesses in the report. Defaults to true."},
					"strict":   map[string]any{"type": "boolean", "description": "Treat warnings as validation failures. Defaults to true."},
					"out_path": map[string]any{"type": "string", "description": "Optional file path for the Markdown report."},
				},
			},
		},
		{
			Name:        "alang_ir",
			Description: "Convert inline source or one file between .alang, .alir and .albc for interchange. Set to=albc for bytecode. Returns JSON with text in output or binary in albc_base64, hashes and optional token and nesting statistics. Compilation failures return diagnostics. Only out_path writes or replaces a file, using raw bytes for .albc. Use alang_check for Z3 proofs or alang_build for code generation.",
			InputSchema: map[string]any{
				"type": "object",
				"properties": map[string]any{
					"source":   map[string]any{"type": "string", "description": "Inline .alang or .alir source. Provide either source or path."},
					"path":     map[string]any{"type": "string", "description": "Path to one .alang, .alir, or .albc file. Provide either path or source."},
					"to":       map[string]any{"type": "string", "enum": []string{"alir", "alang", "albc"}, "description": "Output format. Defaults to alir for .alang input and alang for .alir input."},
					"stats":    map[string]any{"type": "boolean", "description": "Compute token counts and parenthesis nesting depth. Defaults to true."},
					"out_path": map[string]any{"type": "string", "description": "Optional file path for the converted artifact."},
				},
			},
		},
		{
			Name:        "alang_run",
			Description: "Evaluate a named unit locally in the Go VM without an LLM. Use alang_check for validation alone. Supply source or path and unit. Pass input for a rule, memory or transform. Inspect ok, errors and any transform value. For flows, omit action to obtain ctx, then pass ctx with one action and any required rule_inputs or token. Save the returned ctx yourself. The VM reports effects without executing them.",
			InputSchema: map[string]any{
				"type": "object",
				"properties": map[string]any{
					"source":      map[string]any{"type": "string", "description": "Inline .alang or .alir source. Provide either source or path."},
					"path":        map[string]any{"type": "string", "description": "Path to one .alang, .alir, or .albc file. Provide either path or source."},
					"unit":        map[string]any{"type": "string", "description": "Name of the rule, memory, transform, or flow to execute."},
					"input":       map[string]any{"description": "Inputs for a rule, memory, or transform as a JSON object or JSON-encoded string."},
					"action":      map[string]any{"type": "string", "description": "Flow action to perform. Omit to return the initial FlowRuntimeCtx."},
					"ctx":         map[string]any{"description": "Current FlowRuntimeCtx as a JSON object. Omit or pass \"init\" to start from the initial state."},
					"rule_inputs": map[string]any{"description": "Inputs for rules and memories required by the transition, keyed by name, e.g. {\"ruleName\": {...}}."},
					"token":       map[string]any{"description": "Ed25519 CapabilityToken object authorizing the principal to pass the flow gate."},
				},
				"required": []string{"unit"},
			},
		},
		{
			Name:        "alang_memory",
			Description: "Analyze memory constraints or world continuity without saving changes. Use evolve or world_evolve with old and new specs to check revisions, or merge with branches A and B for a merge report. For a single spec, use query to find matches for obs or synthesize to measure rewrite savings. world_lens returns a text handoff. world_audit_doc checks a Markdown draft for violations. Other reports are JSON. Use alang_cas to persist an approved revision.",
			InputSchema: map[string]any{
				"type": "object",
				"properties": map[string]any{
					"op":               map[string]any{"type": "string", "enum": []string{"evolve", "merge", "query", "synthesize", "world_lens", "world_evolve", "world_audit_doc"}, "description": "Choose old_source/old_path and new_source/new_path for evolution, a_source/a_path and b_source/b_path for merge, or source/path for other operations."},
					"old_source":       map[string]any{"type": "string", "description": "Previous specification source for evolve or world_evolve."},
					"old_path":         map[string]any{"type": "string", "description": "Previous specification file path for evolve or world_evolve."},
					"new_source":       map[string]any{"type": "string", "description": "New specification source for evolve or world_evolve."},
					"new_path":         map[string]any{"type": "string", "description": "New specification file path for evolve or world_evolve."},
					"human_authorized": map[string]any{"type": "boolean", "description": "Whether a human authorized relaxing constraints for evolve or world_evolve. Defaults to false."},
					"a_source":         map[string]any{"type": "string", "description": "Inline branch A specification for merge. Pair with b_source or b_path."},
					"a_path":           map[string]any{"type": "string", "description": "Specification file path for branch A for merge."},
					"b_source":         map[string]any{"type": "string", "description": "Inline branch B specification for merge. Pair with a_source or a_path."},
					"b_path":           map[string]any{"type": "string", "description": "Specification file path for branch B for merge."},
					"source":           map[string]any{"type": "string", "description": "Specification source for query, synthesize, world_lens, or world_audit_doc."},
					"path":             map[string]any{"type": "string", "description": "Specification file path for query, synthesize, world_lens, or world_audit_doc."},
					"unit":             map[string]any{"type": "string", "description": "Optional memory, rule, or world name."},
					"actor":            map[string]any{"type": "string", "description": "For world_lens, restrict the view to this entity."},
					"compact":          map[string]any{"type": "boolean", "description": "Use a compact handoff card for world_lens. Defaults to true."},
					"doc_content":      map[string]any{"type": "string", "description": "Markdown draft for world_audit_doc. Takes precedence over doc_path when nonempty."},
					"doc_path":         map[string]any{"type": "string", "description": "Path to the Markdown draft for world_audit_doc. Takes precedence over doc_path when nonempty."},
					"obs":              map[string]any{"description": "Observed field values for query as a JSON object, e.g. {\"discount_bps\": 1500}."},
				},
				"required": []string{"op"},
			},
		},
		{
			Name:        "alang_a2a",
			Description: "Prepare negotiation data locally without sending messages or saving keys. Use partial_eval with source or path and known inputs to produce a residual packet. Redaction removes known by default but thresholds may remain visible. Pass residual and a peer spec to solve for a Z3 solution. keygen returns Ed25519 pub_key and secret priv_key. Keep secrets out of logs. sign_token takes priv, principal, id and gates and returns a signed capability. Use alang_bus for delivery.",
			InputSchema: map[string]any{
				"type": "object",
				"properties": map[string]any{
					"op":          map[string]any{"type": "string", "enum": []string{"partial_eval", "solve", "keygen", "sign_token"}, "description": "Agent-to-agent operation."},
					"source":      map[string]any{"type": "string", "description": "Specification source for partial_eval or as a fallback for solve."},
					"path":        map[string]any{"type": "string", "description": "Specification file path for partial_eval or as a fallback for solve."},
					"peer_source": map[string]any{"type": "string", "description": "Peer specification source for solve."},
					"peer_path":   map[string]any{"type": "string", "description": "Peer specification file path for solve."},
					"unit":         map[string]any{"type": "string", "description": "Optional rule or memory name for partial_eval or solve."},
					"known":        map[string]any{"description": "Known inputs as a JSON object for partial_eval or solve. Use this to apply private local budgets or limits during solve."},
					"redact_known": map[string]any{"type": "boolean", "description": "Clear known fields from the partial_eval result. Defaults to redaction. An explicit redact_known overrides keep_known."},
					"keep_known":   map[string]any{"type": "boolean", "description": "Keep known fields in partial_eval results for debugging or sharing public inputs. Defaults to false."},
					"residual":     map[string]any{"description": "ResidualPacket for solve as a JSON object, JSON string, or file path."},
					"objective":    map[string]any{"description": "Optional optimization objectives for solve, e.g. {\"price\":\"minimize\"} or {\"minimize\":\"price\"}."},
					"priority":     map[string]any{"description": "Lexicographic priority for multiple solve objectives as an array or comma-separated string, e.g. \"price,lead_days\"."},
					"priv":        map[string]any{"type": "string", "description": "Ed25519 private key in hexadecimal for sign_token."},
					"principal":   map[string]any{"type": "string", "enum": []string{"human", "verifier", "agent"}, "description": "Principal type for sign_token. Choose human, verifier or agent."},
					"id":          map[string]any{"type": "string", "description": "Principal identifier for sign_token, e.g. cfo."},
					"gates":       map[string]any{"description": "Gates authorized by sign_token as a string array or comma-separated string."},
					"fencing":     map[string]any{"type": "integer", "description": "Monotonically increasing fencing token for sign_token. Defaults to 1."},
					"spec_hash":   map[string]any{"type": "string", "description": "Optional specification hash to bind to the signed token."},
					"ttl_sec":     map[string]any{"type": "integer", "description": "Token lifetime in seconds. Set to 0 for no expiration."},
				},
				"required": []string{"op"},
			},
		},
		{
			Name:        "alang_grammar",
			Description: "Export a reusable decoding grammar for linear .alir SSA. Choose gbnf for llama.cpp, lark for a CFG or json_schema for JSON Schema. Omit both source and path for a generic grammar, or supply one spec to constrain names and types. Returns grammar, format and specialized in JSON or diagnostics on invalid input. Read-only. Use alang_complete for the next token or alang_guide for .alang syntax.",
			InputSchema: map[string]any{
				"type": "object",
				"properties": map[string]any{
					"format": map[string]any{"type": "string", "enum": []string{"gbnf", "lark", "json_schema"}, "description": "Grammar format. Defaults to gbnf."},
					"source": map[string]any{"type": "string", "description": "Optional source to specialize the grammar with declared variables, types, and fields."},
					"path":   map[string]any{"type": "string", "description": "Optional specification file path to specialize the grammar with declared variables, types, and fields."},
				},
			},
		},
		{
			Name:        "alang_complete",
			Description: "Suggest legal next tokens while generating linear .alir. Send the full prefix each time, preserving trailing whitespace to distinguish a finished token from a partial one. Returns JSON with valid_prefix, complete_line, expected_category and allowed_tokens. If invalid, inspect reason and revise the prefix. Stateless and read-only. Use alang_check for a finished program or alang_grammar for a reusable grammar.",
			InputSchema: map[string]any{
				"type": "object",
				"properties": map[string]any{
					"prefix": map[string]any{"type": "string", "description": "Full .alir text so far, including newlines. Pass an empty string for initial suggestions."},
				},
				"required": []string{"prefix"},
			},
		},
		{
			Name:        "alang_cert",
			Description: "Issue or verify portable proof certificates for one specification. Pass source or path for both operations. issue runs Z3 and returns count and certificates in JSON. Supply priv_hex only for Ed25519 signing. Keep it secret. To verify offline without Z3, pass the certificates array as cert_json with the same spec. Check overall ok and per-unit results for errors. No files are written. Use alang_check for diagnostics alone.",
			InputSchema: map[string]any{
				"type": "object",
				"properties": map[string]any{
					"op":        map[string]any{"type": "string", "enum": []string{"issue", "verify"}, "description": "Certificate operation."},
					"source":    map[string]any{"type": "string", "description": "Specification source. Provide either source or path."},
					"path":      map[string]any{"type": "string", "description": "Specification file path. Provide either path or source."},
					"priv_hex":  map[string]any{"type": "string", "description": "Optional hexadecimal Ed25519 private key for signing during issue. Omit for unsigned certificates."},
					"cert_json": map[string]any{"description": "One ProofCertificate or an array of certificates for verify, supplied as JSON, a JSON string, or a file path."},
				},
				"required": []string{"op"},
			},
		},
		{
			Name:        "alang_cas",
			Description: "Inspect or update a persistent local memory store. Use status for a summary, history for changes and rejections, or audit with index for an inclusion_proof. Pass it as proof_json to verify_proof. Opening a store can create directories. init_trust sets or replaces the human key. commit writes a revision from source or path and returns a receipt. Rejections may be logged. Use alang_memory to preview changes without committing.",
			InputSchema: map[string]any{
				"type": "object",
				"properties": map[string]any{
					"op":               map[string]any{"type": "string", "enum": []string{"status", "commit", "history", "audit", "verify_proof", "init_trust"}, "description": "Repository operation."},
					"store_dir":        map[string]any{"type": "string", "description": "Repository directory. Defaults to .alang-cas."},
					"compact":          map[string]any{"type": "boolean", "description": "Return a compact one-line text summary for status or history."},
					"unit":             map[string]any{"type": "string", "description": "Filter history or audit by memory name."},
					"diff":             map[string]any{"type": "boolean", "description": "Include changes across epochs and rejected attempts in the audit."},
					"source":           map[string]any{"type": "string", "description": "Specification source for commit. Provide either source or path."},
					"path":             map[string]any{"type": "string", "description": "Specification file path for commit. Provide either path or source."},
					"human_authorized": map[string]any{"type": "boolean", "description": "Whether a human authorized relaxing memory constraints for commit. If human.pub is pinned, supply cap_token instead."},
					"cap_token":        map[string]any{"description": "Ed25519-signed human CapabilityToken JSON for commit. Required when human.pub is pinned."},
					"pub_hex":          map[string]any{"type": "string", "description": "Human approver's Ed25519 public key for init_trust as 64 hexadecimal characters."},
					"author":           map[string]any{"type": "string", "description": "Identity of the committer."},
					"priv_hex":         map[string]any{"type": "string", "description": "Optional hexadecimal Ed25519 private key for signing repository certificates during commit."},
					"index":            map[string]any{"type": "integer", "description": "Leaf index for an RFC 6962 inclusion proof. Leave diff false because audit processes diff before index."},
					"proof_json":       map[string]any{"description": "MerkleInclusionProof for verify_proof as a JSON object, JSON string, or file path."},
				},
				"required": []string{"op"},
			},
		},
		{
			Name:        "alang_bus",
			Description: "Coordinate a stateful negotiation. Use open with source or file to create a session. Reuse its session_id to join with role and pub_key_hex, then send as that role. These operations persist locally in store_dir unless server selects a remote HTTP endpoint. Supply priv_key_hex to sign sends locally. Use inbox with since_seq for new messages or transcript for the log and Merkle root. Check JSON errors before retrying a send. Use alang_a2a for local solving or key generation.",
			InputSchema: map[string]any{
				"type": "object",
				"properties": map[string]any{
					"op":                  map[string]any{"type": "string", "enum": []string{"open", "join", "send", "inbox", "transcript"}, "description": "Negotiation bus operation."},
					"server":              map[string]any{"type": "string", "description": "OmegaDaemon HTTP URL, e.g. http://127.0.0.1:18945. Omit to use the local bus without a server."},
					"store_dir":           map[string]any{"type": "string", "description": "Local bus storage directory. Defaults to .alang-cas when server is omitted."},
					"session_id":          map[string]any{"type": "string", "description": "Session ID for join, send, inbox, or transcript."},
					"file":                map[string]any{"type": "string", "description": "Path to a .alang, .alir, or .albc file for open. Provide either file or source."},
					"source":              map[string]any{"type": "string", "description": "Inline specification for open. Provide either source or file."},
					"base_dir":            map[string]any{"type": "string", "description": "Base directory for resolving imports during open. Defaults to the directory containing file when supplied."},
					"protocol_name":       map[string]any{"type": "string", "description": "Protocol name for open."},
					"require_signed_al2a": map[string]any{"type": "boolean", "description": "Require signed AL2A envelopes and type checks for every step when opening a session. Defaults to false."},
					"role_pub_keys":       map[string]any{"description": "Optional map of roles to pinned public keys for open. Each key must contain 64 hexadecimal characters."},
					"role":                map[string]any{"type": "string", "description": "Required for join and send. Optional role filter for inbox."},
					"pub_key_hex":         map[string]any{"type": "string", "description": "Role's Ed25519 public key for join as 64 hexadecimal characters."},
					"priv_key_hex":        map[string]any{"type": "string", "description": "Role's Ed25519 private key for send as 128 hexadecimal characters. If supplied, the server wraps and signs the binary AL2A envelope."},
					"step_id":             map[string]any{"type": "string", "description": "Optional step ID for send."},
					"branch":              map[string]any{"type": "string", "description": "Branch name to select at a choice node during send."},
					"performative":        map[string]any{"type": "string", "enum": []string{"PROPOSE", "ASK_RESIDUAL", "REFUTE_FARKAS", "ACCEPT_WITNESS", "COMMIT_RECEIPT"}, "description": "Optional negotiation speech act for send."},
					"payload":             map[string]any{"description": "Optional typed JSON payload for send."},
					"residual":            map[string]any{"description": "Optional ResidualPacket JSON for send. The known fields are cleared by default to protect private inputs."},
					"redact_known":        map[string]any{"type": "boolean", "description": "Clear known fields from the outgoing residual packet by default. An explicit redact_known overrides keep_known."},
					"keep_known":          map[string]any{"type": "boolean", "description": "Explicitly retain known fields in the outgoing residual packet. Defaults to false."},
					"farkas_proof":        map[string]any{"description": "Optional FarkasProof JSON for send."},
					"rule_inputs":         map[string]any{"description": "Inputs for rules and memories required by the step, keyed by name, e.g. {\"ruleName\": {...}}."},
					"fencing_token":       map[string]any{"type": "integer", "description": "Monotonically increasing fencing token for send. Defaults to 1."},
					"protocol_hash":       map[string]any{"type": "string", "description": "Protocol hash for the AL2A header as 64 hexadecimal characters to prevent cross-session replay."},
					"kind":                map[string]any{"type": "integer", "description": "Payload type code from 0 to 3. Defaults to 1 with a residual packet and 0 otherwise."},
					"since_seq":           map[string]any{"type": "integer", "description": "Only return inbox messages with a sequence number greater than this value. Defaults to 0."},
					"wait_ms":             map[string]any{"type": "integer", "description": "Inbox long-poll timeout in milliseconds, up to 30000."},
				},
				"required": []string{"op"},
			},
		},
	}
}

func mcpCheckReport(file string, res CompileResult, z3 bool) map[string]any {
	m := map[string]any{
		"ok":          res.Ok,
		"file":        filepath.ToSlash(file),
		"elapsed_ms":  res.ElapsedMs,
		"summary":     res.Summary,
		"diagnostics": res.Diagnostics,
	}
	if z3 && res.Ok && len(res.Proofs) > 0 {
		m["proofs"] = res.Proofs
	}
	return m
}

func mcpRunCheck(rawArgs json.RawMessage) mcpCallResult {
	var in struct {
		Source string `json:"source"`
		Path   string `json:"path"`
		Z3     *bool  `json:"z3"`
		Strict *bool  `json:"strict"`
	}
	if len(rawArgs) > 0 {
		if err := json.Unmarshal(rawArgs, &in); err != nil {
			return mcpErrResult("參數解析失敗：" + err.Error())
		}
	}
	z3 := mcpBoolDefault(in.Z3, true)
	strict := mcpBoolDefault(in.Strict, true)

	if in.Source != "" {
		name := "inline.alang"
		if IsALIRSource(in.Source) {
			name = "inline.alir"
		}
		if in.Path != "" {
			name = filepath.Base(in.Path)
		}
		baseDir := ""
		if in.Path != "" {
			baseDir = filepath.Dir(in.Path)
		}
		res := Compile(in.Source, CompileOptions{Z3: z3, Strict: strict, SourceName: name, BaseDir: baseDir})
		return mcpJSONResult(mcpCheckReport(name, res, z3))
	}
	if in.Path == "" {
		return mcpErrResult("請提供 source 或 path")
	}
	isDir, files, err := mcpCollectFiles(in.Path)
	if err != nil {
		return mcpErrResult("無法讀取路徑：" + err.Error())
	}
	if !isDir {
		src, err := mcpReadSpecFile(files[0])
		if err != nil {
			return mcpErrResult(err.Error())
		}
		res := Compile(src, CompileOptions{Z3: z3, Strict: strict, SourceName: filepath.Base(files[0]), BaseDir: filepath.Dir(files[0])})
		return mcpJSONResult(mcpCheckReport(files[0], res, z3))
	}
	if len(files) == 0 {
		return mcpErrResult("資料夾內找不到任何 .alang / .alir / .albc 檔案：" + in.Path)
	}

	var results []map[string]any
	allOk := true
	var sumRules, sumTr, sumMem, sumFlows, sumProto, sumErr, sumWarn int
	var totalMs float64
	for _, f := range files {
		src, err := mcpReadSpecFile(f)
		if err != nil {
			return mcpErrResult(err.Error())
		}
		res := Compile(src, CompileOptions{Z3: z3, Strict: strict, SourceName: filepath.Base(f), BaseDir: filepath.Dir(f)})
		if !res.Ok {
			allOk = false
		}
		totalMs += res.ElapsedMs
		sumRules += res.Summary.Rules
		sumTr += res.Summary.Transforms
		sumMem += res.Summary.Memories
		sumFlows += res.Summary.Flows
		sumProto += res.Summary.Protocols
		sumErr += res.Summary.Errors
		sumWarn += res.Summary.Warnings
		results = append(results, mcpCheckReport(f, res, z3))
	}
	z3Stat := "off"
	if z3 {
		z3Stat = "ok"
	}
	report := map[string]any{
		"ok":               allOk,
		"dir":              filepath.ToSlash(in.Path),
		"strict":           strict,
		"files_checked":    len(results),
		"total_elapsed_ms": math.Round(totalMs*100) / 100,
		"summary": CompileSummary{
			Rules: sumRules, Transforms: sumTr, Memories: sumMem, Flows: sumFlows, Protocols: sumProto,
			Errors: sumErr, Warnings: sumWarn, Z3: z3Stat,
		},
		"results": results,
	}
	return mcpJSONResult(report)
}

func mcpRunBuild(rawArgs json.RawMessage) mcpCallResult {
	var in struct {
		Source    string `json:"source"`
		Path      string `json:"path"`
		Target    string `json:"target"`
		Z3        *bool  `json:"z3"`
		Strict    *bool  `json:"strict"`
		EmitTests    bool   `json:"emit_tests"`
		EmitHTTPStub bool   `json:"emit_http_stub"`
		OutHTTPStub  string `json:"out_http_stub"`
		EmitMCPStub  bool   `json:"emit_mcp_stub"`
		OutMCPStub   string `json:"out_mcp_stub"`
		OutPath      string `json:"out_path"`
		OutDir       string `json:"out_dir"`
		GoPackage    string `json:"go_package"`
	}
	if len(rawArgs) > 0 {
		if err := json.Unmarshal(rawArgs, &in); err != nil {
			return mcpErrResult("參數解析失敗：" + err.Error())
		}
	}
	src, sourceName, err := mcpReadSingleSource(in.Source, in.Path)
	if err != nil {
		return mcpErrResult(err.Error())
	}
	if in.Target == "" {
		in.Target = "ts"
	}
	switch in.Target {
	case "ts", "py", "go", "rust", "wasm", "skill", "alir", "albc":
	default:
		return mcpErrResult("不支援的 target：" + in.Target + "（僅支援 ts | py | go | rust | wasm | skill | alir | albc）")
	}
	target := TargetLang(in.Target)
	if in.EmitTests && target != TargetTS {
		return mcpErrResult("emit_tests 目前僅支援 target=ts")
	}
	wantHTTPStub := in.EmitHTTPStub || strings.TrimSpace(in.OutHTTPStub) != ""
	wantMCPStub := in.EmitMCPStub || strings.TrimSpace(in.OutMCPStub) != ""
	if (wantHTTPStub || wantMCPStub) && target != TargetTS && target != TargetPy && target != TargetGo {
		return mcpErrResult("emit_http_stub / emit_mcp_stub 目前支援 target=ts|py|go")
	}
	z3 := mcpBoolDefault(in.Z3, true)
	strict := mcpBoolDefault(in.Strict, true)
	baseDir := ""
	if in.Path != "" {
		baseDir = filepath.Dir(in.Path)
	}

	mcpRelImport := func(fromFile, toFile string) string {
		if fromFile == "" || toFile == "" {
			return ""
		}
		absFrom, err1 := filepath.Abs(filepath.Dir(fromFile))
		absTo, err2 := filepath.Abs(toFile)
		if err1 != nil || err2 != nil {
			return ""
		}
		rel, err := filepath.Rel(absFrom, absTo)
		if err != nil {
			return ""
		}
		rel = filepath.ToSlash(rel)
		if !strings.HasPrefix(rel, ".") {
			rel = "./" + rel
		}
		return rel
	}

	baseNoExt := strings.TrimSuffix(strings.TrimSuffix(strings.TrimSuffix(strings.TrimSuffix(filepath.Base(sourceName), ".alang"), ".al"), ".alir"), ".albc")
	if baseNoExt == "" {
		baseNoExt = "out"
	}
	httpOutPath := strings.TrimSpace(in.OutHTTPStub)
	mcpOutPath := strings.TrimSpace(in.OutMCPStub)
	if in.OutDir != "" && target != TargetSkill {
		if wantHTTPStub && httpOutPath == "" {
			switch target {
			case TargetPy:
				httpOutPath = filepath.Join(in.OutDir, baseNoExt+"_http_stub.py")
			case TargetGo:
				httpOutPath = filepath.Join(in.OutDir, baseNoExt+"_http_stub.go")
			default:
				httpOutPath = filepath.Join(in.OutDir, baseNoExt+".http.ts")
			}
		}
		if wantMCPStub && mcpOutPath == "" {
			switch target {
			case TargetPy:
				mcpOutPath = filepath.Join(in.OutDir, baseNoExt+"_mcp_stub.py")
			case TargetGo:
				mcpOutPath = filepath.Join(in.OutDir, baseNoExt+"_mcp_stub.go")
			default:
				mcpOutPath = filepath.Join(in.OutDir, baseNoExt+".mcp.ts")
			}
		}
	}

	res := Compile(src, CompileOptions{
		Z3:                 z3,
		Strict:             strict,
		Emit:               true,
		Target:             target,
		EmitTests:          in.EmitTests,
		TestImportPath:     "./" + sourceName,
		EmitHTTPStub:       wantHTTPStub,
		HTTPStubImportPath: mcpRelImport(httpOutPath, in.OutPath),
		EmitMCPStub:        wantMCPStub,
		MCPStubImportPath:  mcpRelImport(mcpOutPath, in.OutPath),
		SourceName:         sourceName,
		GoPackage:          in.GoPackage,
		BaseDir:            baseDir,
	})
	if !res.Ok {
		failReport := mcpCheckReport(sourceName, res, z3)
		failReport["target"] = in.Target
		return mcpJSONResult(failReport)
	}

	out := map[string]any{
		"ok":         true,
		"file":       sourceName,
		"target":     in.Target,
		"elapsed_ms": res.ElapsedMs,
		"summary":    res.Summary,
	}

	switch target {
	case TargetSkill:
		if res.SkillBundle == nil {
			return mcpErrResult("SkillBundle 生成失敗")
		}
		b := res.SkillBundle
		out["skill_name"] = b.SkillName
		out["albc_hash"] = b.AlbcHashHex
		out["skill_md"] = b.SkillMD
		out["memory_alang"] = b.MemoryAlang
		out["memory_alir"] = b.MemoryAlir
		out["guard_mjs"] = b.GuardMJS
		destRoot := in.OutDir
		if destRoot == "" {
			destRoot = in.OutPath
		}
		if destRoot != "" {
			skillDir, wErr := WriteSkillBundle(*b, destRoot)
			if wErr != nil {
				return mcpErrResult("寫入 Skill Bundle 失敗：" + wErr.Error())
			}
			out["skill_dir"] = filepath.ToSlash(skillDir)
			out["files"] = []string{"SKILL.md", "memory.alang", "memory.alir", "memory.albc", "scripts/guard.mjs"}
		}

	case TargetALBC:
		out["albc_hash"] = res.AlbcHashHex
		out["albc_bytes"] = len(res.AlbcBytes)
		out["albc_base64"] = base64.StdEncoding.EncodeToString(res.AlbcBytes)
		if in.OutPath != "" {
			if err := os.MkdirAll(filepath.Dir(in.OutPath), 0o755); err != nil {
				return mcpErrResult("建立輸出目錄失敗：" + err.Error())
			}
			if err := os.WriteFile(in.OutPath, res.AlbcBytes, 0o644); err != nil {
				return mcpErrResult("寫入 .albc 檔案失敗：" + err.Error())
			}
			out["out"] = filepath.ToSlash(in.OutPath)
		}

	case TargetWasm:
		exports := res.WasmExports
		if exports == nil {
			exports = []string{}
		}
		out["wasm_bytes"] = len(res.WasmBytes)
		out["wasm_exports"] = exports
		out["wasm_base64"] = base64.StdEncoding.EncodeToString(res.WasmBytes)
		if in.OutPath != "" {
			if err := os.MkdirAll(filepath.Dir(in.OutPath), 0o755); err != nil {
				return mcpErrResult("建立輸出目錄失敗：" + err.Error())
			}
			if err := os.WriteFile(in.OutPath, res.WasmBytes, 0o644); err != nil {
				return mcpErrResult("寫入 .wasm 檔案失敗：" + err.Error())
			}
			out["out"] = filepath.ToSlash(in.OutPath)
		}

	default:
		out["code"] = res.Code
		if res.TestsTs != "" {
			out["tests_ts"] = res.TestsTs
		}
		if res.HTTPStubCode != "" {
			out["http_stub_code"] = res.HTTPStubCode
		}
		if res.MCPStubCode != "" {
			out["mcp_stub_code"] = res.MCPStubCode
		}
		if in.OutPath != "" {
			if err := os.MkdirAll(filepath.Dir(in.OutPath), 0o755); err != nil {
				return mcpErrResult("建立輸出目錄失敗：" + err.Error())
			}
			if err := os.WriteFile(in.OutPath, []byte(res.Code), 0o644); err != nil {
				return mcpErrResult("寫入檔案失敗：" + err.Error())
			}
			out["out"] = filepath.ToSlash(in.OutPath)
		}
		if httpOutPath != "" && res.HTTPStubCode != "" {
			if err := os.MkdirAll(filepath.Dir(httpOutPath), 0o755); err != nil {
				return mcpErrResult("建立 HTTP Stub 輸出目錄失敗：" + err.Error())
			}
			if err := os.WriteFile(httpOutPath, []byte(res.HTTPStubCode), 0o644); err != nil {
				return mcpErrResult("寫入 HTTP Stub 失敗：" + err.Error())
			}
			out["out_http_stub"] = filepath.ToSlash(httpOutPath)
		}
		if mcpOutPath != "" && res.MCPStubCode != "" {
			if err := os.MkdirAll(filepath.Dir(mcpOutPath), 0o755); err != nil {
				return mcpErrResult("建立 MCP Stub 輸出目錄失敗：" + err.Error())
			}
			if err := os.WriteFile(mcpOutPath, []byte(res.MCPStubCode), 0o644); err != nil {
				return mcpErrResult("寫入 MCP Stub 失敗：" + err.Error())
			}
			out["out_mcp_stub"] = filepath.ToSlash(mcpOutPath)
		}
	}
	return mcpJSONResult(out)
}

func mcpRunExplain(rawArgs json.RawMessage) mcpCallResult {
	var in struct {
		Source  string `json:"source"`
		Path    string `json:"path"`
		Z3      *bool  `json:"z3"`
		Strict  *bool  `json:"strict"`
		OutPath string `json:"out_path"`
	}
	if len(rawArgs) > 0 {
		if err := json.Unmarshal(rawArgs, &in); err != nil {
			return mcpErrResult("參數解析失敗：" + err.Error())
		}
	}
	src, sourceName, err := mcpReadSingleSource(in.Source, in.Path)
	if err != nil {
		return mcpErrResult(err.Error())
	}
	z3 := mcpBoolDefault(in.Z3, true)
	strict := mcpBoolDefault(in.Strict, true)

	baseDir := ""
	if in.Path != "" {
		baseDir = filepath.Dir(in.Path)
	}
	res := Compile(src, CompileOptions{Z3: z3, Strict: strict, SourceName: sourceName, BaseDir: baseDir})
	if !res.Ok {
		return mcpJSONResult(mcpCheckReport(sourceName, res, z3))
	}
	md := EmitExplain(res, sourceName)
	if in.OutPath != "" {
		if err := os.MkdirAll(filepath.Dir(in.OutPath), 0o755); err != nil {
			return mcpErrResult("建立輸出目錄失敗：" + err.Error())
		}
		if err := os.WriteFile(in.OutPath, []byte(md), 0o644); err != nil {
			return mcpErrResult("寫入檔案失敗：" + err.Error())
		}
	}
	return mcpCallResult{Content: []mcpTextContent{{Type: "text", Text: md}}}
}

func mcpRunIR(rawArgs json.RawMessage) mcpCallResult {
	var in struct {
		Source  string `json:"source"`
		Path    string `json:"path"`
		To      string `json:"to"`
		Stats   *bool  `json:"stats"`
		OutPath string `json:"out_path"`
	}
	if len(rawArgs) > 0 {
		if err := json.Unmarshal(rawArgs, &in); err != nil {
			return mcpErrResult("參數解析失敗：" + err.Error())
		}
	}
	src, sourceName, err := mcpReadSingleSource(in.Source, in.Path)
	if err != nil {
		return mcpErrResult(err.Error())
	}
	clean := strings.TrimPrefix(src, "\uFEFF")
	inputIsALIR := IsALIRSource(clean)

	baseDir := ""
	if in.Path != "" {
		baseDir = filepath.Dir(in.Path)
	}
	res := Compile(clean, CompileOptions{Z3: false, Strict: false, SourceName: sourceName, BaseDir: baseDir})
	if !res.Ok {
		return mcpJSONResult(mcpCheckReport(sourceName, res, false))
	}
	alirProg, err := CompileToALIR(res.Ast)
	if err != nil {
		return mcpErrResult("ALIR 轉換失敗：" + err.Error())
	}
	alirText := FormatALIR(alirProg)
	alangText := ProjectToAlang(alirProg)
	albcBytes, albcSum, err := EncodeALBC(alirProg)
	if err != nil {
		return mcpErrResult("ALBC 編碼失敗：" + err.Error())
	}
	albcHashHex := hex.EncodeToString(albcSum[:])

	to := strings.ToLower(strings.TrimSpace(in.To))
	if to == "" {
		if inputIsALIR {
			to = "alang"
		} else {
			to = "alir"
		}
	}
	if to != "alir" && to != "alang" && to != "albc" {
		return mcpErrResult("不支援的 to 格式：" + to + "（僅支援 alir | alang | albc）")
	}

	out := map[string]any{
		"ok":             true,
		"file":           sourceName,
		"to":             to,
		"canonical_hash": hex.EncodeToString(alirProg.Digest[:]),
		"albc_hash":      albcHashHex,
		"albc_bytes":     len(albcBytes),
	}
	switch to {
	case "alir":
		out["output"] = alirText
	case "alang":
		out["output"] = alangText
	case "albc":
		out["albc_base64"] = base64.StdEncoding.EncodeToString(albcBytes)
	}
	if mcpBoolDefault(in.Stats, true) {
		origAlang := alangText
		if !inputIsALIR {
			origAlang = clean
		}
		out["stats"] = MeasureTokenEfficiency(origAlang, alirText, alirProg.Digest)
	}
	if in.OutPath != "" {
		if err := os.MkdirAll(filepath.Dir(in.OutPath), 0o755); err != nil {
			return mcpErrResult("建立輸出目錄失敗：" + err.Error())
		}
		var writeData []byte
		switch to {
		case "alir":
			writeData = []byte(alirText)
		case "alang":
			writeData = []byte(alangText)
		case "albc":
			writeData = albcBytes
		}
		if err := os.WriteFile(in.OutPath, writeData, 0o644); err != nil {
			return mcpErrResult("寫入檔案失敗：" + err.Error())
		}
		out["out"] = filepath.ToSlash(in.OutPath)
	}
	return mcpJSONResult(out)
}

func mcpRunVM(rawArgs json.RawMessage) mcpCallResult {
	var in struct {
		Source     string          `json:"source"`
		Path       string          `json:"path"`
		Unit       string          `json:"unit"`
		Input      json.RawMessage `json:"input"`
		Action     string          `json:"action"`
		Ctx        json.RawMessage `json:"ctx"`
		RuleInputs json.RawMessage `json:"rule_inputs"`
		Token      json.RawMessage `json:"token"`
	}
	if len(rawArgs) > 0 {
		if err := json.Unmarshal(rawArgs, &in); err != nil {
			return mcpErrResult("參數解析失敗：" + err.Error())
		}
	}
	if strings.TrimSpace(in.Unit) == "" {
		return mcpErrResult("請提供 unit 名稱")
	}
	src, sourceName, err := mcpReadSingleSource(in.Source, in.Path)
	if err != nil {
		return mcpErrResult(err.Error())
	}
	baseDir := ""
	if in.Path != "" {
		baseDir = filepath.Dir(in.Path)
	}
	res := Compile(src, CompileOptions{Z3: false, Strict: false, SourceName: sourceName, BaseDir: baseDir})
	if !res.Ok {
		return mcpJSONResult(mcpCheckReport(sourceName, res, false))
	}

	unit := strings.TrimSpace(in.Unit)
	for _, r := range res.Ast.Rules {
		if r.Name == unit {
			inp, err := mcpDecodeMap(in.Input)
			if err != nil {
				return mcpErrResult("input 解析失敗：" + err.Error())
			}
			ev := EvalRuleVM(res.Ast, unit, inp)
			out := map[string]any{"ok": ev.Ok, "kind": "rule", "unit": unit}
			if len(ev.Errors) > 0 {
				out["errors"] = ev.Errors
			}
			return mcpJSONResult(out)
		}
	}
	for _, m := range res.Ast.Memories {
		if m.Name == unit {
			inp, err := mcpDecodeMap(in.Input)
			if err != nil {
				return mcpErrResult("input 解析失敗：" + err.Error())
			}
			ev := EvalMemoryVM(res.Ast, unit, inp)
			out := map[string]any{"ok": ev.Ok, "kind": "memory", "unit": unit}
			if len(ev.Errors) > 0 {
				out["errors"] = ev.Errors
			}
			return mcpJSONResult(out)
		}
	}
	for _, tr := range res.Ast.Transforms {
		if tr.Name == unit {
			inp, err := mcpDecodeMap(in.Input)
			if err != nil {
				return mcpErrResult("input 解析失敗：" + err.Error())
			}
			ev := EvalTransformVM(res.Ast, unit, inp)
			out := map[string]any{"ok": ev.Ok, "kind": "transform", "unit": unit}
			if ev.Value != nil {
				out["value"] = ev.Value
			}
			if len(ev.Errors) > 0 {
				out["errors"] = ev.Errors
			}
			return mcpJSONResult(out)
		}
	}
	for _, fl := range res.Ast.Flows {
		if fl.Name == unit {
			var ctx FlowRuntimeCtx
			ctxBytes, err := mcpUnwrapJSONString(in.Ctx)
			if err != nil {
				return mcpErrResult("ctx 解析失敗：" + err.Error())
			}
			if len(ctxBytes) == 0 || strings.EqualFold(string(ctxBytes), "init") {
				ctx, err = CreateFlowCtxVM(res.Ast, unit)
				if err != nil {
					return mcpErrResult(err.Error())
				}
			} else {
				if err := json.Unmarshal(ctxBytes, &ctx); err != nil {
					return mcpErrResult("ctx JSON 解析失敗：" + err.Error())
				}
				if ctx.LoopCounts == nil {
					ctx.LoopCounts = map[string]int64{}
				}
				if ctx.PassedGates == nil {
					ctx.PassedGates = []string{}
				}
				if ctx.PassedRules == nil {
					ctx.PassedRules = []string{}
				}
			}
			if strings.TrimSpace(in.Action) == "" {
				return mcpJSONResult(map[string]any{"ok": true, "kind": "flow", "unit": unit, "ctx": ctx})
			}
			ruleInputs, err := mcpDecodeRuleInputs(in.RuleInputs)
			if err != nil {
				return mcpErrResult("rule_inputs 解析失敗：" + err.Error())
			}
			var capTok *CapabilityToken
			tokBytes, err := mcpUnwrapJSONString(in.Token)
			if err != nil {
				return mcpErrResult("token 解析失敗：" + err.Error())
			}
			if len(tokBytes) > 0 {
				var parsedTok CapabilityToken
				if err := json.Unmarshal(tokBytes, &parsedTok); err != nil {
					return mcpErrResult("token JSON 解析失敗：" + err.Error())
				}
				capTok = &parsedTok
			}
			fencing := NewFencingTracker()
			if ctx.LastFencing > 0 {
				_ = fencing.ValidateAndAdvance(unit, ctx.LastFencing)
			}
			step := StepFlowVM(res.Ast, unit, ctx, in.Action, ruleInputs, capTok, fencing)
			out := map[string]any{"ok": step.Ok, "kind": "flow", "unit": unit}
			if step.Ok {
				out["ctx"] = step.Ctx
				if len(step.Effects) > 0 {
					out["effects"] = step.Effects
				}
			} else {
				out["error"] = step.Error
				if len(step.RuleErrors) > 0 {
					out["ruleErrors"] = step.RuleErrors
				}
			}
			return mcpJSONResult(out)
		}
	}
	return mcpJSONResult(map[string]any{"ok": false, "error": "unknown_unit:" + unit, "unit": unit})
}

func mcpRunMemory(rawArgs json.RawMessage) mcpCallResult {
	var in struct {
		Op              string          `json:"op"`
		OldSource       string          `json:"old_source"`
		OldPath         string          `json:"old_path"`
		NewSource       string          `json:"new_source"`
		NewPath         string          `json:"new_path"`
		HumanAuthorized bool            `json:"human_authorized"`
		ASource         string          `json:"a_source"`
		APath           string          `json:"a_path"`
		BSource         string          `json:"b_source"`
		BPath           string          `json:"b_path"`
		SourceA         string          `json:"source_a"`
		PathA           string          `json:"path_a"`
		SourceB         string          `json:"source_b"`
		PathB           string          `json:"path_b"`
		Source          string          `json:"source"`
		Path            string          `json:"path"`
		Unit            string          `json:"unit"`
		Actor           string          `json:"actor"`
		Compact         *bool           `json:"compact"`
		DocContent      string          `json:"doc_content"`
		DocPath         string          `json:"doc_path"`
		Obs             json.RawMessage `json:"obs"`
	}
	if len(rawArgs) > 0 {
		if err := json.Unmarshal(rawArgs, &in); err != nil {
			return mcpErrResult("參數解析失敗：" + err.Error())
		}
	}
	switch strings.ToLower(strings.TrimSpace(in.Op)) {
	case "evolve":
		oldSrc, _, err := mcpReadSingleSource(in.OldSource, in.OldPath)
		if err != nil {
			return mcpErrResult("old 來源錯誤：" + err.Error())
		}
		newSrc, _, err := mcpReadSingleSource(in.NewSource, in.NewPath)
		if err != nil {
			return mcpErrResult("new 來源錯誤：" + err.Error())
		}
		rep, err := EvolveMemory(oldSrc, newSrc, in.Unit, in.HumanAuthorized)
		if err != nil {
			return mcpErrResult("演化驗證失敗：" + err.Error())
		}
		return mcpJSONResult(rep)

	case "merge":
		srcAArg, pathAArg := in.ASource, in.APath
		if srcAArg == "" {
			srcAArg = in.SourceA
		}
		if pathAArg == "" {
			pathAArg = in.PathA
		}
		srcBArg, pathBArg := in.BSource, in.BPath
		if srcBArg == "" {
			srcBArg = in.SourceB
		}
		if pathBArg == "" {
			pathBArg = in.PathB
		}
		srcA, _, err := mcpReadSingleSource(srcAArg, pathAArg)
		if err != nil {
			return mcpErrResult("分支 A 來源錯誤：" + err.Error())
		}
		srcB, _, err := mcpReadSingleSource(srcBArg, pathBArg)
		if err != nil {
			return mcpErrResult("分支 B 來源錯誤：" + err.Error())
		}
		rep, err := MergeMemoriesSemilattice(srcA, srcB, in.Unit)
		if err != nil {
			return mcpErrResult("半格合併失敗：" + err.Error())
		}
		return mcpJSONResult(rep)

	case "query":
		src, sourceName, err := mcpReadSingleSource(in.Source, in.Path)
		if err != nil {
			return mcpErrResult(err.Error())
		}
		baseDir := ""
	if in.Path != "" {
		baseDir = filepath.Dir(in.Path)
	}
	res := Compile(src, CompileOptions{Z3: false, Strict: false, SourceName: sourceName, BaseDir: baseDir})
		if !res.Ok {
			return mcpJSONResult(mcpCheckReport(sourceName, res, false))
		}
		obs, err := mcpDecodeMap(in.Obs)
		if err != nil {
			return mcpErrResult("obs 解析失敗：" + err.Error())
		}
		idx := BuildMemoryIndex(res.Ast)
		matched := idx.QueryApplicable(obs)
		return mcpJSONResult(map[string]any{
			"ok":      true,
			"file":    sourceName,
			"matched": matched,
			"count":   len(matched),
		})

	case "synthesize":
		src, sourceName, err := mcpReadSingleSource(in.Source, in.Path)
		if err != nil {
			return mcpErrResult(err.Error())
		}
		baseDir := ""
	if in.Path != "" {
		baseDir = filepath.Dir(in.Path)
	}
	res := Compile(src, CompileOptions{Z3: false, Strict: false, SourceName: sourceName, BaseDir: baseDir})
		if !res.Ok {
			return mcpJSONResult(mcpCheckReport(sourceName, res, false))
		}
		rep, err := CompressAndSynthesize(res.Ast)
		if err != nil {
			return mcpErrResult("E-Graph 原語合成失敗：" + err.Error())
		}
		return mcpJSONResult(map[string]any{
			"ok":                 true,
			"file":               sourceName,
			"eclasses":           rep.EClasses,
			"enodes":             rep.ENodes,
			"rewrites_applied":   rep.RewritesApplied,
			"total_saved_tokens": rep.TotalSavedTokens,
			"primitives":         rep.Primitives,
		})

	case "world_lens":
		src, sourceName, err := mcpReadSingleSource(in.Source, in.Path)
		if err != nil {
			return mcpErrResult(err.Error())
		}
		res := Compile(src, CompileOptions{Z3: false, Strict: false, SourceName: sourceName})
		if !res.Ok {
			return mcpJSONResult(mcpCheckReport(sourceName, res, false))
		}
		w, ok := findWorldInAst(res.Ast, in.Unit)
		if !ok {
			return mcpErrResult("規格中找不到 (world ...) 單元")
		}
		return mcpCallResult{Content: []mcpTextContent{{Type: "text", Text: FormatWorldLens(w, strings.TrimSpace(in.Actor), mcpBoolDefault(in.Compact, true))}}}

	case "world_evolve":
		oldSrc, _, err := mcpReadSingleSource(in.OldSource, in.OldPath)
		if err != nil {
			return mcpErrResult("舊版 world 來源錯誤：" + err.Error())
		}
		newSrc, _, err := mcpReadSingleSource(in.NewSource, in.NewPath)
		if err != nil {
			return mcpErrResult("新版 world 來源錯誤：" + err.Error())
		}
		rep, err := EvolveWorld(oldSrc, newSrc, in.Unit, in.HumanAuthorized)
		if err != nil {
			return mcpErrResult("world 跨代演化檢查失敗：" + err.Error())
		}
		return mcpJSONResult(rep)

	case "world_audit_doc":
		src, sourceName, err := mcpReadSingleSource(in.Source, in.Path)
		if err != nil {
			return mcpErrResult(err.Error())
		}
		res := Compile(src, CompileOptions{Z3: false, Strict: false, SourceName: sourceName})
		if !res.Ok {
			return mcpJSONResult(mcpCheckReport(sourceName, res, false))
		}
		w, ok := findWorldInAst(res.Ast, in.Unit)
		if !ok {
			return mcpErrResult("規格中找不到 (world ...) 單元")
		}
		doc := in.DocContent
		if doc == "" && strings.TrimSpace(in.DocPath) != "" {
			b, rErr := os.ReadFile(strings.TrimSpace(in.DocPath))
			if rErr != nil {
				return mcpErrResult("讀取文稿失敗：" + rErr.Error())
			}
			doc = string(b)
		}
		return mcpJSONResult(AuditDocAgainstWorld(w, doc))

	default:
		return mcpErrResult("不支援的 alang_memory op：" + in.Op + "（僅支援 evolve | merge | query | synthesize | world_lens | world_evolve | world_audit_doc）")
	}
}

func mcpRunA2A(rawArgs json.RawMessage) mcpCallResult {
	var in struct {
		Op            string          `json:"op"`
		Source        string          `json:"source"`
		Path          string          `json:"path"`
		PeerSource    string          `json:"peer_source"`
		PeerPath      string          `json:"peer_path"`
		Unit          string          `json:"unit"`
		PeerUnit      string          `json:"peer_unit"`
		Known         json.RawMessage `json:"known"`
		RedactKnown   *bool           `json:"redact_known"`
		KeepKnown     *bool           `json:"keep_known"`
		Residual      json.RawMessage `json:"residual"`
		Objective     json.RawMessage `json:"objective"`
		Priority      json.RawMessage `json:"priority"`
		Priv          string          `json:"priv"`
		PrivKey       string          `json:"priv_key"`
		Principal     string          `json:"principal"`
		PrincipalKind string          `json:"principal_kind"`
		ID            string          `json:"id"`
		PrincipalID   string          `json:"principal_id"`
		Gates         json.RawMessage `json:"gates"`
		Fencing       uint64          `json:"fencing"`
		SpecHash      string          `json:"spec_hash"`
		TTLSec        int64           `json:"ttl_sec"`
	}
	if len(rawArgs) > 0 {
		if err := json.Unmarshal(rawArgs, &in); err != nil {
			return mcpErrResult("參數解析失敗：" + err.Error())
		}
	}
	op := strings.ReplaceAll(strings.ToLower(strings.TrimSpace(in.Op)), "-", "_")
	switch op {
	case "partial_eval":
		src, _, err := mcpReadSingleSource(in.Source, in.Path)
		if err != nil {
			return mcpErrResult(err.Error())
		}
		known, err := mcpDecodeMap(in.Known)
		if err != nil {
			return mcpErrResult("known 解析失敗：" + err.Error())
		}
		keepKnown := false
		if in.KeepKnown != nil && *in.KeepKnown {
			keepKnown = true
		}
		if in.RedactKnown != nil {
			keepKnown = !*in.RedactKnown
		}
		pkt, err := PartialEvalResidualWithOptions(src, in.Unit, known, PartialEvalOptions{KeepKnown: keepKnown})
		if err != nil {
			return mcpErrResult("部分求值失敗：" + err.Error())
		}
		return mcpJSONResult(pkt)

	case "solve":
		peerSrcArg, peerPathArg := in.PeerSource, in.PeerPath
		if peerSrcArg == "" {
			peerSrcArg = in.Source
		}
		if peerPathArg == "" {
			peerPathArg = in.Path
		}
		peerSrc, _, err := mcpReadSingleSource(peerSrcArg, peerPathArg)
		if err != nil {
			return mcpErrResult("peer 來源錯誤：" + err.Error())
		}
		resData, err := mcpUnwrapJSONString(in.Residual)
		if err != nil {
			return mcpErrResult("residual 參數錯誤：" + err.Error())
		}
		if len(resData) == 0 {
			return mcpErrResult("請提供 residual（ResidualPacket JSON 或檔案路徑）")
		}
		if resData[0] != '{' {
			fileBytes, rErr := os.ReadFile(string(resData))
			if rErr != nil {
				return mcpErrResult("無法讀取 residual 檔案：" + rErr.Error())
			}
			resData = fileBytes
		}
		var pkt ResidualPacket
		if err := mcpDecodeNumberJSON(resData, &pkt); err != nil {
			return mcpErrResult("residual JSON 解析失敗：" + err.Error())
		}
		obj, err := mcpDecodeStringMap(in.Objective)
		if err != nil {
			return mcpErrResult("objective 解析失敗：" + err.Error())
		}
		peerKnown, err := mcpDecodeMap(in.Known)
		if err != nil {
			return mcpErrResult("known 解析失敗：" + err.Error())
		}
		prio, err := mcpDecodeGates(in.Priority)
		if err != nil {
			return mcpErrResult("priority 解析失敗：" + err.Error())
		}
		unit := in.Unit
		if unit == "" {
			unit = in.PeerUnit
		}
		sol, err := SolveResidualA2AWithKnown(peerSrc, unit, peerKnown, pkt, obj, prio)
		if err != nil {
			return mcpErrResult("A2A 求解失敗：" + err.Error())
		}
		return mcpJSONResult(sol)

	case "keygen":
		pubHex, privHex, err := GenerateEd25519KeyPair()
		if err != nil {
			return mcpErrResult("金鑰產生失敗：" + err.Error())
		}
		return mcpJSONResult(map[string]any{
			"ok":       true,
			"pub_key":  pubHex,
			"priv_key": privHex,
		})

	case "sign_token":
		priv := in.Priv
		if priv == "" {
			priv = in.PrivKey
		}
		if strings.TrimSpace(priv) == "" {
			return mcpErrResult("sign_token 需要 priv（Ed25519 私鑰 hex）")
		}
		principal := in.Principal
		if principal == "" {
			principal = in.PrincipalKind
		}
		if principal != "human" && principal != "verifier" && principal != "agent" {
			return mcpErrResult("principal 必須為 human | verifier | agent")
		}
		pid := in.ID
		if pid == "" {
			pid = in.PrincipalID
		}
		gates, err := mcpDecodeGates(in.Gates)
		if err != nil {
			return mcpErrResult("gates 解析失敗：" + err.Error())
		}
		fencing := in.Fencing
		if fencing == 0 {
			fencing = 1
		}
		var expires int64
		if in.TTLSec > 0 {
			expires = time.Now().Add(time.Duration(in.TTLSec) * time.Second).UnixMicro()
		}
		tok := CapabilityToken{
			Version:          1,
			PrincipalKind:    principal,
			PrincipalID:      pid,
			AllowedGates:     gates,
			SpecHash:         in.SpecHash,
			FencingToken:     fencing,
			ExpiresUnixMicro: expires,
		}
		signed, err := SignCapabilityToken(tok, priv)
		if err != nil {
			return mcpErrResult("簽發 CapabilityToken 失敗：" + err.Error())
		}
		return mcpJSONResult(signed)

	default:
		return mcpErrResult("不支援的 alang_a2a op：" + in.Op + "（僅支援 partial_eval | solve | keygen | sign_token）")
	}
}

func mcpRunGrammar(rawArgs json.RawMessage) mcpCallResult {
	var in struct {
		Format string `json:"format"`
		Source string `json:"source"`
		Path   string `json:"path"`
	}
	if len(rawArgs) > 0 {
		if err := json.Unmarshal(rawArgs, &in); err != nil {
			return mcpErrResult("參數解析失敗：" + err.Error())
		}
	}
	format := strings.ToLower(strings.TrimSpace(in.Format))
	if format == "" {
		format = "gbnf"
	}

	var astPtr *ProgramAst
	if in.Source != "" || in.Path != "" {
		src, sourceName, err := mcpReadSingleSource(in.Source, in.Path)
		if err != nil {
			return mcpErrResult(err.Error())
		}
		baseDir := ""
		if in.Path != "" {
			baseDir = filepath.Dir(in.Path)
		}
		res := Compile(src, CompileOptions{Z3: false, Strict: false, SourceName: sourceName, BaseDir: baseDir})
		if !res.Ok {
			return mcpJSONResult(mcpCheckReport(sourceName, res, false))
		}
		astCopy := res.Ast
		astPtr = &astCopy
	}

	grammar, err := ExportConstrainedGrammar(format, astPtr)
	if err != nil {
		return mcpErrResult(err.Error())
	}
	return mcpJSONResult(map[string]any{
		"ok":          true,
		"format":      format,
		"specialized": astPtr != nil,
		"grammar":     grammar,
	})
}

func mcpRunComplete(rawArgs json.RawMessage) mcpCallResult {
	var in struct {
		Prefix string `json:"prefix"`
	}
	if len(rawArgs) > 0 {
		if err := json.Unmarshal(rawArgs, &in); err != nil {
			return mcpErrResult("參數解析失敗：" + err.Error())
		}
	}
	pv := ValidateAndCompleteALIRPrefix(in.Prefix)
	return mcpJSONResult(pv)
}

func mcpParseProofCerts(raw json.RawMessage) ([]ProofCertificate, error) {
	data, err := mcpUnwrapJSONString(raw)
	if err != nil {
		return nil, err
	}
	if len(data) == 0 {
		return nil, errors.New("請提供 cert_json（ProofCertificate JSON 陣列、物件或檔案路徑）")
	}
	if data[0] != '[' && data[0] != '{' {
		fileBytes, rErr := os.ReadFile(string(data))
		if rErr != nil {
			return nil, fmt.Errorf("無法讀取憑證檔案：%w", rErr)
		}
		data = bytes.TrimSpace(fileBytes)
	}
	if len(data) == 0 {
		return nil, errors.New("憑證內容為空")
	}
	if data[0] == '[' {
		var list []ProofCertificate
		if err := mcpDecodeNumberJSON(data, &list); err != nil {
			return nil, err
		}
		return list, nil
	}
	var wrapper struct {
		Certificates []ProofCertificate `json:"certificates"`
	}
	if err := mcpDecodeNumberJSON(data, &wrapper); err == nil && len(wrapper.Certificates) > 0 {
		return wrapper.Certificates, nil
	}
	var single ProofCertificate
	if err := mcpDecodeNumberJSON(data, &single); err != nil {
		return nil, err
	}
	if single.Unit == "" && single.ModuleHash == "" {
		return nil, errors.New("無效的 ProofCertificate JSON")
	}
	return []ProofCertificate{single}, nil
}

func mcpRunCert(rawArgs json.RawMessage) mcpCallResult {
	var in struct {
		Op               string          `json:"op"`
		Source           string          `json:"source"`
		Path             string          `json:"path"`
		PrivHex          string          `json:"priv_hex"`
		Priv             string          `json:"priv"`
		CertJSON         json.RawMessage `json:"cert_json"`
		Cert             json.RawMessage `json:"cert"`
		RequireSignature bool            `json:"require_signature"`
		TrustedPubKeys   []string        `json:"trusted_pub_keys"`
	}
	if len(rawArgs) > 0 {
		if err := json.Unmarshal(rawArgs, &in); err != nil {
			return mcpErrResult("參數解析失敗：" + err.Error())
		}
	}
	op := strings.ToLower(strings.TrimSpace(in.Op))
	src, sourceName, err := mcpReadSingleSource(in.Source, in.Path)
	if err != nil {
		return mcpErrResult(err.Error())
	}
	baseDir := ""
	if in.Path != "" {
		baseDir = filepath.Dir(in.Path)
	}

	switch op {
	case "issue":
		res := Compile(src, CompileOptions{Z3: true, Strict: false, SourceName: sourceName, BaseDir: baseDir})
		if !res.Ok {
			return mcpJSONResult(mcpCheckReport(sourceName, res, true))
		}
		priv := in.PrivHex
		if priv == "" {
			priv = in.Priv
		}
		certs, err := IssueProofCertificates(res.Ast, res.Proofs, priv)
		if err != nil {
			return mcpErrResult("簽發 ProofCertificate 失敗：" + err.Error())
		}
		return mcpJSONResult(map[string]any{
			"ok":           true,
			"file":         sourceName,
			"count":        len(certs),
			"certificates": certs,
		})

	case "verify":
		res := Compile(src, CompileOptions{Z3: false, Strict: false, SourceName: sourceName, BaseDir: baseDir})
		if !res.Ok {
			return mcpJSONResult(mcpCheckReport(sourceName, res, false))
		}
		certRaw := in.CertJSON
		if len(bytes.TrimSpace(certRaw)) == 0 {
			certRaw = in.Cert
		}
		certs, err := mcpParseProofCerts(certRaw)
		if err != nil {
			return mcpErrResult("cert_json 解析失敗：" + err.Error())
		}
		verifyOpts := ProofCertVerifyOptions{
			RequireSignature:      in.RequireSignature,
			TrustedPubKeys:        in.TrustedPubKeys,
			RequireStrictComplete: in.RequireSignature || len(in.TrustedPubKeys) > 0,
		}
		allOk := len(certs) > 0
		results := make([]map[string]any, 0, len(certs))
		for _, c := range certs {
			item := map[string]any{
				"unit":          c.Unit,
				"kind":          c.Kind,
				"farkas_proofs": len(c.FarkasProofs),
				"ok":            true,
			}
			if vErr := VerifyProofCertificateWithOptions(c, res.Ast, verifyOpts); vErr != nil {
				allOk = false
				item["ok"] = false
				item["error"] = vErr.Error()
			}
			results = append(results, item)
		}
		return mcpJSONResult(map[string]any{
			"ok":       allOk,
			"file":     sourceName,
			"verified": len(certs),
			"results":  results,
		})

	default:
		return mcpErrResult("不支援的 alang_cert op：" + in.Op + "（僅支援 issue | verify）")
	}
}

func mcpRunCAS(rawArgs json.RawMessage) mcpCallResult {
	var in struct {
		Op              string          `json:"op"`
		StoreDir        string          `json:"store_dir"`
		Compact         bool            `json:"compact"`
		Unit            string          `json:"unit"`
		Diff            bool            `json:"diff"`
		Source          string          `json:"source"`
		Path            string          `json:"path"`
		HumanAuthorized bool            `json:"human_authorized"`
		CapToken        json.RawMessage `json:"cap_token"`
		PubHex          string          `json:"pub_hex"`
		Author          string          `json:"author"`
		PrivHex         string          `json:"priv_hex"`
		Index           *int            `json:"index"`
		ProofJSON       json.RawMessage `json:"proof_json"`
		Proof           json.RawMessage `json:"proof"`
	}
	if len(rawArgs) > 0 {
		if err := json.Unmarshal(rawArgs, &in); err != nil {
			return mcpErrResult("參數解析失敗：" + err.Error())
		}
	}
	op := strings.ReplaceAll(strings.ToLower(strings.TrimSpace(in.Op)), "-", "_")

	storeDir := strings.TrimSpace(in.StoreDir)
	if storeDir == "" {
		storeDir = ".alang-cas"
	}

	switch op {
	case "status":
		store, err := OpenCASStore(storeDir)
		if err != nil {
			return mcpErrResult("開啟 CAS 儲存庫失敗：" + err.Error())
		}
		if in.Compact {
			txt, err := store.CompactStatus()
			if err != nil {
				return mcpErrResult("讀取 CAS 極簡狀態失敗：" + err.Error())
			}
			return mcpCallResult{Content: []mcpTextContent{{Type: "text", Text: txt}}}
		}
		st, err := store.Status()
		if err != nil {
			return mcpErrResult("讀取 CAS 狀態失敗：" + err.Error())
		}
		return mcpJSONResult(st)

	case "init_trust":
		if strings.TrimSpace(in.PubHex) == "" {
			return mcpErrResult("cas init_trust 需要 pub_hex（64-hex Ed25519 公鑰）")
		}
		store, err := OpenCASStore(storeDir)
		if err != nil {
			return mcpErrResult("開啟 CAS 儲存庫失敗：" + err.Error())
		}
		if err := store.InitHumanTrust(in.PubHex); err != nil {
			return mcpErrResult("釘選人類公鑰失敗：" + err.Error())
		}
		return mcpJSONResult(map[string]any{"ok": true, "store_dir": filepath.ToSlash(storeDir), "pinned_human_pub": strings.ToLower(strings.TrimSpace(in.PubHex))})

	case "history":
		store, err := OpenCASStore(storeDir)
		if err != nil {
			return mcpErrResult("開啟 CAS 儲存庫失敗：" + err.Error())
		}
		rep, err := store.HistoryDiff(strings.TrimSpace(in.Unit))
		if err != nil {
			return mcpErrResult("讀取 CAS 變更歷程失敗：" + err.Error())
		}
		if in.Compact {
			return mcpCallResult{Content: []mcpTextContent{{Type: "text", Text: FormatHistoryCompact(rep)}}}
		}
		return mcpJSONResult(rep)

	case "commit":
		src, _, err := mcpReadSingleSource(in.Source, in.Path)
		if err != nil {
			return mcpErrResult(err.Error())
		}
		store, err := OpenCASStore(storeDir)
		if err != nil {
			return mcpErrResult("開啟 CAS 儲存庫失敗：" + err.Error())
		}
		var capTok *CapabilityToken
		if len(bytes.TrimSpace(in.CapToken)) > 0 && !bytes.Equal(bytes.TrimSpace(in.CapToken), []byte("null")) {
			tb, err := mcpUnwrapJSONString(in.CapToken)
			if err != nil {
				return mcpErrResult("cap_token 解析失敗：" + err.Error())
			}
			var parsed CapabilityToken
			if err := json.Unmarshal(tb, &parsed); err != nil {
				return mcpErrResult("cap_token JSON 格式錯誤：" + err.Error())
			}
			capTok = &parsed
		}
		baseDir := ""
		if in.Path != "" {
			baseDir = filepath.Dir(in.Path)
		}
		receipt, err := store.CommitModuleWithAuth(src, baseDir, in.HumanAuthorized, capTok, in.Author, in.PrivHex)
		if err != nil {
			return mcpErrResult("CAS 提交失敗：" + err.Error())
		}
		return mcpJSONResult(receipt)

	case "audit":
		store, err := OpenCASStore(storeDir)
		if err != nil {
			return mcpErrResult("開啟 CAS 儲存庫失敗：" + err.Error())
		}
		if in.Diff {
			rep, err := store.HistoryDiff(strings.TrimSpace(in.Unit))
			if err != nil {
				return mcpErrResult("產生差異稽核失敗：" + err.Error())
			}
			if in.Compact {
				return mcpCallResult{Content: []mcpTextContent{{Type: "text", Text: FormatHistoryCompact(rep)}}}
			}
			return mcpJSONResult(rep)
		}
		if in.Index != nil {
			proof, err := store.GenerateInclusionProof(*in.Index)
			if err != nil {
				return mcpErrResult("產生 Merkle 包含證明失敗：" + err.Error())
			}
			return mcpJSONResult(map[string]any{
				"ok":              true,
				"merkle_root":     proof.RootHash,
				"tree_size":       proof.TreeSize,
				"inclusion_proof": proof,
			})
		}
		leaves := store.ListAuditLeaves()
		return mcpJSONResult(map[string]any{
			"ok":          true,
			"merkle_root": store.ComputeMerkleRoot(),
			"tree_size":   len(leaves),
			"leaves":      leaves,
		})

	case "verify_proof":
		proofRaw := in.ProofJSON
		if len(bytes.TrimSpace(proofRaw)) == 0 {
			proofRaw = in.Proof
		}
		data, err := mcpUnwrapJSONString(proofRaw)
		if err != nil {
			return mcpErrResult("proof_json 解析失敗：" + err.Error())
		}
		if len(data) == 0 {
			return mcpErrResult("cas verify_proof 需要 proof_json")
		}
		if data[0] != '{' {
			fileBytes, rErr := os.ReadFile(string(data))
			if rErr != nil {
				return mcpErrResult("無法讀取 proof 檔案：" + rErr.Error())
			}
			data = bytes.TrimSpace(fileBytes)
		}
		var proof MerkleInclusionProof
		var wrapper struct {
			InclusionProof *MerkleInclusionProof `json:"inclusion_proof"`
		}
		if err := json.Unmarshal(data, &wrapper); err == nil && wrapper.InclusionProof != nil {
			proof = *wrapper.InclusionProof
		} else if err := json.Unmarshal(data, &proof); err != nil {
			return mcpErrResult("proof_json 格式錯誤：" + err.Error())
		}
		valid := VerifyMerkleInclusion(proof)
		return mcpJSONResult(map[string]any{
			"ok":         valid,
			"leaf_index": proof.LeafIndex,
			"tree_size":  proof.TreeSize,
			"root_hash":  proof.RootHash,
		})

	default:
		return mcpErrResult("不支援的 alang_cas op：" + in.Op + "（僅支援 status | commit | audit | verify_proof）")
	}
}

func mcpDecodeAny(raw json.RawMessage) (any, bool, error) {
	data, err := mcpUnwrapJSONString(raw)
	if err != nil {
		return nil, false, err
	}
	if len(data) == 0 {
		return nil, false, nil
	}
	var val any
	if err := mcpDecodeNumberJSON(data, &val); err != nil {
		return nil, false, err
	}
	return val, true, nil
}

func mcpBusFormatResponse(statusCode int, respBytes []byte) mcpCallResult {
	trimmed := bytes.TrimSpace(respBytes)
	if len(trimmed) > 0 && (trimmed[0] == '{' || trimmed[0] == '[') {
		var parsed any
		if err := mcpDecodeNumberJSON(trimmed, &parsed); err == nil {
			if m, ok := parsed.(map[string]any); ok && statusCode >= 400 {
				if _, hasOk := m["ok"]; !hasOk {
					m["ok"] = false
				}
				m["http_status"] = statusCode
				return mcpJSONResult(m)
			}
			return mcpJSONResult(parsed)
		}
	}
	if statusCode >= 400 {
		return mcpErrResult(fmt.Sprintf("A2A Bus 回傳 HTTP %d：%s", statusCode, string(trimmed)))
	}
	return mcpJSONResult(map[string]any{
		"ok":          true,
		"http_status": statusCode,
		"body":        string(trimmed),
	})
}

func mcpBusDispatch(server, storeDir, method, pathAndQuery string, reqBody any, waitMs int, timeout time.Duration) mcpCallResult {
	if server == "" {
		status, raw, err := ExecuteLocalBus(storeDir, method, pathAndQuery, reqBody, waitMs)
		if err != nil {
			return mcpErrResult("執行本地 Serverless A2A Bus 失敗：" + err.Error())
		}
		return mcpBusFormatResponse(status, raw)
	}
	return mcpBusHTTP(method, server+pathAndQuery, reqBody, timeout)
}

func mcpBusHTTP(method, fullURL string, reqBody any, timeout time.Duration) mcpCallResult {
	var bodyReader io.Reader
	if reqBody != nil {
		var buf bytes.Buffer
		enc := json.NewEncoder(&buf)
		enc.SetEscapeHTML(false)
		if err := enc.Encode(reqBody); err != nil {
			return mcpErrResult("序列化請求失敗：" + err.Error())
		}
		bodyReader = &buf
	}
	req, err := http.NewRequest(method, fullURL, bodyReader)
	if err != nil {
		return mcpErrResult("建立 HTTP 請求失敗：" + err.Error())
	}
	if reqBody != nil {
		req.Header.Set("Content-Type", "application/json")
	}
	req.Header.Set("Accept", "application/json")
	client := &http.Client{Timeout: timeout}
	resp, err := client.Do(req)
	if err != nil {
		return mcpErrResult("呼叫 A2A Bus 失敗：" + err.Error())
	}
	defer resp.Body.Close()
	respBytes, err := io.ReadAll(io.LimitReader(resp.Body, 32*1024*1024))
	if err != nil {
		return mcpErrResult("讀取 A2A Bus 回應失敗：" + err.Error())
	}
	return mcpBusFormatResponse(resp.StatusCode, respBytes)
}

func mcpRunBus(rawArgs json.RawMessage) mcpCallResult {
	var in struct {
		Op                string          `json:"op"`
		Server            string          `json:"server"`
		StoreDir          string          `json:"store_dir"`
		SessionID         string          `json:"session_id"`
		File              string          `json:"file"`
		Path              string          `json:"path"`
		Source            string          `json:"source"`
		BaseDir           string          `json:"base_dir"`
		ProtocolName      string          `json:"protocol_name"`
		RequireSignedAL2A bool            `json:"require_signed_al2a"`
		RolePubKeys       json.RawMessage `json:"role_pub_keys"`
		Role              string          `json:"role"`
		PubKeyHex         string          `json:"pub_key_hex"`
		PrivKeyHex        string          `json:"priv_key_hex"`
		StepID            string          `json:"step_id"`
		Branch            string          `json:"branch"`
		Performative      string          `json:"performative"`
		Payload           json.RawMessage `json:"payload"`
		Residual          json.RawMessage `json:"residual"`
		RedactKnown       *bool           `json:"redact_known"`
		KeepKnown         *bool           `json:"keep_known"`
		FarkasProof       json.RawMessage `json:"farkas_proof"`
		RuleInputs        json.RawMessage `json:"rule_inputs"`
		FencingToken      uint64          `json:"fencing_token"`
		ProtocolHash      string          `json:"protocol_hash"`
		Kind              *uint16         `json:"kind"`
		SinceSeq          int             `json:"since_seq"`
		WaitMs            int             `json:"wait_ms"`
	}
	if len(rawArgs) > 0 {
		if err := json.Unmarshal(rawArgs, &in); err != nil {
			return mcpErrResult("參數解析失敗：" + err.Error())
		}
	}

	server := strings.TrimRight(strings.TrimSpace(in.Server), "/")
	storeDir := strings.TrimSpace(in.StoreDir)
	if server == "" && storeDir == "" {
		storeDir = ".alang-cas"
	}
	op := strings.ToLower(strings.TrimSpace(in.Op))

	switch op {
	case "open":
		filePath := strings.TrimSpace(in.File)
		if filePath == "" {
			filePath = strings.TrimSpace(in.Path)
		}
		src := in.Source
		baseDir := strings.TrimSpace(in.BaseDir)
		if strings.TrimSpace(src) == "" {
			if filePath == "" {
				return mcpErrResult("bus open 需要 source 或 file")
			}
			loaded, err := mcpReadSpecFile(filePath)
			if err != nil {
				return mcpErrResult(err.Error())
			}
			src = loaded
			if baseDir == "" {
				absPath, err := filepath.Abs(filePath)
				if err != nil {
					absPath = filePath
				}
				baseDir = filepath.Dir(absPath)
			}
		}
		rolePubKeys, err := mcpDecodeStringMap(in.RolePubKeys)
		if err != nil {
			return mcpErrResult("role_pub_keys 解析失敗：" + err.Error())
		}
		reqBody := map[string]any{
			"source":              src,
			"base_dir":            baseDir,
			"protocol_name":       strings.TrimSpace(in.ProtocolName),
			"require_signed_al2a": in.RequireSignedAL2A,
		}
		if len(rolePubKeys) > 0 {
			reqBody["role_pub_keys"] = rolePubKeys
		}
		return mcpBusDispatch(server, storeDir, http.MethodPost, "/v1/a2a/session/open", reqBody, 0, 30*time.Second)

	case "join":
		sessID := strings.TrimSpace(in.SessionID)
		role := strings.TrimSpace(in.Role)
		pubHex := strings.TrimSpace(in.PubKeyHex)
		if sessID == "" || role == "" || pubHex == "" {
			return mcpErrResult("bus join 需要 session_id、role 與 pub_key_hex")
		}
		reqBody := map[string]any{
			"session_id":  sessID,
			"role":        role,
			"pub_key_hex": pubHex,
		}
		return mcpBusDispatch(server, storeDir, http.MethodPost, "/v1/a2a/session/join", reqBody, 0, 30*time.Second)

	case "send":
		sessID := strings.TrimSpace(in.SessionID)
		role := strings.TrimSpace(in.Role)
		if sessID == "" || role == "" {
			return mcpErrResult("bus send 需要 session_id 與 role")
		}
		payloadVal, hasPayload, err := mcpDecodeAny(in.Payload)
		if err != nil {
			return mcpErrResult("payload 解析失敗：" + err.Error())
		}
		residualVal, hasResidual, err := mcpDecodeAny(in.Residual)
		if err != nil {
			return mcpErrResult("residual 解析失敗：" + err.Error())
		}
		keepKnown := false
		if in.KeepKnown != nil && *in.KeepKnown {
			keepKnown = true
		}
		if in.RedactKnown != nil {
			keepKnown = !*in.RedactKnown
		}
		if hasResidual && !keepKnown {
			residualVal = SanitizeResidualKnownAny(residualVal)
		}
		farkasVal, hasFarkas, err := mcpDecodeAny(in.FarkasProof)
		if err != nil {
			return mcpErrResult("farkas_proof 解析失敗：" + err.Error())
		}
		ruleInputsVal, hasRuleInputs, err := mcpDecodeAny(in.RuleInputs)
		if err != nil {
			return mcpErrResult("rule_inputs 解析失敗：" + err.Error())
		}

		reqBody := map[string]any{
			"session_id": sessID,
			"role":       role,
		}
		if s := strings.TrimSpace(in.StepID); s != "" {
			reqBody["step_id"] = s
		}
		if b := strings.TrimSpace(in.Branch); b != "" {
			reqBody["branch"] = b
		}
		perf := strings.TrimSpace(in.Performative)
		if perf != "" {
			reqBody["performative"] = perf
		}
		if hasPayload {
			reqBody["payload"] = payloadVal
		}
		if hasResidual {
			reqBody["residual"] = residualVal
		}
		if hasFarkas {
			reqBody["farkas_proof"] = farkasVal
		}
		if hasRuleInputs {
			reqBody["rule_inputs"] = ruleInputsVal
		}

		privHex := strings.TrimSpace(in.PrivKeyHex)
		if privHex != "" {
			privBytes, err := hex.DecodeString(privHex)
			if err != nil || len(privBytes) != ed25519.PrivateKeySize {
				return mcpErrResult("priv_key_hex 必須為 128-hex (64-byte) Ed25519 私鑰")
			}
			fencing := in.FencingToken
			if fencing == 0 {
				fencing = 1
			}
			var protoHash [32]byte
			if ph := strings.TrimSpace(in.ProtocolHash); ph != "" {
				hb, err := hex.DecodeString(ph)
				if err != nil || len(hb) != 32 {
					return mcpErrResult("protocol_hash 必須為 64-hex (32-byte) SHA-256")
				}
				copy(protoHash[:], hb)
			}
			kind := uint16(0)
			if hasResidual {
				kind = 1
			}
			if in.Kind != nil {
				if *in.Kind > 3 {
					return mcpErrResult("kind 必須為 0..3")
				}
				kind = *in.Kind
			}
			bundle := map[string]any{
				"_al2a_bundle":         true,
				"payload_kind":         kind,
				"timestamp_unix_micro": uint64(time.Now().UnixMicro()),
			}
			if hasPayload {
				bundle["payload"] = payloadVal
			}
			if hasResidual {
				bundle["residual"] = residualVal
			}
			if hasFarkas {
				bundle["farkas_proof"] = farkasVal
			}
			if hasRuleInputs {
				bundle["rule_inputs"] = ruleInputsVal
			}
			if perf != "" {
				bundle["performative"] = perf
			}
			var bundleBuf bytes.Buffer
			bEnc := json.NewEncoder(&bundleBuf)
			bEnc.SetEscapeHTML(false)
			if err := bEnc.Encode(bundle); err != nil {
				return mcpErrResult("序列化 AL2A bundle 失敗：" + err.Error())
			}
			env := A2AEnvelope{
				FencingToken: fencing,
				ProtocolHash: protoHash,
				StateID:      kind,
				Payload:      bytes.TrimSpace(bundleBuf.Bytes()),
			}
			wire, err := EncodeA2AEnvelope(env, ed25519.PrivateKey(privBytes))
			if err != nil {
				return mcpErrResult("簽署 AL2A 信封失敗：" + err.Error())
			}
			reqBody["al2a_wire_base64"] = base64.StdEncoding.EncodeToString(wire)
		}

		return mcpBusDispatch(server, storeDir, http.MethodPost, "/v1/a2a/session/step", reqBody, 0, 45*time.Second)

	case "inbox":
		sessID := strings.TrimSpace(in.SessionID)
		if sessID == "" {
			return mcpErrResult("bus inbox 需要 session_id")
		}
		q := url.Values{}
		q.Set("session_id", sessID)
		if role := strings.TrimSpace(in.Role); role != "" {
			q.Set("role", role)
		}
		if in.SinceSeq > 0 {
			q.Set("since_seq", strconv.Itoa(in.SinceSeq))
		}
		timeout := 45 * time.Second
		if in.WaitMs > 0 {
			q.Set("wait_ms", strconv.Itoa(in.WaitMs))
			t := time.Duration(in.WaitMs)*time.Millisecond + 15*time.Second
			if t > timeout {
				timeout = t
			}
		}
		return mcpBusDispatch(server, storeDir, http.MethodGet, "/v1/a2a/session/inbox?"+q.Encode(), nil, in.WaitMs, timeout)

	case "transcript":
		sessID := strings.TrimSpace(in.SessionID)
		if sessID == "" {
			return mcpErrResult("bus transcript 需要 session_id")
		}
		q := url.Values{}
		q.Set("session_id", sessID)
		return mcpBusDispatch(server, storeDir, http.MethodGet, "/v1/a2a/session/transcript?"+q.Encode(), nil, 0, 30*time.Second)

	default:
		return mcpErrResult("不支援的 alang_bus op：" + in.Op + "（僅支援 open | join | send | inbox | transcript）")
	}
}

// ServeMCP 在 stdin/stdout 執行零外部依賴的標準 MCP stdio JSON-RPC 2.0 Server。
func ServeMCP(in io.Reader, out io.Writer, version string) error {
	if version == "" {
		version = "2.3.1"
	}
	reader := bufio.NewReader(in)
	for {
		line, err := reader.ReadString('\n')
		if err != nil && !errors.Is(err, io.EOF) {
			return err
		}
		trimmed := strings.TrimSpace(line)
		if trimmed != "" {
			if err := handleMCPMessage(trimmed, out, version); err != nil {
				return err
			}
		}
		if errors.Is(err, io.EOF) {
			return nil
		}
	}
}

func handleMCPMessage(raw string, out io.Writer, version string) error {
	var req rpcRequest
	if err := json.Unmarshal([]byte(raw), &req); err != nil {
		return mcpWriteLine(out, rpcResponse{
			JSONRPC: "2.0",
			ID:      json.RawMessage("null"),
			Error:   &rpcError{Code: -32700, Message: "JSON parse error: " + err.Error()},
		})
	}

	// JSON-RPC notifications（沒有 id）不得回傳任何訊息
	if len(req.ID) == 0 {
		return nil
	}

	switch req.Method {
	case "initialize":
		var p struct {
			ProtocolVersion string `json:"protocolVersion"`
		}
		_ = json.Unmarshal(req.Params, &p)
		pv := p.ProtocolVersion
		if pv == "" {
			pv = "2024-11-05"
		}
		return mcpWriteLine(out, rpcResponse{
			JSONRPC: "2.0",
			ID:      req.ID,
			Result: map[string]any{
				"protocolVersion": pv,
				"capabilities": map[string]any{
					"tools": map[string]any{},
				},
				"serverInfo": map[string]any{
					"name":    "alang",
					"version": version,
				},
			},
		})

	case "ping":
		return mcpWriteLine(out, rpcResponse{
			JSONRPC: "2.0",
			ID:      req.ID,
			Result:  map[string]any{},
		})

	case "tools/list":
		return mcpWriteLine(out, rpcResponse{
			JSONRPC: "2.0",
			ID:      req.ID,
			Result: map[string]any{
				"tools": mcpToolDefs(),
			},
		})

	case "tools/call":
		var call struct {
			Name      string          `json:"name"`
			Arguments json.RawMessage `json:"arguments"`
		}
		if err := json.Unmarshal(req.Params, &call); err != nil {
			return mcpWriteLine(out, rpcResponse{
				JSONRPC: "2.0",
				ID:      req.ID,
				Error:   &rpcError{Code: -32602, Message: "Invalid tools/call params: " + err.Error()},
			})
		}
		var result mcpCallResult
		switch call.Name {
		case "alang_guide":
			var gIn struct {
				Topic string `json:"topic"`
			}
			if len(call.Arguments) > 0 {
				_ = json.Unmarshal(call.Arguments, &gIn)
			}
			result = mcpCallResult{Content: []mcpTextContent{{Type: "text", Text: AlangGuideTopic(gIn.Topic)}}}
		case "alang_check":
			result = mcpRunCheck(call.Arguments)
		case "alang_build":
			result = mcpRunBuild(call.Arguments)
		case "alang_explain":
			result = mcpRunExplain(call.Arguments)
		case "alang_ir":
			result = mcpRunIR(call.Arguments)
		case "alang_run":
			result = mcpRunVM(call.Arguments)
		case "alang_memory":
			result = mcpRunMemory(call.Arguments)
		case "alang_a2a":
			result = mcpRunA2A(call.Arguments)
		case "alang_grammar":
			result = mcpRunGrammar(call.Arguments)
		case "alang_complete":
			result = mcpRunComplete(call.Arguments)
		case "alang_cert":
			result = mcpRunCert(call.Arguments)
		case "alang_cas":
			result = mcpRunCAS(call.Arguments)
		case "alang_bus":
			result = mcpRunBus(call.Arguments)
		default:
			return mcpWriteLine(out, rpcResponse{
				JSONRPC: "2.0",
				ID:      req.ID,
				Error:   &rpcError{Code: -32601, Message: "Unknown tool: " + call.Name},
			})
		}
		return mcpWriteLine(out, rpcResponse{
			JSONRPC: "2.0",
			ID:      req.ID,
			Result:  result,
		})

	default:
		return mcpWriteLine(out, rpcResponse{
			JSONRPC: "2.0",
			ID:      req.ID,
			Error:   &rpcError{Code: -32601, Message: "Method not found: " + req.Method},
		})
	}
}
