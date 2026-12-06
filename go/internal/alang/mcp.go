package alang

import (
	"bufio"
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"math"
	"os"
	"path/filepath"
	"sort"
	"strings"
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

const alangGuideSummary = `# A-Lang 快速指南（alang v0.6.1）

## 觸發邊界
- **優先使用**：業務檢核規則（報價／折扣／權限／日期／金額）、ETL 資料轉換、計價／稅額固定小數運算、多步驟流程與高風險副作用閘門（寫庫、覆寫檔案、發信、人工核准）。
- **不要使用**：UI 排版樣式、純 CRUD 樣板、資料庫 Schema 或一次性腳本。

## 語法鐵則
1. 只有 S-expression 括號、原子、"字串"、整數、與宣告好小數位數的定點小數 (decimal min max scale)。沒有 quote、巨集、全域變數。
2. 嚴格型別隔離：int / (decimal min max scale) / (str min max) / bool / date / (enum "a" "b") 禁止隱式轉換，int/str/decimal 必寫範圍。
3. 強局部隔離：rule/transform 只能讀自己的 (inputs ...)；flow 的 states/gates/budget/effects 須在自己區塊內宣告。

## 常用形式與運算子
- 頂層：(module "名")、(type 名 型別)、(rule ...)、(transform ...)、(flow ...)。
- 運算子：= != < <= > >= + - len trim upper lower if and or not implies (date "YYYY-MM-DD") date_diff in min max abs。
- flow 進階：(budget <名> N) + (uses_budget <名>) 共用退回上限；(clears_gates ...)/(clears_rules ...) 退回時清除舊憑證並由圖論證明無繞過。

## 建議閉環
1. 呼叫 alang_check（預設 z3=true, strict=true）驗證規格，失敗則依 diagnostics[].counterexample 與 fix_hint 修正。
2. 通過後呼叫 alang_build 產出零依賴 ts / py / go 程式碼，並可用 alang_explain 產生人類可讀 Markdown 驗收單。`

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

func mcpHasSpecExt(name string) bool {
	return strings.HasSuffix(name, ".alang") || strings.HasSuffix(name, ".al")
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
		if filePath != "" {
			name = filepath.Base(filePath)
		}
		return source, name, nil
	}
	if filePath == "" {
		return "", "", errors.New("請提供 source（規格內容）或 path（.alang 檔案路徑）")
	}
	info, err := os.Stat(filePath)
	if err != nil {
		return "", "", fmt.Errorf("無法讀取檔案 %s：%w", filePath, err)
	}
	if info.IsDir() {
		return "", "", fmt.Errorf("%s 是資料夾，此工具僅接受單檔 path 或 source", filePath)
	}
	b, err := os.ReadFile(filePath)
	if err != nil {
		return "", "", fmt.Errorf("讀取檔案 %s 失敗：%w", filePath, err)
	}
	return string(b), filepath.Base(filePath), nil
}

func mcpToolDefs() []mcpToolDef {
	return []mcpToolDef{
		{
			Name:        "alang_guide",
			Description: "取得 A-Lang（alang）語法速查、觸發邊界與閉環工作流說明，不需參數。",
			InputSchema: map[string]any{
				"type":       "object",
				"properties": map[string]any{},
			},
		},
		{
			Name:        "alang_check",
			Description: "驗證 .alang 規格（語法、型別隔離、Z3 數學證明與 flow 圖論安全檢查），失敗時回傳結構化診斷、反例與 fix_hint。",
			InputSchema: map[string]any{
				"type": "object",
				"properties": map[string]any{
					"source": map[string]any{"type": "string", "description": "直接傳入 .alang 規格原始碼（與 path 擇一）"},
					"path":   map[string]any{"type": "string", "description": ".alang 檔案或資料夾路徑（與 source 擇一）"},
					"z3":     map[string]any{"type": "boolean", "description": "是否啟用 Z3 形式化證明（預設 true）"},
					"strict": map[string]any{"type": "boolean", "description": "是否將 warning 視為失敗（預設 true）"},
				},
			},
		},
		{
			Name:        "alang_build",
			Description: "驗證 .alang 規格並轉譯為零依賴 TypeScript、Python 3.12 或 Go 程式碼，選配自動測試與寫檔。",
			InputSchema: map[string]any{
				"type": "object",
				"properties": map[string]any{
					"source":     map[string]any{"type": "string", "description": "直接傳入 .alang 規格原始碼（與 path 擇一）"},
					"path":       map[string]any{"type": "string", "description": "單一 .alang 檔案路徑（與 source 擇一）"},
					"target":     map[string]any{"type": "string", "enum": []string{"ts", "py", "go"}, "description": "目標語言（預設 ts）"},
					"z3":         map[string]any{"type": "boolean", "description": "是否啟用 Z3 驗證（預設 true）"},
					"strict":     map[string]any{"type": "boolean", "description": "是否啟用嚴格模式（預設 true）"},
					"emit_tests": map[string]any{"type": "boolean", "description": "是否一併生成自動化測試（目前僅支援 target=ts，預設 false）"},
					"out_path":   map[string]any{"type": "string", "description": "選填：將產出程式碼寫入指定檔案路徑"},
					"go_package": map[string]any{"type": "string", "description": "選填：target=go 時的 Go package 名稱"},
				},
			},
		},
		{
			Name:        "alang_explain",
			Description: "從通過驗證的 .alang 規格與 Z3 證明產出給非工程師看的 Markdown 驗收說明書（含實例對照表、安全鐵律與 Mermaid 狀態圖）。",
			InputSchema: map[string]any{
				"type": "object",
				"properties": map[string]any{
					"source":   map[string]any{"type": "string", "description": "直接傳入 .alang 規格原始碼（與 path 擇一）"},
					"path":     map[string]any{"type": "string", "description": "單一 .alang 檔案路徑（與 source 擇一）"},
					"z3":       map[string]any{"type": "boolean", "description": "是否包含 Z3 實例驗收表（預設 true）"},
					"strict":   map[string]any{"type": "boolean", "description": "是否啟用嚴格模式（預設 true）"},
					"out_path": map[string]any{"type": "string", "description": "選填：將產出 Markdown 寫入指定檔案路徑"},
				},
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
			return mcpCallResult{IsError: true, Content: []mcpTextContent{{Type: "text", Text: "參數解析失敗：" + err.Error()}}}
		}
	}
	z3 := mcpBoolDefault(in.Z3, true)
	strict := mcpBoolDefault(in.Strict, true)

	if in.Source != "" {
		name := "inline.alang"
		if in.Path != "" {
			name = filepath.Base(in.Path)
		}
		res := Compile(in.Source, CompileOptions{Z3: z3, Strict: strict, SourceName: name})
		return mcpCallResult{Content: []mcpTextContent{{Type: "text", Text: mcpMarshalPretty(mcpCheckReport(name, res, z3))}}}
	}
	if in.Path == "" {
		return mcpCallResult{IsError: true, Content: []mcpTextContent{{Type: "text", Text: "請提供 source 或 path"}}}
	}
	isDir, files, err := mcpCollectFiles(in.Path)
	if err != nil {
		return mcpCallResult{IsError: true, Content: []mcpTextContent{{Type: "text", Text: "無法讀取路徑：" + err.Error()}}}
	}
	if !isDir {
		b, err := os.ReadFile(files[0])
		if err != nil {
			return mcpCallResult{IsError: true, Content: []mcpTextContent{{Type: "text", Text: "讀檔失敗：" + err.Error()}}}
		}
		res := Compile(string(b), CompileOptions{Z3: z3, Strict: strict, SourceName: filepath.Base(files[0])})
		return mcpCallResult{Content: []mcpTextContent{{Type: "text", Text: mcpMarshalPretty(mcpCheckReport(files[0], res, z3))}}}
	}
	if len(files) == 0 {
		return mcpCallResult{IsError: true, Content: []mcpTextContent{{Type: "text", Text: "資料夾內找不到任何 .alang 或 .al 檔案：" + in.Path}}}
	}

	var results []map[string]any
	allOk := true
	var sumRules, sumTr, sumFlows, sumErr, sumWarn int
	var totalMs float64
	for _, f := range files {
		b, err := os.ReadFile(f)
		if err != nil {
			return mcpCallResult{IsError: true, Content: []mcpTextContent{{Type: "text", Text: "讀檔失敗 (" + f + ")：" + err.Error()}}}
		}
		res := Compile(string(b), CompileOptions{Z3: z3, Strict: strict, SourceName: filepath.Base(f)})
		if !res.Ok {
			allOk = false
		}
		totalMs += res.ElapsedMs
		sumRules += res.Summary.Rules
		sumTr += res.Summary.Transforms
		sumFlows += res.Summary.Flows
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
			Rules: sumRules, Transforms: sumTr, Flows: sumFlows, Errors: sumErr, Warnings: sumWarn, Z3: z3Stat,
		},
		"results": results,
	}
	return mcpCallResult{Content: []mcpTextContent{{Type: "text", Text: mcpMarshalPretty(report)}}}
}

func mcpRunBuild(rawArgs json.RawMessage) mcpCallResult {
	var in struct {
		Source    string `json:"source"`
		Path      string `json:"path"`
		Target    string `json:"target"`
		Z3        *bool  `json:"z3"`
		Strict    *bool  `json:"strict"`
		EmitTests bool   `json:"emit_tests"`
		OutPath   string `json:"out_path"`
		GoPackage string `json:"go_package"`
	}
	if len(rawArgs) > 0 {
		if err := json.Unmarshal(rawArgs, &in); err != nil {
			return mcpCallResult{IsError: true, Content: []mcpTextContent{{Type: "text", Text: "參數解析失敗：" + err.Error()}}}
		}
	}
	src, sourceName, err := mcpReadSingleSource(in.Source, in.Path)
	if err != nil {
		return mcpCallResult{IsError: true, Content: []mcpTextContent{{Type: "text", Text: err.Error()}}}
	}
	if in.Target == "" {
		in.Target = "ts"
	}
	if in.Target != "ts" && in.Target != "py" && in.Target != "go" {
		return mcpCallResult{IsError: true, Content: []mcpTextContent{{Type: "text", Text: "不支援的 target：" + in.Target + "（僅支援 ts | py | go）"}}}
	}
	target := TargetLang(in.Target)
	if in.EmitTests && target != TargetTS {
		return mcpCallResult{IsError: true, Content: []mcpTextContent{{Type: "text", Text: "emit_tests 目前僅支援 target=ts"}}}
	}
	z3 := mcpBoolDefault(in.Z3, true)
	strict := mcpBoolDefault(in.Strict, true)

	res := Compile(src, CompileOptions{
		Z3:             z3,
		Strict:         strict,
		Emit:           true,
		Target:         target,
		EmitTests:      in.EmitTests,
		TestImportPath: "./" + sourceName,
		SourceName:     sourceName,
		GoPackage:      in.GoPackage,
	})
	if !res.Ok {
		failReport := mcpCheckReport(sourceName, res, z3)
		failReport["target"] = in.Target
		return mcpCallResult{Content: []mcpTextContent{{Type: "text", Text: mcpMarshalPretty(failReport)}}}
	}

	out := map[string]any{
		"ok":         true,
		"file":       sourceName,
		"target":     in.Target,
		"elapsed_ms": res.ElapsedMs,
		"summary":    res.Summary,
		"code":       res.Code,
	}
	if res.TestsTs != "" {
		out["tests_ts"] = res.TestsTs
	}
	if in.OutPath != "" {
		if err := os.MkdirAll(filepath.Dir(in.OutPath), 0o755); err != nil {
			return mcpCallResult{IsError: true, Content: []mcpTextContent{{Type: "text", Text: "建立輸出目錄失敗：" + err.Error()}}}
		}
		if err := os.WriteFile(in.OutPath, []byte(res.Code), 0o644); err != nil {
			return mcpCallResult{IsError: true, Content: []mcpTextContent{{Type: "text", Text: "寫入檔案失敗：" + err.Error()}}}
		}
		out["out"] = filepath.ToSlash(in.OutPath)
	}
	return mcpCallResult{Content: []mcpTextContent{{Type: "text", Text: mcpMarshalPretty(out)}}}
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
			return mcpCallResult{IsError: true, Content: []mcpTextContent{{Type: "text", Text: "參數解析失敗：" + err.Error()}}}
		}
	}
	src, sourceName, err := mcpReadSingleSource(in.Source, in.Path)
	if err != nil {
		return mcpCallResult{IsError: true, Content: []mcpTextContent{{Type: "text", Text: err.Error()}}}
	}
	z3 := mcpBoolDefault(in.Z3, true)
	strict := mcpBoolDefault(in.Strict, true)

	res := Compile(src, CompileOptions{Z3: z3, Strict: strict, SourceName: sourceName})
	if !res.Ok {
		return mcpCallResult{Content: []mcpTextContent{{Type: "text", Text: mcpMarshalPretty(mcpCheckReport(sourceName, res, z3))}}}
	}
	md := EmitExplain(res, sourceName)
	if in.OutPath != "" {
		if err := os.MkdirAll(filepath.Dir(in.OutPath), 0o755); err != nil {
			return mcpCallResult{IsError: true, Content: []mcpTextContent{{Type: "text", Text: "建立輸出目錄失敗：" + err.Error()}}}
		}
		if err := os.WriteFile(in.OutPath, []byte(md), 0o644); err != nil {
			return mcpCallResult{IsError: true, Content: []mcpTextContent{{Type: "text", Text: "寫入檔案失敗：" + err.Error()}}}
		}
	}
	return mcpCallResult{Content: []mcpTextContent{{Type: "text", Text: md}}}
}

// ServeMCP 在 stdin/stdout 執行零外部依賴的標準 MCP stdio JSON-RPC 2.0 Server。
func ServeMCP(in io.Reader, out io.Writer, version string) error {
	if version == "" {
		version = "0.6.1"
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
			result = mcpCallResult{Content: []mcpTextContent{{Type: "text", Text: alangGuideSummary}}}
		case "alang_check":
			result = mcpRunCheck(call.Arguments)
		case "alang_build":
			result = mcpRunBuild(call.Arguments)
		case "alang_explain":
			result = mcpRunExplain(call.Arguments)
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
