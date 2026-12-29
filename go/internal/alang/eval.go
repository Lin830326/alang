package alang

import (
	"bufio"
	"encoding/json/jsontext"
	jsonv2 "encoding/json/v2"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"unicode/utf8"
)

const (
	maxEvalLineBytes = 4 << 20
	maxEvalListed    = 100 // 一個回覆最多列出幾項，其餘只給數量
)

// evalReply 是一行回覆，格式寫在 docs/INTEGRATION.md。只有符合規則時 Ok 才是 true。
type evalReply struct {
	V      int        `json:"v"`
	ID     *string    `json:"id"` // 讀不到時是 null
	Ok     bool       `json:"ok"`
	Result *struct{}  `json:"result,omitempty"`
	Error  *evalError `json:"error,omitempty"`
}

type evalError struct {
	Code    string       `json:"code"`
	Message string       `json:"message"`
	Retry   string       `json:"retry"`
	Details *evalDetails `json:"details,omitempty"`
}

type evalDetails struct {
	Issues  []evalIssue `json:"issues,omitempty"`
	Units   []string    `json:"units,omitempty"`
	Omitted int         `json:"omitted,omitempty"`
}

// evalIssue 是一條不成立的條件（Code、Note、Cause），或一個不符合宣告的輸入（Path、Reason）。
type evalIssue struct {
	Code   string `json:"code,omitempty"`
	Note   string `json:"note,omitempty"`
	Cause  string `json:"cause,omitempty"` // 條件算不出結果的原因，例如整數溢位
	Path   []any  `json:"path,omitempty"`
	Reason string `json:"reason,omitempty"`
}

func newEvalError(code, message string) *evalError {
	retry := "no" // 同樣的要求再送一次，結果也一樣
	if code == "E_FILE" || code == "E_INTERNAL" {
		retry = "human" // 要有人修檔案或 alang
	}
	return &evalError{Code: code, Message: message, Retry: retry}
}

type evalServer struct {
	root  *os.Root
	specs map[string]*ProgramAst
}

// ServeEval 逐行讀取要求，用 dir 裡編譯好的 rule 或 memory 檢查一筆輸入，每行各回一行，直到 in 結束。
// 不使用 Z3 和網路，也不讀 dir 以外的檔案。
func ServeEval(in io.Reader, out io.Writer, dir string) error {
	root, err := os.OpenRoot(dir)
	if err != nil {
		return err
	}
	defer root.Close()
	s := evalServer{root: root, specs: map[string]*ProgramAst{}}
	reader := bufio.NewReader(in)
	for {
		line, tooLong, err := readMCPBoundedLine(reader, maxEvalLineBytes)
		if err != nil && !errors.Is(err, io.EOF) {
			return err
		}
		if err == nil || line != "" || tooLong {
			reply := evalReply{V: 1}
			if tooLong {
				reply.Error = newEvalError("E_LIMIT", fmt.Sprintf("一行不可以超過 %d 位元組", maxEvalLineBytes))
			} else {
				reply = s.answer(line)
			}
			if err := mcpWriteJSONLine(out, reply); err != nil {
				return err
			}
		}
		if err != nil {
			return nil
		}
	}
}

func (s *evalServer) answer(line string) (reply evalReply) {
	reply.V = 1
	defer func() {
		if r := recover(); r != nil {
			reply.Error = newEvalError("E_INTERNAL", fmt.Sprintf("alang 內部錯誤：%v", r))
		}
	}()

	// 其他欄位寫錯時，回覆也要帶著 id，所以先單獨讀它。
	var head struct {
		ID jsontext.Value `json:"id"`
	}
	if err := jsonv2.Unmarshal([]byte(line), &head); err != nil {
		reply.Error = newEvalError("E_INPUT", "這一行不是正確的 JSON 物件："+err.Error())
		return reply
	}
	var id string
	if jsonv2.Unmarshal(head.ID, &id) == nil && id != "" && utf8.RuneCountInString(id) <= 128 {
		reply.ID = &id
	}

	var req struct {
		V     int            `json:"v"`
		ID    jsontext.Value `json:"id"`
		Op    string         `json:"op"`
		Input jsontext.Value `json:"input"`
	}
	err := jsonv2.Unmarshal([]byte(line), &req, jsonv2.RejectUnknownMembers(true))
	switch {
	case err != nil:
		reply.Error = newEvalError("E_INPUT", "要求的格式不對："+err.Error())
	case req.V != 1 || reply.ID == nil || req.Op == "":
		reply.Error = newEvalError("E_INPUT", "v 必須是 1，id 必須是 1 到 128 個字的文字，op 必須填")
	case req.Op != "eval":
		reply.Error = newEvalError("E_UNSUPPORTED", "op 只能是 eval")
	default:
		reply.Error = s.eval(req.Input)
	}
	if reply.Error == nil {
		reply.Ok, reply.Result = true, &struct{}{}
	}
	return reply
}

// eval 傳回 nil 代表符合規則。
func (s *evalServer) eval(raw jsontext.Value) *evalError {
	var in struct {
		Path  string         `json:"path"`
		Unit  string         `json:"unit"`
		Input jsontext.Value `json:"input"`
	}
	if err := jsonv2.Unmarshal(raw, &in, jsonv2.RejectUnknownMembers(true)); err != nil {
		return newEvalError("E_INPUT", "input 的格式不對："+err.Error())
	}
	var values map[string]any
	if in.Unit == "" || mcpDecodeNumberJSON(in.Input, &values) != nil || values == nil {
		return newEvalError("E_INPUT", "input 要有 path、unit 和 input，最後一項是物件")
	}
	name := filepath.FromSlash(in.Path)
	if !filepath.IsLocal(name) {
		return newEvalError("E_INPUT", "path 必須是 --allow-root 資料夾裡的相對路徑")
	}
	spec, err := s.load(filepath.Clean(name))
	if errors.Is(err, fs.ErrNotExist) {
		return newEvalError("E_NOT_FOUND", "找不到這個檔案")
	}
	if err != nil {
		return newEvalError("E_FILE", err.Error())
	}

	var units []string
	for _, r := range spec.Rules {
		if r.Name == in.Unit {
			return evalUnit(r.Name, r.Resolved, r.Requires, values)
		}
		units = append(units, r.Name)
	}
	for _, m := range spec.Memories {
		if m.Name == in.Unit {
			return evalUnit(m.Name, m.Resolved, m.Invariants, values)
		}
		units = append(units, m.Name)
	}
	listed := units[:min(len(units), maxEvalListed)]
	missing := newEvalError("E_NOT_FOUND", "檔案裡沒有這個名稱的 rule 或 memory")
	missing.Details = &evalDetails{Units: listed, Omitted: len(units) - len(listed)}
	return missing
}

// load 讀取並編譯一份 .albc。成功後就固定，檔案之後改了也不重讀；失敗的下次再試。
func (s *evalServer) load(name string) (*ProgramAst, error) {
	if spec, ok := s.specs[name]; ok {
		return spec, nil
	}
	info, err := s.root.Stat(name) // 先看是不是一般檔案，開啟具名管線會一直等下去
	if err != nil {
		return nil, err
	}
	if !info.Mode().IsRegular() || info.Size() > albcMaxDecompSize {
		return nil, fmt.Errorf("不是一般檔案，或超過 %d 位元組", albcMaxDecompSize)
	}
	data, err := s.root.ReadFile(name)
	if err != nil {
		return nil, err
	}
	prog, _, err := DecodeALBC(data)
	if err != nil {
		return nil, fmt.Errorf("不是完好的 .albc，請用 alang ir FILE --to albc --out FILE.albc 產生：%w", err)
	}
	// .albc 不含 import，但改造過的名稱可以夾帶一個，所以限制它也只能讀同一個資料夾。
	res := Compile(ProjectToAlang(prog), CompileOptions{SourceName: name, BaseDir: s.root.Name(), ProjectRoot: s.root.Name()})
	for _, d := range res.Diagnostics {
		if d.Severity == "error" {
			return nil, fmt.Errorf("規格沒有通過檢查：%s %s", d.Code, d.Message)
		}
	}
	s.specs[name] = &res.Ast
	return &res.Ast, nil
}

func evalUnit(name string, fields []ResolvedField, clauses []RequireClause, values map[string]any) *evalError {
	env, wrong := validateInputsVM(fields, values)
	if len(wrong) > 0 {
		fail := newEvalError("E_INPUT_TYPE", fmt.Sprintf("輸入有 %d 處不符合 %s 的宣告", len(wrong), name))
		listed := wrong[:min(len(wrong), maxEvalListed)]
		fail.Details = &evalDetails{Omitted: len(wrong) - len(listed)}
		for _, text := range listed {
			fail.Details.Issues = append(fail.Details.Issues, evalInputIssue(text))
		}
		return fail
	}
	failed := failedClausesVM(clauses, env)
	if len(failed) == 0 {
		return nil
	}
	fail := newEvalError("E_RULE", fmt.Sprintf("%s 有 %d 項條件不成立", name, len(failed)))
	listed := failed[:min(len(failed), maxEvalListed)]
	fail.Details = &evalDetails{Omitted: len(failed) - len(listed)}
	for _, f := range listed {
		issue := evalIssue{Code: f.Code, Note: f.Note}
		if f.err != nil {
			issue.Cause = f.err.Error()
		}
		fail.Details.Issues = append(fail.Details.Issues, issue)
	}
	return fail
}

// evalInputIssue 把 lines[2].qty:out_of_range 拆成路徑和原因。欄位名稱只有小寫字母、數字和底線，不會拆錯。
func evalInputIssue(text string) evalIssue {
	where, reason, _ := strings.Cut(text, ":")
	issue := evalIssue{Reason: reason}
	for _, step := range strings.FieldsFunc(where, func(r rune) bool { return strings.ContainsRune(".[]", r) }) {
		if n, err := strconv.Atoi(step); err == nil {
			issue.Path = append(issue.Path, n)
		} else {
			issue.Path = append(issue.Path, step)
		}
	}
	return issue
}
