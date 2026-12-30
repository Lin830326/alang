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
	maxEvalListed    = 100 // Maximum items listed per reply; excess is reported by count only
)

// evalReply is one line of response in the format documented in docs/INTEGRATION.md. Ok is true only when all rules pass.
type evalReply struct {
	V      int        `json:"v"`
	ID     *string    `json:"id"` // null when unreadable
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

// evalIssue describes either a failed condition (Code, Note, Cause) or a malformed input (Path, Reason).
type evalIssue struct {
	Code   string `json:"code,omitempty"`
	Note   string `json:"note,omitempty"`
	Cause  string `json:"cause,omitempty"` // Reason the condition could not be evaluated, e.g. integer overflow
	Path   []any  `json:"path,omitempty"`
	Reason string `json:"reason,omitempty"`
}

func newEvalError(code, message string) *evalError {
	retry := "no" // Resending the same request yields the same result
	if code == "E_FILE" || code == "E_INTERNAL" {
		retry = "human" // Requires human intervention to fix the file or alang
	}
	return &evalError{Code: code, Message: message, Retry: retry}
}

type evalServer struct {
	root  *os.Root
	specs map[string]*ProgramAst
}

// ServeEval reads requests line by line, evaluates each input against a compiled rule or memory in dir, and writes one reply per line until in ends.
// Uses no Z3 or network, and never reads files outside dir.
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
				reply.Error = newEvalError("E_LIMIT", fmt.Sprintf("line must not exceed %d bytes", maxEvalLineBytes))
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
			reply.Error = newEvalError("E_INTERNAL", fmt.Sprintf("alang internal error: %v", r))
		}
	}()

	// Replies must still include id when other fields are malformed, so extract it separately first.
	var head struct {
		ID jsontext.Value `json:"id"`
	}
	if err := jsonv2.Unmarshal([]byte(line), &head); err != nil {
		reply.Error = newEvalError("E_INPUT", "line is not a valid JSON object: "+err.Error())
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
		reply.Error = newEvalError("E_INPUT", "invalid request format: "+err.Error())
	case req.V != 1 || reply.ID == nil || req.Op == "":
		reply.Error = newEvalError("E_INPUT", "v must be 1, id must be a string of 1 to 128 characters, and op is required")
	case req.Op != "eval":
		reply.Error = newEvalError("E_UNSUPPORTED", "op must be eval")
	default:
		reply.Error = s.eval(req.Input)
	}
	if reply.Error == nil {
		reply.Ok, reply.Result = true, &struct{}{}
	}
	return reply
}

// eval returns nil when the input satisfies the rule.
func (s *evalServer) eval(raw jsontext.Value) *evalError {
	var in struct {
		Path  string         `json:"path"`
		Unit  string         `json:"unit"`
		Input jsontext.Value `json:"input"`
	}
	if err := jsonv2.Unmarshal(raw, &in, jsonv2.RejectUnknownMembers(true)); err != nil {
		return newEvalError("E_INPUT", "invalid input format: "+err.Error())
	}
	var values map[string]any
	if in.Unit == "" || mcpDecodeNumberJSON(in.Input, &values) != nil || values == nil {
		return newEvalError("E_INPUT", "input must contain path, unit, and input (an object)")
	}
	name := filepath.FromSlash(in.Path)
	if !filepath.IsLocal(name) {
		return newEvalError("E_INPUT", "path must be a relative path inside --allow-root")
	}
	spec, err := s.load(filepath.Clean(name))
	if errors.Is(err, fs.ErrNotExist) {
		return newEvalError("E_NOT_FOUND", "file not found")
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
	missing := newEvalError("E_NOT_FOUND", "no rule or memory with that name found in file")
	missing.Details = &evalDetails{Units: listed, Omitted: len(units) - len(listed)}
	return missing
}

// load reads and compiles an .albc file. Once loaded it is cached permanently even if modified on disk; failed loads are retried next time.
func (s *evalServer) load(name string) (*ProgramAst, error) {
	if spec, ok := s.specs[name]; ok {
		return spec, nil
	}
	info, err := s.root.Stat(name) // Check for regular file first; opening a named pipe would block indefinitely
	if err != nil {
		return nil, err
	}
	if !info.Mode().IsRegular() || info.Size() > albcMaxDecompSize {
		return nil, fmt.Errorf("not a regular file, or exceeds %d bytes", albcMaxDecompSize)
	}
	data, err := s.root.ReadFile(name)
	if err != nil {
		return nil, err
	}
	prog, _, err := DecodeALBC(data)
	if err != nil {
		return nil, fmt.Errorf("invalid .albc file; generate it with alang ir FILE --to albc --out FILE.albc: %w", err)
	}
	// .albc does not contain imports, but a crafted name could smuggle one, so restrict it to the same directory.
	res := Compile(ProjectToAlang(prog), CompileOptions{SourceName: name, BaseDir: s.root.Name(), ProjectRoot: s.root.Name()})
	for _, d := range res.Diagnostics {
		if d.Severity == "error" {
			return nil, fmt.Errorf("spec failed validation: %s %s", d.Code, d.Message)
		}
	}
	s.specs[name] = &res.Ast
	return &res.Ast, nil
}

func evalUnit(name string, fields []ResolvedField, clauses []RequireClause, values map[string]any) *evalError {
	env, wrong := validateInputsVM(fields, values)
	if len(wrong) > 0 {
		fail := newEvalError("E_INPUT_TYPE", fmt.Sprintf("input has %d field(s) violating %s declaration", len(wrong), name))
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
	fail := newEvalError("E_RULE", fmt.Sprintf("%s failed %d condition(s)", name, len(failed)))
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

// evalInputIssue splits "lines[2].qty:out_of_range" into path and reason. Field names contain only lowercase letters, digits, and underscores, so splitting is unambiguous.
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
