package alang

import (
	"bufio"
	"bytes"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

const evalOrders = `(module "orders")
(type Line (record (sku (str 1 8)) (qty (int 1 99))))
(rule cap
  (inputs (lines (vec Line 1 3)) (limit (decimal 0 999.99 2)))
  (require (<= (len lines) 2) "E_LINES" (note "at most \"2\" lines per order"))
  (require (<= limit 500.00) "E_LIMIT")
  (require (forall_vec l lines (!= (get l sku) "BAD")) "E_SKU"))
(rule odd_code (inputs (q (int 0 9))) (require (>= q 1) "q:not_integer"))
(rule grow (inputs (n (int 0 9223372036854775807))) (require (> (+ n 1) 0) "E_GROW" (note "plus one")))
(rule many (inputs (nums (vec (int 0 9) 0 200))) (require (>= (len nums) 0) "E_NEVER"))
(memory keep (epoch 1) (parent_hash "genesis") (evolution tighten)
  (inputs (n (int 0 9))) (invariant (<= n 5) "E_KEEP" (note "at most 5")))
(transform twice (inputs (n (int 0 9))) (outputs (m (int 0 18))) (emit m (+ n n)))`

// albcOf compiles a spec into the same ALBC bytes written by alang ir --to albc.
func albcOf(t *testing.T, src string) []byte {
	t.Helper()
	res := Compile(src, CompileOptions{})
	if !res.Ok {
		t.Fatalf("%+v", res.Diagnostics)
	}
	prog, err := CompileToALIR(res.Ast)
	if err != nil {
		t.Fatal(err)
	}
	raw, _, err := EncodeALBC(prog)
	if err != nil {
		t.Fatal(err)
	}
	return raw
}

func evalLine(id, path, unit, input string) string {
	return fmt.Sprintf(`{"v":1,"id":%q,"op":"eval","input":{"path":%q,"unit":%q,"input":%s}}`, id, path, unit, input)
}

// askEval sends each request as one line into the same process and returns one reply per line.
func askEval(t *testing.T, dir string, lines ...string) []string {
	t.Helper()
	var out bytes.Buffer
	if err := ServeEval(strings.NewReader(strings.Join(lines, "\n")+"\n"), &out, dir); err != nil {
		t.Fatal(err)
	}
	replies := strings.Split(strings.TrimSuffix(out.String(), "\n"), "\n")
	if len(replies) != len(lines) {
		t.Fatalf("%d requests got %d replies:\n%.2000s", len(lines), len(replies), out.String())
	}
	return replies
}

func TestEvalReplies(t *testing.T) {
	dir := t.TempDir()
	writeParity(t, dir, "sub/0.albc", albcOf(t, evalOrders))
	ask := func(unit, input string) string { return evalLine("a-1", "sub/0.albc", unit, input) }
	pass := `{"v":1,"id":"a-1","ok":true,"result":{}}`
	refuse := func(code, message, details string) string {
		return `{"v":1,"id":"a-1","ok":false,"error":{"code":"` + code + `","message":"` + message + `","retry":"no","details":` + details + `}}`
	}
	cases := []struct{ line, want string }{
		{ask("cap", `{"lines":[{"sku":"A","qty":1}],"limit":12.50}`), pass},
		{ask("cap", `{"lines":[{"sku":"A","qty":1}],"limit":"12.50","extra":[1]}`), pass},
		{ask("cap", `{"lines":[{"sku":"A","qty":1},{"sku":"BAD","qty":2},{"sku":"<&>","qty":3}],"limit":1}`),
			refuse("E_RULE", "cap failed 2 condition(s)", `{"issues":[{"code":"E_LINES","note":"at most \"2\" lines per order"},{"code":"E_SKU"}]}`)},
		{ask("cap", `{"lines":[{"sku":"A","qty":1},{"sku":"","qty":100}]}`),
			refuse("E_INPUT_TYPE", "input has 3 field(s) violating cap declaration", `{"issues":[{"path":["lines",1,"sku"],"reason":"bad_length"},{"path":["lines",1,"qty"],"reason":"out_of_range"},{"path":["limit"],"reason":"not_number"}]}`)},
		// Skip inspecting elements when list length is already invalid, avoiding >1 GB memory use on a 4 MB line.
		{ask("cap", `{"lines":[{},{},{},{}],"limit":1}`), refuse("E_INPUT_TYPE", "input has 1 field(s) violating cap declaration", `{"issues":[{"path":["lines"],"reason":"bad_length"}]}`)},
		// Rule error codes can resemble type errors and remain distinguishable.
		{ask("odd_code", `{"q":0}`), refuse("E_RULE", "odd_code failed 1 condition(s)", `{"issues":[{"code":"q:not_integer"}]}`)},
		{ask("odd_code", `{"q":"0"}`), refuse("E_INPUT_TYPE", "input has 1 field(s) violating odd_code declaration", `{"issues":[{"path":["q"],"reason":"not_integer"}]}`)},
		{ask("grow", `{"n":9223372036854775806}`), pass},
		{ask("grow", `{"n":9223372036854775807}`),
			refuse("E_RULE", "grow failed 1 condition(s)", `{"issues":[{"code":"E_GROW","note":"plus one","cause":"E_INT64_OVERFLOW"}]}`)},
		{ask("keep", `{"n":5}`), pass},
		{ask("keep", `{"n":6}`), refuse("E_RULE", "keep failed 1 condition(s)", `{"issues":[{"code":"E_KEEP","note":"at most 5"}]}`)},
		{ask("twice", `{"n":1}`), refuse("E_NOT_FOUND", "no rule or memory with that name found in file", `{"units":["cap","odd_code","grow","many","keep"]}`)},
	}
	lines := make([]string, len(cases))
	for i, c := range cases {
		lines[i] = c.line
	}
	for i, got := range askEval(t, dir, lines...) {
		if got != cases[i].want {
			t.Errorf("%s\n got %s\nwant %s", cases[i].line, got, cases[i].want)
		}
	}

	// Replies cap reported issues at the first 100 items.
	reply := askEval(t, dir, ask("many", "["+strings.Repeat(`"x",`, 149)+`"x"]`), ask("many", `{"nums":[`+strings.Repeat(`"x",`, 149)+`"x"]}`))
	if !strings.Contains(reply[0], `"code":"E_INPUT"`) || strings.Count(reply[1], "not_integer") != 100 || !strings.HasSuffix(reply[1], `],"omitted":50}}}`) {
		t.Errorf("got %s", reply)
	}
}

// Regardless of input, every line must produce one non-ok reply.
func TestEvalAnswersEveryBadLine(t *testing.T) {
	dir := t.TempDir()
	writeParity(t, dir, "0.albc", albcOf(t, evalOrders))
	input := `"input":{"path":"0.albc","unit":"keep","input":{"n":1}}`
	with := func(from, to string) string {
		return strings.Replace(evalLine("7", "0.albc", "keep", `{"n":1}`), from, to, 1)
	}
	for name, c := range map[string]struct{ line, code, id string }{
		"blank line":            {"", "E_INPUT", "null"},
		"not JSON":              {"hello", "E_INPUT", "null"},
		"null":                  {"null", "E_INPUT", "null"},
		"a list":                {"[" + with("", "") + "]", "E_INPUT", "null"},
		"cut off":               {strings.TrimSuffix(with("", ""), "}"), "E_INPUT", "null"},
		"two on one line":       {with("", "") + with("", ""), "E_INPUT", "null"},
		"byte order mark":       {"\ufeff" + with("", ""), "E_INPUT", "null"},
		"not UTF-8":             {with(`"n":1`, "\"n\":1,\"\xff\":1"), "E_INPUT", "null"},
		"half a surrogate pair": {with(`"n":1`, `"n":1,"x":"\ud800"`), "E_INPUT", "null"},
		"repeated name":         {with(`"n":1`, `"n":9,"n":1`), "E_INPUT", "null"},
		"repeated, escaped":     {with(`"n":1`, `"n":9,"\u006e":1`), "E_INPUT", "null"},
		"repeated unit":         {with(`"unit"`, `"unit":"cap","unit"`), "E_INPUT", "null"},
		"unknown field":         {with(`"op"`, `"actor":{},"op"`), "E_INPUT", `"7"`},
		"unknown input field":   {with(`"unit"`, `"mode":1,"unit"`), "E_INPUT", `"7"`},
		"other spelling":        {with(`"unit"`, `"Unit"`), "E_INPUT", `"7"`},
		"other version":         {with(`"v":1`, `"v":2`), "E_INPUT", `"7"`},
		"version as text":       {with(`"v":1`, `"v":"1"`), "E_INPUT", `"7"`},
		"no version":            {with(`"v":1,`, ""), "E_INPUT", `"7"`},
		"no id":                 {with(`"id":"7",`, ""), "E_INPUT", "null"},
		"id is a number":        {with(`"id":"7"`, `"id":7`), "E_INPUT", "null"},
		"empty id":              {with(`"id":"7"`, `"id":""`), "E_INPUT", "null"},
		"id too long":           {with(`"id":"7"`, `"id":"`+strings.Repeat("7", 129)+`"`), "E_INPUT", "null"},
		"no op":                 {with(`"op":"eval",`, ""), "E_INPUT", `"7"`},
		"unknown op":            {with(`"op":"eval"`, `"op":"run"`), "E_UNSUPPORTED", `"7"`},
		"unknown op and input":  {`{"v":1,"id":"7","op":"run","input":[]}`, "E_UNSUPPORTED", `"7"`},
		"no input":              {with(","+input, ""), "E_INPUT", `"7"`},
		"input is a list":       {with(input, `"input":[]`), "E_INPUT", `"7"`},
		"no path":               {with(`"path":"0.albc",`, ""), "E_INPUT", `"7"`},
		"no unit":               {with(`"unit":"keep",`, ""), "E_INPUT", `"7"`},
		"no values":             {with(`,"input":{"n":1}`, ""), "E_INPUT", `"7"`},
		"values are null":       {with(`{"n":1}`, "null"), "E_INPUT", `"7"`},
		"values are a list":     {with(`{"n":1}`, "[1]"), "E_INPUT", `"7"`},
		"too long":              {with(`{"n":1}`, `{"n":1`+strings.Repeat(" ", 4<<20)+`}`), "E_LIMIT", "null"},
	} {
		t.Run(name, func(t *testing.T) {
			replies := askEval(t, dir, c.line, with("", ""))
			var got struct {
				V     int             `json:"v"`
				ID    json.RawMessage `json:"id"`
				Ok    *bool           `json:"ok"`
				Error struct{ Code, Message, Retry string }
			}
			if err := json.Unmarshal([]byte(replies[0]), &got); err != nil {
				t.Fatal(err)
			}
			if got.V != 1 || got.Ok == nil || *got.Ok || got.Error.Code != c.code || string(got.ID) != c.id || got.Error.Retry != "no" || got.Error.Message == "" {
				t.Errorf("want %s for %s, got %s", c.code, c.id, replies[0])
			}
			if replies[1] != `{"v":1,"id":"7","ok":true,"result":{}}` {
				t.Errorf("the next request got %s", replies[1])
			}
		})
	}

	longest := strings.Repeat("😀", 128)
	var out bytes.Buffer
	if err := ServeEval(strings.NewReader(evalLine("1", "0.albc", "keep", `{"n":1}`)+"\r\n"+evalLine(longest, "0.albc", "keep", `{"n":1}`)), &out, dir); err != nil {
		t.Fatal(err)
	}
	if want := `{"v":1,"id":"1","ok":true,"result":{}}` + "\n" + `{"v":1,"id":"` + longest + `","ok":true,"result":{}}` + "\n"; out.String() != want {
		t.Errorf("Windows line ends or a last line without one: got %s", out.String())
	}
}

func TestEvalStaysInTheFolder(t *testing.T) {
	top := t.TempDir()
	dir := filepath.Join(top, "rules")
	outside := filepath.Join(top, "outside")
	writeParity(t, top, "rules/0.albc", albcOf(t, evalOrders))
	writeParity(t, top, "outside/0.albc", albcOf(t, evalOrders))
	link := filepath.Join(dir, "link")
	if runtime.GOOS == "windows" {
		if out, err := exec.Command("cmd", "/c", "mklink", "/J", link, outside).CombinedOutput(); err != nil {
			t.Fatalf("mklink: %v %s", err, out)
		}
	} else if err := os.Symlink(outside, link); err != nil {
		t.Fatal(err)
	}
	for path, code := range map[string]string{
		"../outside/0.albc":                "E_INPUT",
		"link/../../outside/0.albc":        "E_INPUT",
		filepath.Join(outside, "0.albc"):   "E_INPUT",
		filepath.ToSlash(dir) + "/0.albc":  "E_INPUT",
		"":                                 "E_INPUT",
		"link/0.albc":                      "E_FILE",
		"link":                             "E_FILE",
		".":                                "E_FILE",
		"1.albc":                           "E_NOT_FOUND",
		"none/0.albc":                      "E_NOT_FOUND",
		strings.Repeat("long/", 100) + "x": "E_NOT_FOUND",
	} {
		if got := askEval(t, dir, evalLine("7", path, "keep", `{"n":1}`))[0]; !strings.Contains(got, `"code":"`+code+`"`) || strings.Contains(got, `"ok":true`) {
			t.Errorf("%q: want %s, got %s", path, code, got)
		}
	}
	if runtime.GOOS != "windows" { // A named pipe with no writer blocks on open.
		if out, err := exec.Command("mkfifo", filepath.Join(dir, "pipe")).CombinedOutput(); err != nil {
			t.Fatalf("mkfifo: %v %s", err, out)
		}
		if got := askEval(t, dir, evalLine("7", "pipe", "keep", `{"n":1}`))[0]; !strings.Contains(got, `"code":"E_FILE"`) {
			t.Errorf("a named pipe got %s", got)
		}
	}
	if got := askEval(t, dir, evalLine("7", "link/../0.albc", "keep", `{"n":1}`))[0]; !strings.Contains(got, `"ok":true`) {
		t.Errorf("a file in the folder was refused: %s", got)
	}
	if err := ServeEval(strings.NewReader(""), io.Discard, filepath.Join(top, "none")); err == nil {
		t.Error("a folder that does not exist was accepted")
	}
}

// Unusable files must report clear errors without affecting other files.
func TestEvalRefusesUnusableFiles(t *testing.T) {
	good := albcOf(t, evalOrders)
	prog, _, err := DecodeALBC(good)
	if err != nil {
		t.Fatal(err)
	}
	encode := func(p AlirProgram) []byte {
		raw, _, err := EncodeALBC(&p)
		if err != nil {
			t.Fatal(err)
		}
		return raw
	}
	noTypes, smuggled := *prog, *prog
	noTypes.Types = nil
	smuggled.Types = append([]TypeDecl{{Name: `T (int 0 1)) (import "./outside.alang") (type U`, Ref: prog.Types[0].Ref}}, prog.Types...)
	flipped := bytes.Clone(good)
	flipped[len(flipped)-1] ^= 1

	top := t.TempDir()
	t.Chdir(top)
	writeParity(t, top, "outside.alang", []byte(`(module "outside")(type Other (int 0 1))`))
	dir := filepath.Join(top, "rules")
	writeParity(t, dir, "good.albc", good)
	for name, body := range map[string][]byte{
		"source.albc":   []byte(evalOrders),
		"empty.albc":    nil,
		"cut.albc":      good[:len(good)-1],
		"flipped.albc":  flipped,
		"types.albc":    encode(noTypes),
		"smuggled.albc": encode(smuggled),
	} {
		writeParity(t, dir, name, body)
		replies := askEval(t, dir, evalLine("7", name, "keep", `{"n":1}`), evalLine("8", "good.albc", "keep", `{"n":1}`))
		if !strings.Contains(replies[0], `"code":"E_FILE"`) || !strings.Contains(replies[0], `"retry":"human"`) {
			t.Errorf("%s: got %s", name, replies[0])
		}
		if replies[1] != `{"v":1,"id":"8","ok":true,"result":{}}` {
			t.Errorf("%s: the next file got %s", name, replies[1])
		}
	}
}

// Files are loaded on first use and cached for the process lifetime; load failures are retried each time.
func TestEvalKeepsEachFileItLoaded(t *testing.T) {
	dir := t.TempDir()
	inR, inW := io.Pipe()
	outR, outW := io.Pipe()
	done := make(chan error, 1)
	go func() { done <- ServeEval(inR, outW, dir) }()
	replies := bufio.NewScanner(outR)
	ask := func(path, want string) {
		t.Helper()
		fmt.Fprintln(inW, evalLine("7", path, "keep", `{"n":6}`))
		if !replies.Scan() || !strings.Contains(replies.Text(), want) {
			t.Fatalf("%s: want %s, got %s", path, want, replies.Text())
		}
	}
	ask("0.albc", "E_NOT_FOUND")
	writeParity(t, dir, "0.albc", []byte("not ready"))
	ask("0.albc", "E_FILE")
	writeParity(t, dir, "0.albc", albcOf(t, evalOrders))
	ask("0.albc", "E_KEEP")
	looser := albcOf(t, strings.Replace(evalOrders, "(<= n 5)", "(<= n 9)", 1))
	writeParity(t, dir, "0.albc", looser)
	writeParity(t, dir, "1.albc", looser)
	ask("0.albc", "E_KEEP")
	ask("./0.albc", "E_KEEP")
	ask("1.albc", `"ok":true`)
	if err := os.Remove(filepath.Join(dir, "0.albc")); err != nil {
		t.Fatal(err)
	}
	ask("0.albc", "E_KEEP")
	inW.Close()
	if err := <-done; err != nil {
		t.Fatal(err)
	}
}

// If the interpreter panics, only that single request fails.
func TestEvalSurvivesACrash(t *testing.T) {
	dir := t.TempDir()
	writeParity(t, dir, "0.albc", albcOf(t, evalOrders))
	root, err := os.OpenRoot(dir)
	if err != nil {
		t.Fatal(err)
	}
	defer root.Close()
	s := evalServer{root: root, specs: map[string]*ProgramAst{"broken.albc": nil}}
	if got := s.answer(evalLine("7", "broken.albc", "keep", `{"n":1}`)); got.Ok || got.Error == nil || got.Error.Code != "E_INTERNAL" || got.Error.Retry != "human" || got.ID == nil || *got.ID != "7" {
		t.Errorf("got %+v", got)
	}
	if got := s.answer(evalLine("8", "0.albc", "keep", `{"n":1}`)); !got.Ok {
		t.Errorf("the next request got %+v", got)
	}
}

type brokenPipe struct{}

func (brokenPipe) Write([]byte) (int, error) { return 0, io.ErrClosedPipe }

// Stop reading when writing the reply fails.
func TestEvalStopsWhenNobodyListens(t *testing.T) {
	if err := ServeEval(strings.NewReader("{}\n{}\n"), brokenPipe{}, t.TempDir()); err != io.ErrClosedPipe {
		t.Errorf("got %v", err)
	}
}

// Random inputs across every repo spec must match the interpreter used by alang run.
func TestEvalAgreesWithTheInterpreter(t *testing.T) {
	specs := loadParitySpecs(t)
	dir := t.TempDir()
	for i, s := range specs {
		prog, err := CompileToALIR(s.res.Ast)
		if err != nil {
			t.Fatalf("%s: %v", s.path, err)
		}
		raw, _, err := EncodeALBC(prog)
		if err != nil {
			t.Fatalf("%s: %v", s.path, err)
		}
		writeParity(t, dir, fmt.Sprintf("%d.albc", i), raw)
	}
	var lines, want []string
	for _, u := range buildParityUnits(t, specs) {
		if u.kind == "transform" {
			continue
		}
		for _, c := range u.Cases {
			raw, err := json.Marshal(c)
			if err != nil {
				t.Fatal(err)
			}
			var input map[string]any
			if err := mcpDecodeNumberJSON(raw, &input); err != nil {
				t.Fatal(err)
			}
			run := EvalRuleVM
			if u.kind == "memory" {
				run = EvalMemoryVM
			}
			want = append(want, strings.Join(run(specs[u.Spec].res.Ast, u.name, input).Errors, "\n"))
			lines = append(lines, evalLine("7", fmt.Sprintf("%d.albc", u.Spec), u.name, string(raw)))
		}
	}
	seen := map[string]int{}
	for i, reply := range askEval(t, dir, lines...) {
		var got struct {
			Ok    bool
			Error struct {
				Code    string
				Details struct {
					Issues []struct {
						Code, Cause, Reason string
						Path                []any
					}
				}
			}
		}
		if err := json.Unmarshal([]byte(reply), &got); err != nil {
			t.Fatal(err)
		}
		var errs []string
		for _, issue := range got.Error.Details.Issues {
			where := ""
			for _, step := range issue.Path {
				if n, ok := step.(float64); ok {
					where += fmt.Sprintf("[%.0f]", n)
				} else {
					where += "." + step.(string)
				}
			}
			switch {
			case where != "":
				errs = append(errs, where[1:]+":"+issue.Reason)
			case issue.Cause != "":
				errs = append(errs, issue.Cause)
			default:
				errs = append(errs, issue.Code)
			}
		}
		if strings.Join(errs, "\n") != want[i] || got.Ok != (want[i] == "") {
			t.Fatalf("%.600s\n got %.600s\nwant %.600s", lines[i], reply, want[i])
		}
		seen[got.Error.Code]++
	}
	if len(seen) != 3 || seen[""] < 100 || seen["E_RULE"] < 100 || seen["E_INPUT_TYPE"] < 100 {
		t.Errorf("the random inputs no longer cover every kind of answer: %v", seen)
	}
}
