package alang

import (
	"fmt"
	"strconv"
	"strings"
	"unicode"
)

// The built-in VM's trim, upper, and lower follow Go's rules: 1:1 rune case mapping, and whitespace defined by Unicode White_Space.
// Other languages' built-ins differ (e.g. ß -> SS, İ -> two code points) and ship different Unicode versions,
// so generated code embeds lookup tables extracted directly from the VM.

// whiteSpaceEsc lists the characters stripped by strings.TrimSpace, formatted for both JavaScript and Python string literals.
const whiteSpaceEsc = `\t\n\v\f\r \u0085\u00a0\u1680\u2000\u2001\u2002\u2003\u2004\u2005\u2006\u2007\u2008\u2009\u200a\u2028\u2029\u202f\u205f\u3000`

var caseTableNote = "Case-mapping table (Unicode " + unicode.Version + "), matching the alang built-in VM."

// caseRun represents a contiguous run of code points with the same delta. When delta is ±1, upper/lower alternate with stride 2.
type caseRun struct{ start, count, delta rune }

func (r caseRun) step() rune {
	if r.delta == 1 || r.delta == -1 {
		return 2
	}
	return 1
}

// caseRuns lists all code points changed by to (unicode.ToUpper or unicode.ToLower) in ascending order.
func caseRuns(to func(rune) rune) []caseRun {
	var runs []caseRun
	for _, cr := range unicode.CaseRanges {
		for c := rune(cr.Lo); c <= rune(cr.Hi); c++ {
			delta := to(c) - c
			if delta == 0 {
				continue
			}
			if n := len(runs) - 1; n >= 0 && runs[n].delta == delta && c == runs[n].start+runs[n].count*runs[n].step() {
				runs[n].count++
			} else {
				runs = append(runs, caseRun{c, 1, delta})
			}
		}
	}
	return runs
}

// caseTable compresses the mapping table into one line: each run is "gap_from_prev_end.count.delta" in base 36, space-separated.
func caseTable(to func(rune) rune) string {
	var parts []string
	next := rune(0)
	for _, r := range caseRuns(to) {
		b36 := func(v rune) string { return strconv.FormatInt(int64(v), 36) }
		parts = append(parts, b36(r.start-next)+"."+b36(r.count)+"."+b36(r.delta))
		next = r.start + r.count*r.step()
	}
	return strings.Join(parts, " ")
}

func astUsesOp(ast ProgramAst, op string) bool {
	return astAnyEmittedExpr(ast, func(e *Expr) bool { return usesExprOp(e, map[string]bool{op: true}) })
}

func tsTextHelpers(ast ProgramAst, typed bool) []string {
	ty := func(annotation string) string {
		if typed {
			return annotation
		}
		return ""
	}
	var out []string
	if astUsesOp(ast, "trim") {
		out = append(out,
			"",
			"function alangTrim(s"+ty(": string")+")"+ty(": string")+" {",
			"  const ws = '"+whiteSpaceEsc+"';",
			"  let i = 0, j = s.length;",
			"  while (i < j && ws.includes(s.charAt(i))) i++;",
			"  while (j > i && ws.includes(s.charAt(j - 1))) j--;",
			"  return s.slice(i, j);",
			"}",
		)
	}
	upper, lower := astUsesOp(ast, "upper"), astUsesOp(ast, "lower")
	if upper || lower {
		out = append(out,
			"",
			"// "+caseTableNote,
			"function alangCaseMap(table"+ty(": string")+")"+ty(": Map<string, string>")+" {",
			"  const map = new Map"+ty("<string, string>")+"();",
			"  let c = 0;",
			"  for (const run of table.split(' ')) {",
			"    const [gap, count, delta] = run.split('.').map((x) => parseInt(x, 36))"+ty(" as [number, number, number]")+";",
			"    c += gap;",
			"    for (let i = 0; i < count; i++) {",
			"      map.set(String.fromCodePoint(c), String.fromCodePoint(c + delta));",
			"      c += Math.abs(delta) === 1 ? 2 : 1;",
			"    }",
			"  }",
			"  return map;",
			"}",
			"const alangMapCase = (s"+ty(": string")+", map"+ty(": Map<string, string>")+")"+ty(": string")+" => Array.from(s, (ch) => map.get(ch) ?? ch).join('');",
		)
	}
	if upper {
		out = append(out, "const _UPPER = alangCaseMap('"+caseTable(unicode.ToUpper)+"');")
	}
	if lower {
		out = append(out, "const _LOWER = alangCaseMap('"+caseTable(unicode.ToLower)+"');")
	}
	return out
}

func pyTextHelpers(ast ProgramAst) []string {
	var out []string
	if astUsesOp(ast, "trim") {
		out = append(out, "", `_WHITE_SPACE = "`+whiteSpaceEsc+`"`)
	}
	upper, lower := astUsesOp(ast, "upper"), astUsesOp(ast, "lower")
	if upper || lower {
		out = append(out,
			"",
			"# "+caseTableNote,
			"def _case_map(table: str) -> dict[int, int]:",
			"    m: dict[int, int] = {}",
			"    c = 0",
			`    for run in table.split(" "):`,
			`        gap, count, delta = (int(x, 36) for x in run.split("."))`,
			"        c += gap",
			"        for _ in range(count):",
			"            m[c] = c + delta",
			"            c += 2 if abs(delta) == 1 else 1",
			"    return m",
			"",
		)
	}
	if upper {
		out = append(out, `_UPPER = _case_map("`+caseTable(unicode.ToUpper)+`")`)
	}
	if lower {
		out = append(out, `_LOWER = _case_map("`+caseTable(unicode.ToLower)+`")`)
	}
	return out
}

// rustTextHelpers omits trim because Rust's str::trim already follows Unicode White_Space.
func rustTextHelpers(ast ProgramAst) []string {
	upper, lower := astUsesOp(ast, "upper"), astUsesOp(ast, "lower")
	if !upper && !lower {
		return nil
	}
	out := []string{
		"// " + caseTableNote + " Each run is (start, count, delta); when delta is +-1, stride is 2.",
		"fn alang_map_case(s: &str, runs: &[(u32, u32, i32)]) -> ::std::string::String {",
		"    s.chars()",
		"        .map(|ch| {",
		"            let c = ch as u32;",
		"            for &(start, count, delta) in runs.iter().take_while(|r| r.0 <= c) {",
		"                let step = if delta.abs() == 1 { 2 } else { 1 };",
		"                if (c - start) % step == 0 && (c - start) / step < count {",
		"                    return char::from_u32((c as i32 + delta) as u32).unwrap_or(ch);",
		"                }",
		"            }",
		"            ch",
		"        })",
		"        .collect()",
		"}",
	}
	table := func(name string, to func(rune) rune) {
		var sb strings.Builder
		for _, r := range caseRuns(to) {
			fmt.Fprintf(&sb, "(%d,%d,%d),", r.start, r.count, r.delta)
		}
		out = append(out, "const "+name+": &[(u32, u32, i32)] = &["+strings.TrimSuffix(sb.String(), ",")+"];")
	}
	if upper {
		table("ALANG_UPPER", unicode.ToUpper)
	}
	if lower {
		table("ALANG_LOWER", unicode.ToLower)
	}
	return append(out, "")
}
