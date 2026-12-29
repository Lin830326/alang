package alang

import (
	"fmt"
	"strconv"
	"strings"
	"unicode"
)

// 內建 VM 的 trim、upper、lower 用 Go 的規則：一個字元只對應一個字元，空白以 Unicode White_Space 為準。
// 其他語言的內建函式規則不同（ß 變成 SS、İ 變成兩個字元），附帶的 Unicode 版本也不同，
// 所以產生的程式碼自帶從 VM 取出的對應表。

// whiteSpaceEsc 是 strings.TrimSpace 會去掉的字元，寫法在 JavaScript 和 Python 的字串裡都適用。
const whiteSpaceEsc = `\t\n\v\f\r \u0085\u00a0\u1680\u2000\u2001\u2002\u2003\u2004\u2005\u2006\u2007\u2008\u2009\u200a\u2028\u2029\u202f\u205f\u3000`

var caseTableNote = "大小寫對應表（Unicode " + unicode.Version + "），和 alang 內建 VM 相同。"

// caseRun 是一段位移相同的字元。位移是 ±1 時大小寫交錯排列，每隔一個字元才有一個。
type caseRun struct{ start, count, delta rune }

func (r caseRun) step() rune {
	if r.delta == 1 || r.delta == -1 {
		return 2
	}
	return 1
}

// caseRuns 列出 to（unicode.ToUpper 或 unicode.ToLower）會改變的所有字元，由小到大。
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

// caseTable 把對應表壓成一行文字：每段是「與前一段結尾的間隔.個數.位移」，36 進位，以空白分隔。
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

// rustTextHelpers 不含 trim：Rust 的 str::trim 本來就以 White_Space 為準。
func rustTextHelpers(ast ProgramAst) []string {
	upper, lower := astUsesOp(ast, "upper"), astUsesOp(ast, "lower")
	if !upper && !lower {
		return nil
	}
	out := []string{
		"// " + caseTableNote + "每段是（起點、個數、位移），位移是 ±1 時每隔一個字元才有一個。",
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
