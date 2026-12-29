package alang

import (
	"fmt"
	"slices"
	"strconv"
	"strings"
	"unicode"
	"unicode/utf8"
)

// ---------- 非數值語意狀態層 AST（World / Entity / Fact / Rel / Lens / Thread / Handoff） ----------

// WorldAttr 描述實體在特定時間點（epoch）的符號屬性與來源標記。
type WorldAttr struct {
	Key   string `json:"key"`
	Value string `json:"value"`
	Since string `json:"since,omitempty"`
	Span  Span   `json:"-"`
}

// WorldEntity 描述世界中的具名實體（例如小說角色、系統微服務、工區或契約方）。
type WorldEntity struct {
	ID    string      `json:"id"`
	Kind  string      `json:"kind,omitempty"`
	Attrs []WorldAttr `json:"attrs,omitempty"`
	Span  Span        `json:"-"`
}

// WorldFact 描述世界中的符號事實與選配關鍵字（供 --audit-doc 偵測視角穿幫）。
type WorldFact struct {
	ID       string   `json:"id"`
	Summary  string   `json:"summary"`
	Keywords []string `json:"keywords,omitempty"`
	Units    []string `json:"units,omitempty"`
	Cooccur  []string `json:"cooccur,omitempty"`
	Since    string   `json:"since,omitempty"`
	Span     Span     `json:"-"`
}

// WorldRel 描述實體間的有向符號關係（例如 MentorOf elder_shen lin_mo）。
type WorldRel struct {
	Kind string `json:"kind"`
	From string `json:"from"`
	To   string `json:"to"`
	Note string `json:"note,omitempty"`
	Span Span   `json:"-"`
}

// WorldLens 描述特定主體的視角認知邊界：knows / suspects 與 blind_to 互斥，防止接手 AI 上帝視角穿幫。
type WorldLens struct {
	Entity   string   `json:"entity"`
	Knows    []string `json:"knows,omitempty"`
	Suspects []string `json:"suspects,omitempty"`
	BlindTo  []string `json:"blind_to,omitempty"`
	Span     Span     `json:"-"`
}

// WorldThread 描述伏筆、長期敘事線或跨班次口頭待辦承諾帳本。
type WorldThread struct {
	ID            string `json:"id"`
	Status        string `json:"status"` // planted | active | advanced | resolved | abandoned
	PlantedAt     string `json:"planted_at,omitempty"`
	MustResolveBy int64  `json:"must_resolve_by,omitempty"`
	HasDeadline   bool   `json:"has_deadline,omitempty"`
	Owner         string `json:"owner,omitempty"`
	Note          string `json:"note,omitempty"`
	Span          Span   `json:"-"`
}

// WorldKeepRule 鎖定交接期間不可吃書或篡改的實體屬性值；可選配 (until_resolved <thread>) 條件生命週期。
type WorldKeepRule struct {
	Entity        string `json:"entity"`
	Attr          string `json:"attr"`
	Expected      string `json:"expected"`
	UntilResolved string `json:"until_resolved,omitempty"`
	Span          Span   `json:"-"`
}

// WorldForbidRule 描述下一棒文稿或操作禁止出現的違規敘述與關鍵字；
// 支援 (sticky)、(until_resolved <thread>)、(unit ...)、(cooccur ...) 與 (audience internal|external)。
type WorldForbidRule struct {
	Description   string   `json:"description"`
	Code          string   `json:"code"`
	Keywords      []string `json:"keywords,omitempty"`
	Sticky        bool     `json:"sticky,omitempty"`
	UntilResolved string   `json:"until_resolved,omitempty"`
	Units         []string `json:"units,omitempty"`
	Cooccur       []string `json:"cooccur,omitempty"`
	Audience      string   `json:"audience,omitempty"`
	Span          Span     `json:"-"`
}

// WorldLeakRule 禁止指定實體在下一棒獲知其 blind_to 的事實。
type WorldLeakRule struct {
	Entity   string `json:"entity"`
	Fact     string `json:"fact"`
	Code     string `json:"code"`
	Audience string `json:"audience,omitempty"`
	Span     Span   `json:"-"`
}

// WorldRevealRule 宣告條件式揭露生命週期：(reveal <entity> <fact> (via <thread>))。
// 當 <thread> 於新版世界轉為 resolved 時，允許 <entity> 合法獲知 <fact> 而不需全域 --human-authorized。
type WorldRevealRule struct {
	Entity string `json:"entity"`
	Fact   string `json:"fact"`
	Thread string `json:"thread"`
	Span   Span   `json:"-"`
}

// WorldHandoff 綁定目標文件（如 chapters/ch16.md）的下一棒交接契約。
type WorldHandoff struct {
	ID          string            `json:"id"`
	Target      string            `json:"target,omitempty"`
	Goal        string            `json:"goal,omitempty"`
	MustAdvance []string          `json:"must_advance,omitempty"`
	MustKeep    []WorldKeepRule   `json:"must_keep,omitempty"`
	Forbids     []WorldForbidRule `json:"forbids,omitempty"`
	ForbidLeaks []WorldLeakRule   `json:"forbid_leaks,omitempty"`
	Reveals     []WorldRevealRule `json:"reveals,omitempty"`
	Span        Span              `json:"-"`
}

// WorldDecl 為頂層非數值語意狀態原語：(world <名稱> ...)。
type WorldDecl struct {
	Name       string            `json:"name"`
	Epoch      int64             `json:"epoch"`
	ParentHash string            `json:"parent_hash,omitempty"`
	Entities   []WorldEntity     `json:"entities,omitempty"`
	Facts      []WorldFact       `json:"facts,omitempty"`
	Rels       []WorldRel        `json:"rels,omitempty"`
	Lenses     []WorldLens       `json:"lenses,omitempty"`
	Threads    []WorldThread     `json:"threads,omitempty"`
	Forbids    []WorldForbidRule `json:"forbids,omitempty"`
	Reveals    []WorldRevealRule `json:"reveals,omitempty"`
	Handoffs   []WorldHandoff    `json:"handoffs,omitempty"`
	Span       Span              `json:"-"`
}

// ---------- Parser ----------

func parseKeywordsCSV(raw string) []string {
	var out []string
	for _, p := range strings.Split(raw, ",") {
		if t := strings.TrimSpace(p); t != "" {
			out = append(out, t)
		}
	}
	return out
}

func worldIdentOrStr(sx SExpr) (string, bool) {
	if sx.Kind == SAtom || sx.Kind == SStr {
		return sx.Str, true
	}
	return "", false
}

func parseWorldAudience(raw string, unit string, span Span, diags *[]Diagnostic) string {
	aud := strings.ToLower(strings.TrimSpace(raw))
	if aud != "internal" && aud != "external" {
		*diags = append(*diags, makeDiag("E_SYNTAX", unit, span, "無效的 audience 值："+raw, "僅允許 internal | external", "error", nil))
		return ""
	}
	return aud
}

func parseWorldReveal(item SExpr, unit string, diags *[]Diagnostic) (WorldRevealRule, bool) {
	if len(item.Items) < 4 {
		*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, `(reveal <entity> <fact> (via <thread>)) 格式錯誤`, `例如：(reveal seller buyer_true_max (via th_close_deal))`, "error", nil))
		return WorldRevealRule{}, false
	}
	ent, ok1 := worldIdentOrStr(item.Items[1])
	fc, ok2 := worldIdentOrStr(item.Items[2])
	if !ok1 || !ok2 {
		*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "reveal 的 entity 與 fact 必須是識別字或字串", "", "error", nil))
		return WorldRevealRule{}, false
	}
	var threadID string
	third := item.Items[3]
	if th, okH := headOf(third); okH && (th == "via" || th == "until_resolved") && len(third.Items) == 2 {
		if tv, okT := worldIdentOrStr(third.Items[1]); okT {
			threadID = tv
		}
	} else if tv, okT := worldIdentOrStr(third); okT {
		threadID = tv
	}
	if strings.TrimSpace(threadID) == "" {
		*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "(reveal <entity> <fact> (via <thread>)) 缺少目標 thread", "", "error", nil))
		return WorldRevealRule{}, false
	}
	return WorldRevealRule{
		Entity: ent,
		Fact:   strings.TrimPrefix(fc, "fact:"),
		Thread: threadID,
		Span:   item.Span,
	}, true
}

func parseWorldForbidClause(items []SExpr, span Span, unit, defaultCode string, defaultSticky bool, diags *[]Diagnostic) (WorldForbidRule, bool) {
	if len(items) < 2 {
		*diags = append(*diags, makeDiag("E_SYNTAX", unit, span, `(forbid "<禁止事項>" ["<錯誤碼>"] [(keywords "詞1,詞2")] [(sticky)] [(until_resolved <thread>)] [(unit "...")] [(cooccur "...")] [(audience internal|external)]) 格式錯誤`, "", "error", nil))
		return WorldForbidRule{}, false
	}
	desc, okD := worldIdentOrStr(items[1])
	if !okD {
		return WorldForbidRule{}, false
	}
	fb := WorldForbidRule{
		Description: desc,
		Code:        defaultCode,
		Sticky:      defaultSticky,
		Span:        span,
	}
	for _, extra := range items[2:] {
		if extra.Kind == SStr {
			fb.Code = extra.Str
			continue
		}
		if extra.Kind == SAtom && extra.Str == "sticky" {
			fb.Sticky = true
			continue
		}
		eh, okE := headOf(extra)
		if !okE {
			continue
		}
		switch eh {
		case "keywords":
			for _, kwItem := range extra.Items[1:] {
				if kw, okKw := worldIdentOrStr(kwItem); okKw {
					fb.Keywords = append(fb.Keywords, parseKeywordsCSV(kw)...)
				}
			}
		case "sticky":
			fb.Sticky = true
		case "until_resolved":
			if len(extra.Items) == 2 {
				if tv, okT := worldIdentOrStr(extra.Items[1]); okT {
					fb.UntilResolved = tv
				}
			} else {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, extra.Span, "(until_resolved <thread>) 需要 1 個 thread 名稱", "", "error", nil))
			}
		case "unit", "units":
			for _, uItem := range extra.Items[1:] {
				if uv, okU := worldIdentOrStr(uItem); okU {
					fb.Units = append(fb.Units, parseKeywordsCSV(uv)...)
				}
			}
		case "cooccur":
			for _, cItem := range extra.Items[1:] {
				if cv, okC := worldIdentOrStr(cItem); okC {
					fb.Cooccur = append(fb.Cooccur, parseKeywordsCSV(cv)...)
				}
			}
		case "audience":
			if len(extra.Items) == 2 {
				if av, okA := worldIdentOrStr(extra.Items[1]); okA {
					fb.Audience = parseWorldAudience(av, unit, extra.Span, diags)
				}
			} else {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, extra.Span, "(audience internal|external) 需要 1 個參數", "", "error", nil))
			}
		}
	}
	if defaultSticky {
		fb.Sticky = true
	}
	return fb, true
}

func parseWorld(form SExpr, ast *ProgramAst, diags *[]Diagnostic) {
	if len(form.Items) < 2 || (form.Items[1].Kind != SAtom && form.Items[1].Kind != SStr) {
		*diags = append(*diags, makeDiag("E_SYNTAX", "top", form.Span, "(world <名稱> ...) 缺少名稱", `例如：(world chronicles (epoch 1) ...)`, "error", nil))
		return
	}
	unit := form.Items[1].Str
	w := WorldDecl{Name: unit, Epoch: 1, ParentHash: "genesis", Span: form.Span}

	for _, item := range form.Items[2:] {
		h, ok := headOf(item)
		if !ok {
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "world 內每個子句必須是 (關鍵字 ...)", "可用子句：epoch / parent / entity / fact / rel / lens / thread / handoff", "error", nil))
			continue
		}
		switch h {
		case "epoch":
			if len(item.Items) != 2 || item.Items[1].Kind != SNum {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "(epoch <非負整數>) 格式錯誤", "例如：(epoch 15)", "error", nil))
			} else {
				w.Epoch = item.Items[1].Num
			}
		case "parent", "parent_hash":
			if len(item.Items) != 2 || (item.Items[1].Kind != SStr && item.Items[1].Kind != SAtom) {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, `(parent "<識別或雜湊>") 格式錯誤`, `例如：(parent "ch14")`, "error", nil))
			} else {
				w.ParentHash = item.Items[1].Str
			}
		case "entity":
			if len(item.Items) < 2 {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "(entity <id> (kind ...) (attr ...) ...) 缺少實體 ID", "", "error", nil))
				continue
			}
			eid, okID := worldIdentOrStr(item.Items[1])
			if !okID {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Items[1].Span, "entity ID 必須是識別字或字串", "", "error", nil))
				continue
			}
			ent := WorldEntity{ID: eid, Span: item.Span}
			for _, sub := range item.Items[2:] {
				sh, okS := headOf(sub)
				if !okS {
					*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, "entity 內子句格式錯誤", "", "error", nil))
					continue
				}
				switch sh {
				case "kind":
					if len(sub.Items) != 2 {
						*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, "(kind <類型>) 需要 1 個參數", "", "error", nil))
					} else if kv, okK := worldIdentOrStr(sub.Items[1]); okK {
						ent.Kind = kv
					}
				case "attr", "state":
					if sh == "state" && len(sub.Items) >= 2 && sub.Items[1].Kind == SList {
						// 相容巢狀 (state (k "v") ...) 寫法
						for _, pair := range sub.Items[1:] {
							if pair.Kind == SList && len(pair.Items) >= 2 {
								ak, okA := worldIdentOrStr(pair.Items[0])
								av, okV := worldIdentOrStr(pair.Items[1])
								if okA && okV {
									ent.Attrs = append(ent.Attrs, WorldAttr{Key: ak, Value: av, Span: pair.Span})
								}
							}
						}
						continue
					}
					if len(sub.Items) < 3 {
						*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, `(attr <鍵> "<值>" [(since "<標記>")]) 格式錯誤`, "", "error", nil))
						continue
					}
					ak, okA := worldIdentOrStr(sub.Items[1])
					av, okV := worldIdentOrStr(sub.Items[2])
					if !okA || !okV {
						*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, "attr 鍵值必須是識別字或字串", "", "error", nil))
						continue
					}
					at := WorldAttr{Key: ak, Value: av, Span: sub.Span}
					for _, opt := range sub.Items[3:] {
						oh, okO := headOf(opt)
						if okO && oh == "since" && len(opt.Items) == 2 {
							if sv, okSv := worldIdentOrStr(opt.Items[1]); okSv {
								at.Since = sv
							}
						}
					}
					ent.Attrs = append(ent.Attrs, at)
				default:
					*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, "entity 內不認得 "+sh, "可用子句：kind / attr / state", "error", nil))
				}
			}
			w.Entities = append(w.Entities, ent)

		case "fact":
			if len(item.Items) < 3 {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, `(fact <fact_id> "<摘要>" [(keywords "詞1,詞2")] [(since "...")]) 格式錯誤`, "", "error", nil))
				continue
			}
			fid, okF := worldIdentOrStr(item.Items[1])
			sum, okSum := worldIdentOrStr(item.Items[2])
			if !okF || !okSum {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "fact ID 與摘要必須是識別字或字串", "", "error", nil))
				continue
			}
			fc := WorldFact{ID: fid, Summary: sum, Span: item.Span}
			for _, opt := range item.Items[3:] {
				oh, okO := headOf(opt)
				if !okO || len(opt.Items) < 2 {
					continue
				}
				switch oh {
				case "keywords":
					for _, kwItem := range opt.Items[1:] {
						if kw, okKw := worldIdentOrStr(kwItem); okKw {
							fc.Keywords = append(fc.Keywords, parseKeywordsCSV(kw)...)
						}
					}
				case "unit", "units":
					for _, uItem := range opt.Items[1:] {
						if uv, okU := worldIdentOrStr(uItem); okU {
							fc.Units = append(fc.Units, parseKeywordsCSV(uv)...)
						}
					}
				case "cooccur":
					for _, cItem := range opt.Items[1:] {
						if cv, okC := worldIdentOrStr(cItem); okC {
							fc.Cooccur = append(fc.Cooccur, parseKeywordsCSV(cv)...)
						}
					}
				case "since":
					if sv, okSv := worldIdentOrStr(opt.Items[1]); okSv {
						fc.Since = sv
					}
				}
			}
			w.Facts = append(w.Facts, fc)

		case "rel":
			if len(item.Items) < 4 {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, `(rel <關係名> <來源實體> <目標實體> [(note "...")]) 格式錯誤`, "", "error", nil))
				continue
			}
			rk, ok1 := worldIdentOrStr(item.Items[1])
			rf, ok2 := worldIdentOrStr(item.Items[2])
			rt, ok3 := worldIdentOrStr(item.Items[3])
			if !ok1 || !ok2 || !ok3 {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "rel 參數必須是識別字或字串", "", "error", nil))
				continue
			}
			rel := WorldRel{Kind: rk, From: rf, To: rt, Span: item.Span}
			for _, opt := range item.Items[4:] {
				oh, okO := headOf(opt)
				if okO && oh == "note" && len(opt.Items) == 2 && opt.Items[1].Kind == SStr {
					rel.Note = opt.Items[1].Str
				}
			}
			w.Rels = append(w.Rels, rel)

		case "lens", "epistemic_view":
			if len(item.Items) < 2 {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "(lens <entity_id> (knows ...) (suspects ...) (blind_to ...)) 格式錯誤", "", "error", nil))
				continue
			}
			eid, okE := worldIdentOrStr(item.Items[1])
			if !okE {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Items[1].Span, "lens 實體名格式錯誤", "", "error", nil))
				continue
			}
			ln := WorldLens{Entity: eid, Span: item.Span}
			for _, sub := range item.Items[2:] {
				sh, okS := headOf(sub)
				if !okS {
					continue
				}
				var ids []string
				for _, arg := range sub.Items[1:] {
					if v, okV := worldIdentOrStr(arg); okV {
						ids = append(ids, strings.TrimPrefix(v, "fact:"))
					}
				}
				switch sh {
				case "knows":
					ln.Knows = append(ln.Knows, ids...)
				case "suspects":
					ln.Suspects = append(ln.Suspects, ids...)
				case "blind_to":
					ln.BlindTo = append(ln.BlindTo, ids...)
				default:
					*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, "lens 內不認得 "+sh, "可用子句：knows / suspects / blind_to", "error", nil))
				}
			}
			w.Lenses = append(w.Lenses, ln)

		case "thread":
			if len(item.Items) < 2 {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "(thread <id> (status planted|active|advanced|resolved|abandoned) ...) 格式錯誤", "", "error", nil))
				continue
			}
			tid, okT := worldIdentOrStr(item.Items[1])
			if !okT {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Items[1].Span, "thread ID 格式錯誤", "", "error", nil))
				continue
			}
			th := WorldThread{ID: tid, Status: "active", Span: item.Span}
			for _, sub := range item.Items[2:] {
				sh, okS := headOf(sub)
				if !okS || len(sub.Items) < 2 {
					continue
				}
				switch sh {
				case "status":
					if sv, okV := worldIdentOrStr(sub.Items[1]); okV {
						th.Status = sv
					}
				case "planted_at":
					if sv, okV := worldIdentOrStr(sub.Items[1]); okV {
						th.PlantedAt = sv
					}
				case "must_resolve_by", "deadline_epoch":
					if sub.Items[1].Kind == SNum {
						th.MustResolveBy = sub.Items[1].Num
						th.HasDeadline = true
					} else {
						*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, "("+sh+" <整數epoch>) 需要整數", "", "error", nil))
					}
				case "owner":
					if sv, okV := worldIdentOrStr(sub.Items[1]); okV {
						th.Owner = sv
					}
				case "note", "pledge":
					if sv, okV := worldIdentOrStr(sub.Items[1]); okV {
						th.Note = sv
					}
				default:
					*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, "thread 內不認得 "+sh, "可用子句：status / planted_at / must_resolve_by / owner / note", "error", nil))
				}
			}
			w.Threads = append(w.Threads, th)

		case "handoff", "intent":
			if len(item.Items) < 2 {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "(handoff <id> ...) 缺少名稱", "", "error", nil))
				continue
			}
			hid, okH := worldIdentOrStr(item.Items[1])
			if !okH {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Items[1].Span, "handoff 名稱格式錯誤", "", "error", nil))
				continue
			}
			ho := WorldHandoff{ID: hid, Span: item.Span}
			for _, sub := range item.Items[2:] {
				sh, okS := headOf(sub)
				if !okS {
					continue
				}
				switch sh {
				case "target", "target_doc":
					if len(sub.Items) == 2 {
						if sv, okV := worldIdentOrStr(sub.Items[1]); okV {
							ho.Target = sv
						}
					}
				case "goal":
					if len(sub.Items) == 2 {
						if sv, okV := worldIdentOrStr(sub.Items[1]); okV {
							ho.Goal = sv
						}
					}
				case "must_advance":
					for _, a := range sub.Items[1:] {
						if sv, okV := worldIdentOrStr(a); okV {
							ho.MustAdvance = append(ho.MustAdvance, sv)
						}
					}
				case "must_keep":
					if len(sub.Items) >= 3 {
						lhs, ok1 := worldIdentOrStr(sub.Items[1])
						val, ok2 := worldIdentOrStr(sub.Items[2])
						ent, attr, hasDot := strings.Cut(lhs, ".")
						if ok1 && ok2 && hasDot && ent != "" && attr != "" {
							kp := WorldKeepRule{Entity: ent, Attr: attr, Expected: val, Span: sub.Span}
							for _, extra := range sub.Items[3:] {
								if eh, okE := headOf(extra); okE && eh == "until_resolved" && len(extra.Items) == 2 {
									if tv, okT := worldIdentOrStr(extra.Items[1]); okT {
										kp.UntilResolved = tv
									}
								} else {
									*diags = append(*diags, makeDiag("E_SYNTAX", unit, extra.Span, "must_keep 僅支援選配子句 (until_resolved <thread>)", "", "error", nil))
								}
							}
							ho.MustKeep = append(ho.MustKeep, kp)
						} else {
							*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, `(must_keep <entity>.<attr> "<預期值>" [(until_resolved <thread>)]) 格式錯誤`, `例如：(must_keep lin_mo.physical_state "left_arm_fractured")`, "error", nil))
						}
					} else {
						*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, `(must_keep <entity>.<attr> "<預期值>") 至少需要 2 個參數`, "", "error", nil))
					}
				case "forbid":
					defaultCode := fmt.Sprintf("E_%s_FORBID_%d", sanitizeAutoCodeIdent(hid), len(ho.Forbids)+1)
					if fb, okFB := parseWorldForbidClause(sub.Items, sub.Span, unit, defaultCode, false, diags); okFB {
						ho.Forbids = append(ho.Forbids, fb)
					}

				case "forbid_leak":
					if len(sub.Items) < 3 {
						*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, `(forbid_leak <entity_id> <fact_id> ["<錯誤碼>"] [(audience internal|external)]) 格式錯誤`, "", "error", nil))
						continue
					}
					ent, ok1 := worldIdentOrStr(sub.Items[1])
					fc, ok2 := worldIdentOrStr(sub.Items[2])
					if !ok1 || !ok2 {
						continue
					}
					code := fmt.Sprintf("E_%s_LEAK_%d", sanitizeAutoCodeIdent(hid), len(ho.ForbidLeaks)+1)
					aud := ""
					for _, extra := range sub.Items[3:] {
						if extra.Kind == SStr {
							code = extra.Str
						} else if eh, okE := headOf(extra); okE && eh == "audience" && len(extra.Items) == 2 {
							if av, okA := worldIdentOrStr(extra.Items[1]); okA {
								aud = parseWorldAudience(av, unit, extra.Span, diags)
							}
						}
					}
					ho.ForbidLeaks = append(ho.ForbidLeaks, WorldLeakRule{Entity: ent, Fact: strings.TrimPrefix(fc, "fact:"), Code: code, Audience: aud, Span: sub.Span})

				case "reveal":
					if rv, okRV := parseWorldReveal(sub, unit, diags); okRV {
						ho.Reveals = append(ho.Reveals, rv)
					}

				default:
					*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, "handoff 內不認得 "+sh, "可用子句：target / goal / must_advance / must_keep / forbid / forbid_leak / reveal", "error", nil))
				}
			}
			w.Handoffs = append(w.Handoffs, ho)

		case "forbid":
			defaultCode := fmt.Sprintf("E_%s_FORBID_%d", sanitizeAutoCodeIdent(unit), len(w.Forbids)+1)
			if fb, okFB := parseWorldForbidClause(item.Items, item.Span, unit, defaultCode, true, diags); okFB {
				w.Forbids = append(w.Forbids, fb)
			}

		case "reveal":
			if rv, okRV := parseWorldReveal(item, unit, diags); okRV {
				w.Reveals = append(w.Reveals, rv)
			}

		default:
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "world 內不認得 "+h, "可用子句：epoch / parent / entity / fact / rel / lens / thread / forbid / reveal / handoff", "error", nil))
		}
	}

	ast.Worlds = append(ast.Worlds, w)
}

// ---------- 零 Z3 毫秒級符號靜態驗證 ----------

func validThreadStatus(s string) bool {
	switch s {
	case "planted", "active", "advanced", "resolved", "abandoned":
		return true
	}
	return false
}

// VerifyWorlds 針對所有 (world ...) 執行毫秒級關係與視角靜態驗證（無需數值算術或 Z3）。
func VerifyWorlds(ast *ProgramAst) []Diagnostic {
	var diags []Diagnostic
	worldSeen := map[string]bool{}

	for _, w := range ast.Worlds {
		if worldSeen[w.Name] {
			diags = append(diags, makeDiag("E_WORLD_DUPLICATE_ID", w.Name, w.Span, "重複的 world 名稱 "+w.Name, "", "error", nil))
			continue
		}
		worldSeen[w.Name] = true

		entities := map[string]map[string]string{}
		for _, e := range w.Entities {
			if _, dup := entities[e.ID]; dup {
				diags = append(diags, makeDiag("E_WORLD_DUPLICATE_ID", w.Name, e.Span, "重複的 entity ID："+e.ID, "", "error", nil))
				continue
			}
			attrMap := map[string]string{}
			for _, a := range e.Attrs {
				attrMap[a.Key] = a.Value
			}
			entities[e.ID] = attrMap
		}

		facts := map[string]WorldFact{}
		for _, f := range w.Facts {
			if _, dup := facts[f.ID]; dup {
				diags = append(diags, makeDiag("E_WORLD_DUPLICATE_ID", w.Name, f.Span, "重複的 fact ID："+f.ID, "", "error", nil))
				continue
			}
			facts[f.ID] = f
		}

		threads := map[string]WorldThread{}
		for _, th := range w.Threads {
			if _, dup := threads[th.ID]; dup {
				diags = append(diags, makeDiag("E_WORLD_DUPLICATE_ID", w.Name, th.Span, "重複的 thread ID："+th.ID, "", "error", nil))
				continue
			}
			if !validThreadStatus(th.Status) {
				diags = append(diags, makeDiag("E_SYNTAX", w.Name, th.Span, "無效的 thread status："+th.Status, "僅允許 planted | active | advanced | resolved | abandoned", "error", nil))
			}
			if th.Owner != "" {
				if _, ok := entities[th.Owner]; !ok {
					diags = append(diags, makeDiag("E_WORLD_UNKNOWN_REF", w.Name, th.Span, "thread "+th.ID+" 的 owner 引用未宣告實體 "+th.Owner, "", "error", nil))
				}
			}
			if th.HasDeadline && th.MustResolveBy < w.Epoch && th.Status != "resolved" && th.Status != "abandoned" {
				diags = append(diags, makeDiag("E_WORLD_THREAD_OVERDUE", w.Name, th.Span,
					fmt.Sprintf("伏筆／待辦 %s 已逾期（must_resolve_by=%d < epoch=%d），狀態仍為 %s", th.ID, th.MustResolveBy, w.Epoch, th.Status),
					"請於本章收束並更新 (status resolved) 或顯式標記 (status abandoned)", "error",
					map[string]any{"thread": th.ID, "deadline_epoch": th.MustResolveBy, "current_epoch": w.Epoch, "status": th.Status}))
			}
			threads[th.ID] = th
		}

		for _, r := range w.Rels {
			if _, ok := entities[r.From]; !ok {
				diags = append(diags, makeDiag("E_WORLD_UNKNOWN_REF", w.Name, r.Span, "rel "+r.Kind+" 引用未宣告來源實體 "+r.From, "", "error", nil))
			}
			if _, ok := entities[r.To]; !ok {
				diags = append(diags, makeDiag("E_WORLD_UNKNOWN_REF", w.Name, r.Span, "rel "+r.Kind+" 引用未宣告目標實體 "+r.To, "", "error", nil))
			}
		}

		lensByEntity := map[string]WorldLens{}
		for _, ln := range w.Lenses {
			if _, dup := lensByEntity[ln.Entity]; dup {
				// R9 (CRYPTO-12)：禁止同一實體重複宣告 lens，防止以第二個空 lens 覆寫 knows 繞過洩漏檢查
				diags = append(diags, makeDiag("E_WORLD_DUPLICATE_ID", w.Name, ln.Span, "重複的 lens 實體定義："+ln.Entity, "每個實體在同一 epoch 僅能宣告一個 lens，請合併 knows / suspects / blind_to", "error", nil))
				continue
			}
			if _, ok := entities[ln.Entity]; !ok {
				diags = append(diags, makeDiag("E_WORLD_UNKNOWN_REF", w.Name, ln.Span, "lens 引用未宣告實體 "+ln.Entity, "", "error", nil))
			}
			knownOrSus := map[string]string{}
			for _, f := range ln.Knows {
				if _, ok := facts[f]; !ok {
					diags = append(diags, makeDiag("E_WORLD_UNKNOWN_REF", w.Name, ln.Span, "lens "+ln.Entity+" knows 引用未宣告事實 "+f, "", "error", nil))
				}
				knownOrSus[f] = "knows"
			}
			for _, f := range ln.Suspects {
				if _, ok := facts[f]; !ok {
					diags = append(diags, makeDiag("E_WORLD_UNKNOWN_REF", w.Name, ln.Span, "lens "+ln.Entity+" suspects 引用未宣告事實 "+f, "", "error", nil))
				}
				if _, exists := knownOrSus[f]; !exists {
					knownOrSus[f] = "suspects"
				}
			}
			for _, f := range ln.BlindTo {
				if _, ok := facts[f]; !ok {
					diags = append(diags, makeDiag("E_WORLD_UNKNOWN_REF", w.Name, ln.Span, "lens "+ln.Entity+" blind_to 引用未宣告事實 "+f, "", "error", nil))
				}
				if prevState, clash := knownOrSus[f]; clash {
					diags = append(diags, makeDiag("E_WORLD_EPISTEMIC_CONFLICT", w.Name, ln.Span,
						fmt.Sprintf("實體 %s 的視角矛盾：事實 %s 同時出現在 %s 與 blind_to", ln.Entity, f, prevState),
						"同一實體在同一 epoch 不可既知道／懷疑某事實又對其 blind_to，請擇一保留", "error",
						map[string]any{"entity": ln.Entity, "fact": f, "conflict": []string{prevState, "blind_to"}}))
				}
			}
			lensByEntity[ln.Entity] = ln
		}

		for _, fb := range w.Forbids {
			if fb.UntilResolved != "" {
				if _, ok := threads[fb.UntilResolved]; !ok {
					diags = append(diags, makeDiag("E_WORLD_UNKNOWN_REF", w.Name, fb.Span, "world forbid until_resolved 引用未宣告 thread "+fb.UntilResolved, "", "error", nil))
				}
			}
		}
		for _, rv := range w.Reveals {
			if _, ok := entities[rv.Entity]; !ok {
				diags = append(diags, makeDiag("E_WORLD_UNKNOWN_REF", w.Name, rv.Span, "reveal 引用未宣告實體 "+rv.Entity, "", "error", nil))
			}
			if _, ok := facts[rv.Fact]; !ok {
				diags = append(diags, makeDiag("E_WORLD_UNKNOWN_REF", w.Name, rv.Span, "reveal 引用未宣告事實 "+rv.Fact, "", "error", nil))
			}
			if _, ok := threads[rv.Thread]; !ok {
				diags = append(diags, makeDiag("E_WORLD_UNKNOWN_REF", w.Name, rv.Span, "reveal via 引用未宣告 thread "+rv.Thread, "", "error", nil))
			}
		}

		for _, ho := range w.Handoffs {
			for _, tid := range ho.MustAdvance {
				th, ok := threads[tid]
				if !ok {
					diags = append(diags, makeDiag("E_WORLD_UNKNOWN_REF", w.Name, ho.Span, "handoff "+ho.ID+" must_advance 引用未宣告 thread "+tid, "", "error", nil))
					continue
				}
				if th.Status == "resolved" || th.Status == "abandoned" {
					diags = append(diags, makeDiag("E_WORLD_HANDOFF_CONFLICT", w.Name, ho.Span,
						fmt.Sprintf("handoff %s 要求推進已結案的 thread %s（status=%s）", ho.ID, tid, th.Status),
						"請從 must_advance 移除已結案的伏筆或待辦", "error", nil))
				}
			}
			for _, kp := range ho.MustKeep {
				if kp.UntilResolved != "" {
					if _, ok := threads[kp.UntilResolved]; !ok {
						diags = append(diags, makeDiag("E_WORLD_UNKNOWN_REF", w.Name, kp.Span, "handoff must_keep until_resolved 引用未宣告 thread "+kp.UntilResolved, "", "error", nil))
					}
				}
				attrMap, ok := entities[kp.Entity]
				if !ok {
					diags = append(diags, makeDiag("E_WORLD_UNKNOWN_REF", w.Name, kp.Span, "handoff must_keep 引用未宣告實體 "+kp.Entity, "", "error", nil))
					continue
				}
				actual, exists := attrMap[kp.Attr]
				if !exists || actual != kp.Expected {
					diags = append(diags, makeDiag("E_WORLD_HANDOFF_CONFLICT", w.Name, kp.Span,
						fmt.Sprintf("handoff must_keep 要求 %s.%s=%q，但目前狀態為 %q", kp.Entity, kp.Attr, kp.Expected, actual),
						"請同步修正 entity 屬性或更新 must_keep 預期值", "error", nil))
				}
			}
			for _, fb := range ho.Forbids {
				if fb.UntilResolved != "" {
					if _, ok := threads[fb.UntilResolved]; !ok {
						diags = append(diags, makeDiag("E_WORLD_UNKNOWN_REF", w.Name, fb.Span, "handoff forbid until_resolved 引用未宣告 thread "+fb.UntilResolved, "", "error", nil))
					}
				}
			}
			for _, rv := range ho.Reveals {
				if _, ok := entities[rv.Entity]; !ok {
					diags = append(diags, makeDiag("E_WORLD_UNKNOWN_REF", w.Name, rv.Span, "handoff reveal 引用未宣告實體 "+rv.Entity, "", "error", nil))
				}
				if _, ok := facts[rv.Fact]; !ok {
					diags = append(diags, makeDiag("E_WORLD_UNKNOWN_REF", w.Name, rv.Span, "handoff reveal 引用未宣告事實 "+rv.Fact, "", "error", nil))
				}
				if _, ok := threads[rv.Thread]; !ok {
					diags = append(diags, makeDiag("E_WORLD_UNKNOWN_REF", w.Name, rv.Span, "handoff reveal via 引用未宣告 thread "+rv.Thread, "", "error", nil))
				}
			}
			for _, lk := range ho.ForbidLeaks {
				if _, ok := entities[lk.Entity]; !ok {
					diags = append(diags, makeDiag("E_WORLD_UNKNOWN_REF", w.Name, lk.Span, "handoff forbid_leak 引用未宣告實體 "+lk.Entity, "", "error", nil))
					continue
				}
				if _, ok := facts[lk.Fact]; !ok {
					diags = append(diags, makeDiag("E_WORLD_UNKNOWN_REF", w.Name, lk.Span, "handoff forbid_leak 引用未宣告事實 "+lk.Fact, "", "error", nil))
					continue
				}
				if ln, ok := lensByEntity[lk.Entity]; ok && slices.Contains(ln.Knows, lk.Fact) {
					diags = append(diags, makeDiag("W_REDUNDANT_LEAK_GUARD", w.Name, lk.Span,
						fmt.Sprintf("實體 %s 已經 knows %s，forbid_leak 防護已失效", lk.Entity, lk.Fact),
						"請移除已失效的 forbid_leak 或確認該實體應維持 blind_to", "warning", nil))
				}
			}
		}
	}

	return diags
}

// ---------- 跨代世界演化檢查（防止失憶、吃書與視角穿幫） ----------

type WorldEvolutionViolation struct {
	Code    string `json:"code"`
	Message string `json:"message"`
}

type WorldEvolutionReport struct {
	Ok         bool                      `json:"ok"`
	World      string                    `json:"world"`
	OldEpoch   int64                     `json:"old_epoch"`
	NewEpoch   int64                     `json:"new_epoch"`
	Violations []WorldEvolutionViolation `json:"violations,omitempty"`
	Changes    []string                  `json:"changes,omitempty"`
}

func findWorldInAst(ast ProgramAst, name string) (WorldDecl, bool) {
	if len(ast.Worlds) == 0 {
		return WorldDecl{}, false
	}
	if strings.TrimSpace(name) == "" {
		return ast.Worlds[0], true
	}
	for _, w := range ast.Worlds {
		if w.Name == name {
			return w, true
		}
	}
	return WorldDecl{}, false
}

type worldForbidEntry struct {
	rule      WorldForbidRule
	topLevel  bool
	handoffID string
}

func worldThreadResolvedInTransition(oldThreads, newThreads map[string]WorldThread, threadID string) bool {
	if strings.TrimSpace(threadID) == "" {
		return false
	}
	if _, existedInOld := oldThreads[threadID]; !existedInOld {
		return false
	}
	nt, ok := newThreads[threadID]
	return ok && nt.Status == "resolved"
}

func worldKeywordSet(kws []string) map[string]bool {
	out := make(map[string]bool, len(kws))
	for _, kw := range kws {
		nk := normalizeAuditDocText(kw)
		if nk != "" {
			out[nk] = true
		} else if lk := strings.ToLower(strings.TrimSpace(kw)); lk != "" {
			out[lk] = true
		}
	}
	return out
}

func worldFoldedTokenSet(tokens []string) map[string]bool {
	out := make(map[string]bool, len(tokens))
	for _, tok := range tokens {
		ft := foldAuditTextPreservePunct(tok)
		if ft != "" {
			out[ft] = true
		}
	}
	return out
}

func worldForbidPreservesStrength(oldFb WorldForbidRule, oldPersistent bool, cand worldForbidEntry) (bool, string) {
	// 1. 不可從頂層／sticky 降級為非 sticky handoff 禁令（封堵兩步降級再刪除繞過）
	if oldPersistent && !cand.topLevel && !cand.rule.Sticky {
		return false, "禁令從頂層／sticky 降級為非 sticky handoff 禁令"
	}
	// 2. 關鍵字集合不可縮減（允許補充新關鍵字，禁止刪除既有關鍵字）
	if len(oldFb.Keywords) > 0 {
		newSet := worldKeywordSet(cand.rule.Keywords)
		for _, okw := range oldFb.Keywords {
			nk := normalizeAuditDocText(okw)
			if nk == "" {
				nk = strings.ToLower(strings.TrimSpace(okw))
			}
			if nk != "" && !newSet[nk] {
				return false, fmt.Sprintf("禁令關鍵字 %q 遭刪減", okw)
			}
		}
	}
	// 3. 不可對原本永久禁令事後偷加 until_resolved，亦不可更換成其他 thread（收緊為永久 "" 允許）
	if oldFb.UntilResolved == "" && cand.rule.UntilResolved != "" {
		return false, fmt.Sprintf("永久禁令遭事後附加 (until_resolved %s)", cand.rule.UntilResolved)
	}
	if oldFb.UntilResolved != "" && cand.rule.UntilResolved != "" && cand.rule.UntilResolved != oldFb.UntilResolved {
		return false, fmt.Sprintf("禁令 until_resolved 條件從 %s 遭竄改為 %s", oldFb.UntilResolved, cand.rule.UntilResolved)
	}
	// 4. 不可事後新增或縮減 unit / cooccur 限制（空集合代表最嚴格的無條件觸發）
	if len(oldFb.Units) == 0 && len(cand.rule.Units) > 0 {
		return false, "無單位限制之禁令遭事後縮限 unit 範圍"
	}
	if len(oldFb.Units) > 0 && len(cand.rule.Units) > 0 {
		newUnits := worldFoldedTokenSet(cand.rule.Units)
		for _, u := range oldFb.Units {
			if fu := foldAuditTextPreservePunct(u); fu != "" && !newUnits[fu] {
				return false, fmt.Sprintf("禁令 unit %q 遭移除", u)
			}
		}
	}
	if len(oldFb.Cooccur) == 0 && len(cand.rule.Cooccur) > 0 {
		return false, "無共現限制之禁令遭事後縮限 cooccur 範圍"
	}
	if len(oldFb.Cooccur) > 0 && len(cand.rule.Cooccur) > 0 {
		newCo := worldFoldedTokenSet(cand.rule.Cooccur)
		for _, c := range oldFb.Cooccur {
			if fc := foldAuditTextPreservePunct(c); fc != "" && !newCo[fc] {
				return false, fmt.Sprintf("禁令 cooccur %q 遭移除", c)
			}
		}
	}
	// 5. 不可縮限受眾（"" 代表全部受眾，不可降為僅 internal 或僅 external）
	oldAud := strings.ToLower(strings.TrimSpace(oldFb.Audience))
	newAud := strings.ToLower(strings.TrimSpace(cand.rule.Audience))
	if oldAud == "" && newAud != "" {
		return false, fmt.Sprintf("全受眾禁令遭縮限為 audience=%s", newAud)
	}
	if oldAud != "" && newAud != "" && newAud != oldAud {
		return false, fmt.Sprintf("禁令受眾從 %s 遭竄改為 %s", oldAud, newAud)
	}
	return true, ""
}

// EvolveWorld 比對相鄰兩代 (world ...) 的語意連續性，攔截伏筆遺忘、屬性吃書、禁令兩步弱化、
// epoch 倒退、未授權 abandoned 與違規視角洩漏；並支援 (until_resolved <thread>) 與 (reveal ... (via <thread>)) 條件生命週期。
func EvolveWorld(oldSrc, newSrc, worldName string, humanAuthorized bool) (WorldEvolutionReport, error) {
	oldRes := Compile(oldSrc, CompileOptions{Z3: false, Strict: false})
	if !oldRes.Ok {
		return WorldEvolutionReport{}, fmt.Errorf("old world source compile failed: %s", firstDiagMsg(oldRes.Diagnostics))
	}
	newRes := Compile(newSrc, CompileOptions{Z3: false, Strict: false})
	if !newRes.Ok {
		return WorldEvolutionReport{}, fmt.Errorf("new world source compile failed: %s", firstDiagMsg(newRes.Diagnostics))
	}
	oldW, okOld := findWorldInAst(oldRes.Ast, worldName)
	if !okOld {
		return WorldEvolutionReport{}, fmt.Errorf("world %q not found in old source", worldName)
	}
	newW, okNew := findWorldInAst(newRes.Ast, oldW.Name)
	if !okNew {
		return WorldEvolutionReport{}, fmt.Errorf("world %q not found in new source", oldW.Name)
	}

	rep := WorldEvolutionReport{
		Ok:       true,
		World:    oldW.Name,
		OldEpoch: oldW.Epoch,
		NewEpoch: newW.Epoch,
	}

	// R9 (CRYPTO-12 Bypass #3)：禁止未經人類授權將 world epoch 倒退（例如 2 -> 1）
	if newW.Epoch < oldW.Epoch && !humanAuthorized {
		rep.Ok = false
		rep.Violations = append(rep.Violations, WorldEvolutionViolation{
			Code:    "E_WORLD_EPOCH_DOWNGRADE",
			Message: fmt.Sprintf("world %s 未經授權不得將 epoch 從 %d 倒退至 %d", oldW.Name, oldW.Epoch, newW.Epoch),
		})
	}

	mustAdvanceSet := map[string]bool{}
	for _, ho := range oldW.Handoffs {
		for _, tid := range ho.MustAdvance {
			mustAdvanceSet[tid] = true
		}
	}

	oldThreads := map[string]WorldThread{}
	for _, th := range oldW.Threads {
		oldThreads[th.ID] = th
	}
	newThreads := map[string]WorldThread{}
	for _, th := range newW.Threads {
		newThreads[th.ID] = th
	}
	for _, oldTh := range oldW.Threads {
		if oldTh.Status == "resolved" || oldTh.Status == "abandoned" {
			continue
		}
		nt, exists := newThreads[oldTh.ID]
		if !exists {
			rep.Ok = false
			rep.Violations = append(rep.Violations, WorldEvolutionViolation{
				Code:    "E_WORLD_THREAD_DROPPED",
				Message: fmt.Sprintf("未結案伏筆／待辦 %s（原狀態 %s）在新版 epoch %d 憑空消失", oldTh.ID, oldTh.Status, newW.Epoch),
			})
			continue
		}
		if nt.Status != oldTh.Status {
			rep.Changes = append(rep.Changes, fmt.Sprintf("thread %s: %s -> %s", oldTh.ID, oldTh.Status, nt.Status))
		}
		// R9 (CRYPTO-12 Bypass #4)：禁止未經授權將進行中／已埋設伏筆標為 abandoned 棄坑
		if nt.Status == "abandoned" && !humanAuthorized {
			rep.Ok = false
			rep.Violations = append(rep.Violations, WorldEvolutionViolation{
				Code:    "E_WORLD_UNAUTHORIZED_ABANDON",
				Message: fmt.Sprintf("未結案伏筆／待辦 %s（原狀態 %s）未經授權不得於 epoch %d 轉為 abandoned", oldTh.ID, oldTh.Status, newW.Epoch),
			})
			continue
		}
		if nt.Status != "resolved" && nt.Status != "abandoned" && !humanAuthorized {
			if oldTh.HasDeadline && (!nt.HasDeadline || nt.MustResolveBy > oldTh.MustResolveBy) {
				rep.Ok = false
				rep.Violations = append(rep.Violations, WorldEvolutionViolation{
					Code:    "E_WORLD_DEADLINE_POSTPONED",
					Message: fmt.Sprintf("未結案伏筆／待辦 %s 原定 deadline epoch=%d，未經授權不得於 epoch %d 延後或移除期限", oldTh.ID, oldTh.MustResolveBy, newW.Epoch),
				})
			}
			if mustAdvanceSet[oldTh.ID] && oldTh.Status != "planted" && nt.Status == "planted" {
				rep.Ok = false
				rep.Violations = append(rep.Violations, WorldEvolutionViolation{
					Code:    "E_WORLD_THREAD_REGRESSED",
					Message: fmt.Sprintf("受 must_advance 約束之 thread %s 原狀態為 %s，未經授權不得倒退回 planted", oldTh.ID, oldTh.Status),
				})
			}
		}
	}

	// 檢查上一代 handoff 的 must_keep、forbid 與 forbid_leak 是否在下一代被違反
	newEntAttrs := map[string]map[string]string{}
	for _, e := range newW.Entities {
		m := map[string]string{}
		for _, a := range e.Attrs {
			m[a.Key] = a.Value
		}
		newEntAttrs[e.ID] = m
	}

	// R9 (CRYPTO-12 Bypass #2)：縱深防禦偵測並合併重複 lens，防止第二個空 lens 覆蓋 knows
	newLensByEnt := map[string]WorldLens{}
	seenNewLens := map[string]bool{}
	for _, ln := range newW.Lenses {
		if seenNewLens[ln.Entity] {
			rep.Ok = false
			rep.Violations = append(rep.Violations, WorldEvolutionViolation{
				Code:    "E_WORLD_DUPLICATE_LENS",
				Message: fmt.Sprintf("world %s 新版 epoch %d 對實體 %s 重複宣告 lens", oldW.Name, newW.Epoch, ln.Entity),
			})
			merged := newLensByEnt[ln.Entity]
			merged.Knows = append(merged.Knows, ln.Knows...)
			merged.Suspects = append(merged.Suspects, ln.Suspects...)
			merged.BlindTo = append(merged.BlindTo, ln.BlindTo...)
			newLensByEnt[ln.Entity] = merged
			continue
		}
		seenNewLens[ln.Entity] = true
		newLensByEnt[ln.Entity] = ln
	}

	newForbidsByCode := map[string][]worldForbidEntry{}
	newForbidsByDesc := map[string][]worldForbidEntry{}
	newHandoffIDs := map[string]bool{}
	for _, fb := range newW.Forbids {
		ent := worldForbidEntry{rule: fb, topLevel: true}
		if fb.Code != "" {
			newForbidsByCode[fb.Code] = append(newForbidsByCode[fb.Code], ent)
		}
		if fb.Description != "" {
			newForbidsByDesc[fb.Description] = append(newForbidsByDesc[fb.Description], ent)
		}
	}
	for _, ho := range newW.Handoffs {
		newHandoffIDs[ho.ID] = true
		for _, fb := range ho.Forbids {
			ent := worldForbidEntry{rule: fb, topLevel: false, handoffID: ho.ID}
			if fb.Code != "" {
				newForbidsByCode[fb.Code] = append(newForbidsByCode[fb.Code], ent)
			}
			if fb.Description != "" {
				newForbidsByDesc[fb.Description] = append(newForbidsByDesc[fb.Description], ent)
			}
		}
	}

	checkForbidPreserved := func(fb WorldForbidRule, oldPersistent bool, scopeLabel string) {
		// 條件生命週期：(until_resolved <thread>) 且該 thread 於本代正式轉為 resolved -> 合法退場
		if fb.UntilResolved != "" && worldThreadResolvedInTransition(oldThreads, newThreads, fb.UntilResolved) {
			rep.Changes = append(rep.Changes, fmt.Sprintf("forbid %s retired: thread %s resolved", fb.Code, fb.UntilResolved))
			return
		}
		if humanAuthorized {
			return
		}
		var cands []worldForbidEntry
		if fb.Code != "" {
			cands = newForbidsByCode[fb.Code]
		} else if fb.Description != "" {
			cands = newForbidsByDesc[fb.Description]
		}
		if len(cands) == 0 {
			rep.Ok = false
			rep.Violations = append(rep.Violations, WorldEvolutionViolation{
				Code:    "E_WORLD_FORBID_DROPPED",
				Message: fmt.Sprintf("%s宣告之禁令 %q (%s) 在新版 epoch %d 被靜默刪除", scopeLabel, fb.Description, fb.Code, newW.Epoch),
			})
			return
		}
		var lastReason string
		for _, cand := range cands {
			ok, reason := worldForbidPreservesStrength(fb, oldPersistent, cand)
			if ok {
				return
			}
			lastReason = reason
		}
		rep.Ok = false
		rep.Violations = append(rep.Violations, WorldEvolutionViolation{
			Code:    "E_WORLD_FORBID_WEAKENED",
			Message: fmt.Sprintf("%s宣告之禁令 %q (%s) 在新版 epoch %d 遭弱化（%s）", scopeLabel, fb.Description, fb.Code, newW.Epoch, lastReason),
		})
	}

	for _, fb := range oldW.Forbids {
		checkForbidPreserved(fb, true, fmt.Sprintf("world %s ", oldW.Name))
	}

	// 僅採信上一代（oldW）既有宣告之 (reveal <entity> <fact> (via <thread>))，防範新版自簽 reveal 偷渡洩漏
	oldRevealThreads := map[[2]string][]string{}
	for _, rv := range oldW.Reveals {
		key := [2]string{rv.Entity, rv.Fact}
		oldRevealThreads[key] = append(oldRevealThreads[key], rv.Thread)
	}
	for _, ho := range oldW.Handoffs {
		for _, rv := range ho.Reveals {
			key := [2]string{rv.Entity, rv.Fact}
			oldRevealThreads[key] = append(oldRevealThreads[key], rv.Thread)
		}
	}

	for _, ho := range oldW.Handoffs {
		for _, fb := range ho.Forbids {
			// 若該 forbid 標記為 (sticky)，或新版沿用同一個 handoff ID，則強制檢核保留與強度
			if !fb.Sticky && !newHandoffIDs[ho.ID] {
				continue
			}
			checkForbidPreserved(fb, fb.Sticky, fmt.Sprintf("上一代 handoff %s ", ho.ID))
		}
		for _, kp := range ho.MustKeep {
			actual := ""
			if m, ok := newEntAttrs[kp.Entity]; ok {
				actual = m[kp.Attr]
			}
			if actual != kp.Expected {
				if kp.UntilResolved != "" && worldThreadResolvedInTransition(oldThreads, newThreads, kp.UntilResolved) {
					rep.Changes = append(rep.Changes, fmt.Sprintf("must_keep %s.%s released: thread %s resolved (%q -> %q)", kp.Entity, kp.Attr, kp.UntilResolved, kp.Expected, actual))
					continue
				}
				if !humanAuthorized {
					rep.Ok = false
					rep.Violations = append(rep.Violations, WorldEvolutionViolation{
						Code:    "E_WORLD_CONTINUITY_BROKEN",
						Message: fmt.Sprintf("上一代 handoff %s 鎖定 %s.%s=%q，但新版 epoch %d 吃書改為 %q", ho.ID, kp.Entity, kp.Attr, kp.Expected, newW.Epoch, actual),
					})
				}
			}
		}
		for _, lk := range ho.ForbidLeaks {
			if ln, ok := newLensByEnt[lk.Entity]; ok && slices.Contains(ln.Knows, lk.Fact) {
				revealedVia := ""
				for _, tid := range oldRevealThreads[[2]string{lk.Entity, lk.Fact}] {
					if worldThreadResolvedInTransition(oldThreads, newThreads, tid) {
						revealedVia = tid
						break
					}
				}
				if revealedVia != "" {
					rep.Changes = append(rep.Changes, fmt.Sprintf("reveal %s knows %s authorized via resolved thread %s", lk.Entity, lk.Fact, revealedVia))
					continue
				}
				if !humanAuthorized {
					rep.Ok = false
					rep.Violations = append(rep.Violations, WorldEvolutionViolation{
						Code:    "E_WORLD_EPISTEMIC_LEAK",
						Message: fmt.Sprintf("上一代 handoff %s 禁止 %s 獲知事實 %s（%s），但新版視角已標為 knows", ho.ID, lk.Entity, lk.Fact, lk.Code),
					})
				}
			}
		}
	}

	return rep, nil
}

func firstDiagMsg(diags []Diagnostic) string {
	for _, d := range diags {
		if d.Severity == "error" {
			return d.Code + ": " + d.Message
		}
	}
	if len(diags) > 0 {
		return diags[0].Code + ": " + diags[0].Message
	}
	return "unknown error"
}

// kangxiRadicalsNFKC 對應 Unicode U+2F00..U+2FD5 全部 214 個康熙部首之標準 NFKC 漢字。
var kangxiRadicalsNFKC = []rune("一丨丶丿乙亅二亠人儿入八冂冖冫几凵刀力勹匕匚匸十卜卩厂厶又口囗土士夂夊夕大女子宀寸小尢尸屮山巛工己巾干幺广廴廾弋弓彐彡彳心戈戶手支攴文斗斤方无日曰月木欠止歹殳毋比毛氏气水火爪父爻爿片牙牛犬玄玉瓜瓦甘生用田疋疒癶白皮皿目矛矢石示禸禾穴立竹米糸缶网羊羽老而耒耳聿肉臣自至臼舌舛舟艮色艸虍虫血行衣襾見角言谷豆豕豸貝赤走足身車辛辰辵邑酉釆里金長門阜隶隹雨靑非面革韋韭音頁風飛食首香馬骨高髟鬥鬯鬲鬼魚鳥鹵鹿麥麻黃黍黑黹黽鼎鼓鼠鼻齊齒龍龜龠")

// s2tPairs 提供零外部依賴之確定性簡體→繁體折疊對照表（涵蓋數字、工程、財務、契約、安全與敘事常用簡體字）。
var s2tPairs = []string{
	// 數字與大寫金額
	"万萬", "亿億", "两兩", "贰貳", "叁參", "陆陸",
	// 高頻動詞／副詞／連詞
	"调調", "宽寬", "预預", "删刪", "减減", "严嚴", "启啟", "动動", "挂掛", "锁鎖",
	"绕繞", "过過", "违違", "规規", "标標", "进進", "场場", "压壓", "浇澆",
	"筑築", "检檢", "验驗", "测測", "报報", "图圖", "书書", "记記", "录錄", "账帳",
	"帐帳", "伪偽", "长長", "师師", "实實", "为為", "后後", "双雙", "满滿", "钥鑰",
	"开開", "关關", "闭閉", "区區", "电電", "线線", "机機", "车車", "桥橋", "楼樓",
	"层層", "墙牆", "顶頂", "桩樁", "运運", "装裝", "换換", "变變", "总總", "计計",
	"额額", "单單", "数數", "质質", "级級", "类類", "项項", "号號", "码碼", "证證",
	"权權", "责責", "无無", "没沒", "决決", "应應", "该該", "须須", "请請", "让讓",
	"给給", "对對", "与與", "从從", "来來", "经經", "还還", "这這", "个個", "们們",
	"会會", "发發", "现現", "时時", "间間", "点點", "体體", "处處", "确確", "认認",
	"许許", "资資", "档檔", "绝絕", "险險", "损損", "伤傷", "备備", "设設", "厂廠",
	"业業", "监監", "买買", "卖賣", "隐隱", "瞒瞞", "泄洩", "内內", "谈談", "协協",
	"议議", "诺諾", "赔賠", "偿償", "罚罰", "汇匯", "转轉", "税稅", "润潤", "专專",
	"统統", "临臨", "弃棄", "并並", "仅僅", "虽雖", "却卻", "则則", "将將", "于於",
	"网網", "库庫", "凭憑", "据據", "盘盤", "仓倉", "货貨", "补補", "贴貼", "撑撐",
	"脚腳", "鹰鷹", "缆纜", "阀閥", "倾傾", "缝縫", "渗滲", "护護", "栏欄", "带帶",
	"绳繩", "钩鉤", "闸閘", "断斷", "复復", "错錯", "误誤", "维維", "养養", "钢鋼",
	"价價", "签簽", "审審", "风風", "铁鐵", "铜銅", "铝鋁", "钻鑽", "铲鏟", "锤錘",
	"钉釘", "销銷", "钱錢", "银銀", "钟鐘", "链鏈", "铸鑄", "锻鍛", "镇鎮", "门門",
	"问問", "闪閃", "闯闖", "闲閒", "闷悶", "阅閱", "阳陽", "阴陰", "阶階", "随隨",
	"难難", "雾霧", "静靜", "页頁", "顺順", "顾顧", "顿頓", "颁頒", "领領", "颇頗",
	"频頻", "题題", "飞飛", "饭飯", "饮飲", "饰飾", "馆館", "马馬", "驳駁", "驻駐",
	"驾駕", "驶駛", "骗騙", "骤驟", "鱼魚", "鲜鮮", "鸟鳥", "鸣鳴", "黄黃", "齐齊",
	"齿齒", "龄齡", "龙龍", "龟龜", "听聽", "闻聞", "说說", "话話", "见見", "视視",
	"觉覺", "观觀", "选選", "择擇", "达達", "远遠", "连連", "续續", "终終", "结結",
	"约約", "纳納", "红紅", "绿綠", "蓝藍", "传傳", "伦倫", "伟偉", "侧側", "侦偵",
	"储儲", "优優", "兴興", "况況", "冻凍", "净淨", "击擊", "划劃", "创創", "剂劑",
	"剑劍", "剥剝", "剧劇", "劝勸", "办辦", "务務", "励勵", "劲勁", "劳勞", "势勢",
	"医醫", "华華", "卫衛", "厅廳", "历歷", "厉厲", "厌厭", "县縣", "参參", "叙敘",
	"叠疊", "叶葉", "吨噸", "员員", "响響", "唤喚", "喷噴", "嘱囑", "团團", "园園",
	"围圍", "国國", "圆圓", "圣聖", "坏壞", "块塊", "坚堅", "坝壩", "坠墜", "垒壘",
	"执執", "声聲", "壳殼", "够夠", "头頭", "夸誇", "夹夾", "夺奪", "奋奮", "奖獎",
	"学學", "宁寧", "宪憲", "宫宮", "宾賓", "寻尋", "导導", "寿壽", "尘塵", "尝嘗",
	"尽盡", "届屆", "属屬", "屡屢", "岁歲", "岗崗", "岛島", "岭嶺", "峡峽", "币幣",
	"帮幫", "广廣", "庄莊", "庆慶", "废廢", "异異", "张張", "弯彎", "弹彈", "强強",
	"归歸", "当當", "彻徹", "径徑", "态態", "怀懷", "恶惡", "惊驚", "惯慣", "愿願",
	"战戰", "扩擴", "扫掃", "扬揚", "扰擾", "抛拋", "抢搶", "担擔", "拟擬", "拥擁",
	"拨撥", "挡擋", "挤擠", "挥揮", "搅攪", "携攜", "摄攝", "摆擺", "摊攤", "敌敵",
	"旧舊", "显顯", "晓曉", "暂暫", "术術", "杀殺", "杂雜", "条條", "极極", "构構",
	"枪槍", "栈棧", "树樹", "样樣", "梦夢", "横橫", "欢歡", "残殘", "毁毀", "毕畢",
	"气氣", "汉漢", "汤湯", "沟溝", "沥瀝", "浊濁", "济濟", "浓濃", "浅淺", "浆漿",
	"涂塗", "润潤", "涨漲", "温溫", "湾灣", "湿濕", "溃潰", "滞滯", "滤濾", "滥濫",
	"灭滅", "灯燈", "灵靈", "灾災", "炉爐", "炼煉", "烂爛", "烟煙", "烧燒", "热熱",
	"营營", "爱愛", "牵牽", "牺犧", "状狀", "犹猶", "独獨", "狭狹", "狱獄", "猎獵",
	"献獻", "环環", "琐瑣", "画畫", "畅暢", "疗療", "疯瘋", "瘫癱", "盖蓋", "盗盜",
	"众眾", "睁睜", "瞩矚", "矿礦", "砖磚", "砾礫", "础礎", "硕碩", "碱鹼", "碍礙",
	"礼禮", "离離", "种種", "积積", "称稱", "稳穩", "穷窮", "窃竊", "窜竄", "竞競",
	"笔筆", "筛篩", "筹籌", "简簡", "节節", "范範", "荐薦", "荣榮", "药藥", "获獲",
	"艺藝", "苏蘇", "虚虛", "蚀蝕", "衬襯", "裤褲", "袭襲", "览覽", "触觸", "订訂",
	"讨討", "训訓", "讯訊", "讲講", "论論", "访訪", "评評", "识識", "诉訴", "诊診",
	"词詞", "译譯", "试試", "诚誠", "询詢", "详詳", "语語", "诸諸", "读讀", "课課",
	"谁誰", "谋謀", "谓謂", "谢謝", "谨謹", "谱譜", "贝貝", "负負", "贡貢", "财財",
	"贤賢", "败敗", "购購", "贯貫", "贵貴", "贷貸", "贸貿", "费費", "贺賀", "贿賄",
	"赁賃", "赏賞", "赖賴", "赚賺", "赛賽", "赞讚", "赠贈", "赢贏", "赶趕", "趋趨",
	"跃躍", "践踐", "踪蹤", "轨軌", "军軍", "软軟", "轮輪", "轻輕", "载載", "较較",
	"辅輔", "辆輛", "辈輩", "辉輝", "辑輯", "输輸", "辖轄", "辞辭", "辩辯", "边邊",
	"迁遷", "迈邁", "迟遲", "迹跡", "递遞", "逻邏", "遗遺", "邻鄰", "邮郵", "酿釀",
	"释釋", "鉴鑑", "针針", "铺鋪", "锅鍋", "锈鏽", "锋鋒", "锐銳", "锚錨", "键鍵",
	"锯鋸", "镀鍍", "镜鏡", "队隊", "阵陣", "际際", "颜顏", "额額", "颗顆", "飘飄",
	"饱飽", "饲飼", "饼餅", "饿餓", "驱驅", "骑騎", "级級", "纪紀", "纯純", "纲綱",
	"纵縱", "纷紛", "纸紙", "纹紋", "纺紡", "练練", "组組", "细細", "织織", "绍紹",
	"绑綁", "绘繪", "络絡", "继繼", "绩績", "绪緒", "综綜", "缓緩", "编編", "缩縮",
	"缴繳", "罗羅", "罢罷", "义義", "习習", "联聯", "聪聰", "肃肅", "肤膚", "胀脹",
	"胁脅", "胆膽", "胜勝", "脉脈", "胶膠", "脑腦", "脱脫", "脸臉", "腾騰", "举舉",
	"舰艦", "舱艙",
}

var s2tRuneMap = func() map[rune]rune {
	m := make(map[rune]rune, len(s2tPairs))
	for _, pair := range s2tPairs {
		rs := []rune(pair)
		if len(rs) == 2 && rs[0] != rs[1] {
			m[rs[0]] = rs[1]
		}
	}
	return m
}()

func toHalfwidthRune(r rune) rune {
	if r == '\u3000' || r == '\u00A0' || (r >= 0x2000 && r <= 0x200A) || r == '\u202F' || r == '\u205F' {
		return ' '
	}
	if r >= 0xFF01 && r <= 0xFF5E {
		return r - 0xFEE0
	}
	return r
}

// foldAuditRuneNFKC 執行 R10 (CRYPTO-13) 純 Go 確定性正規化：
// 僅移除 Unicode Cf 不可見格式字元（\u200B / \uFEFF / \u200D 等），完整保留所有標點，
// 並執行 NFKC 相容折疊（全形、數學粗斜體字母數字、康熙部首、上標/圓圈數字）與簡→繁折疊。
func foldAuditRuneNFKC(r rune) (string, bool) {
	if unicode.Is(unicode.Cf, r) {
		return "", false
	}
	switch {
	case r == '\u3000' || r == '\u00A0' || (r >= 0x2000 && r <= 0x200A) || r == '\u202F' || r == '\u205F':
		return " ", true
	case r >= 0xFF01 && r <= 0xFF5E:
		return string(unicode.ToLower(r - 0xFEE0)), true
	case r >= 0x1D400 && r <= 0x1D6A3:
		// Unicode Mathematical Alphanumeric Symbols (Bold/Italic/Script/Fraktur/Double-struck/Sans/Mono Latin)
		return string(rune('a' + (r-0x1D400)%26)), true
	case r >= 0x1D7CE && r <= 0x1D7FF:
		// Unicode Mathematical Bold / Double-Struck / Sans / Monospace Digits
		return string(rune('0' + (r-0x1D7CE)%10)), true
	case r >= 0x2F00 && r <= 0x2FD5:
		// Kangxi Radicals -> 標準 CJK 統一表意文字
		mapped := kangxiRadicalsNFKC[r-0x2F00]
		if tr, ok := s2tRuneMap[mapped]; ok {
			mapped = tr
		}
		return string(mapped), true
	case r == 0x00B2:
		return "2", true
	case r == 0x00B3:
		return "3", true
	case r == 0x00B9:
		return "1", true
	case r == 0x2070 || r == 0x2080 || r == 0x24EA:
		return "0", true
	case r >= 0x2074 && r <= 0x2079:
		return string(rune('0' + (r - 0x2070))), true
	case r >= 0x2081 && r <= 0x2089:
		return string(rune('0' + (r - 0x2080))), true
	case r >= 0x2460 && r <= 0x2468:
		return string(rune('1' + (r - 0x2460))), true
	case r >= 0x24F5 && r <= 0x24FD:
		return string(rune('1' + (r - 0x24F5))), true
	case r >= 0x2776 && r <= 0x277E:
		return string(rune('1' + (r - 0x2776))), true
	case r >= 0x2780 && r <= 0x2788:
		return string(rune('1' + (r - 0x2780))), true
	case r >= 0x278A && r <= 0x2792:
		return string(rune('1' + (r - 0x278A))), true
	case r == 0x2102:
		return "c", true
	case r >= 0x210B && r <= 0x210E:
		return "h", true
	case r == 0x2115:
		return "n", true
	case r == 0x2119:
		return "p", true
	case r == 0x211A:
		return "q", true
	case r == 0x211D:
		return "r", true
	case r == 0x2124:
		return "z", true
	case r == 0xFB00:
		return "ff", true
	case r == 0xFB01:
		return "fi", true
	case r == 0xFB02:
		return "fl", true
	case r == 0xFB03:
		return "ffi", true
	case r == 0xFB04:
		return "ffl", true
	}
	lr := unicode.ToLower(r)
	if tr, ok := s2tRuneMap[lr]; ok {
		lr = tr
	}
	return string(lr), true
}

// s2tPhraseReplacer 處理簡繁一對多歧義詞彙（例如「准」在繁體中保留於核准／不准，而标准／准备折疊為準）。
var s2tPhraseReplacer = strings.NewReplacer(
	"标准", "標準",
	"准备", "準備",
	"精准", "精準",
	"水准", "水準",
	"基准", "基準",
	"准确", "準確",
	"准时", "準時",
)

// foldAuditTextPreservePunct 執行 Cf 清除 + NFKC + 簡繁折疊 + 數字千分位逗號清除，完整保留標點與原始數字／單位字元。
func foldAuditTextPreservePunct(raw string) string {
	raw = s2tPhraseReplacer.Replace(raw)
	var folded []rune
	folded = make([]rune, 0, len(raw))
	for _, r := range raw {
		if s, keep := foldAuditRuneNFKC(r); keep {
			folded = append(folded, []rune(s)...)
		}
	}
	noComma := make([]rune, 0, len(folded))
	for i, r := range folded {
		if r == ',' && i > 0 && i+1 < len(folded) && folded[i-1] >= '0' && folded[i-1] <= '9' && folded[i+1] >= '0' && folded[i+1] <= '9' {
			continue
		}
		noComma = append(noComma, r)
	}
	return string(noComma)
}

func chineseDigitVal(r rune) (int64, bool) {
	switch r {
	case '零', '〇':
		return 0, true
	case '一', '壹':
		return 1, true
	case '二', '貳', '兩':
		return 2, true
	case '三', '參':
		return 3, true
	case '四', '肆':
		return 4, true
	case '五', '伍':
		return 5, true
	case '六', '陸':
		return 6, true
	case '七', '柒':
		return 7, true
	case '八', '捌':
		return 8, true
	case '九', '玖':
		return 9, true
	default:
		return 0, false
	}
}

func chineseUnitVal(r rune) (int64, bool) {
	switch r {
	case '十', '拾':
		return 10, true
	case '百', '佰':
		return 100, true
	case '千', '仟':
		return 1000, true
	case '萬':
		return 10000, true
	case '億':
		return 100000000, true
	default:
		return 0, false
	}
}

func isChineseNumeralRune(r rune) bool {
	if _, ok := chineseDigitVal(r); ok {
		return true
	}
	_, ok := chineseUnitVal(r)
	return ok
}

// parseChineseNumeralSpan 將確定性中文數字片段（如 "九千五百"、"一萬二"、"兩萬六千五"、"十二"）轉為阿拉伯整數。
// R10 修復：非零尾數不再誤清 lastUnit，且「一萬二」不重複加總，確保 一萬二->12000、兩萬六千五->26500、一萬零二->10002。
func parseChineseNumeralSpan(runes []rune) (int64, bool) {
	if len(runes) == 0 {
		return 0, false
	}
	// 副詞「千萬」（無前導數字，如「千萬不可」）保留原文不當作數字 10000000
	if len(runes) == 2 && runes[0] == '千' && runes[1] == '萬' {
		return 0, false
	}
	hasUnit := false
	for _, r := range runes {
		if _, ok := chineseUnitVal(r); ok {
			hasUnit = true
			break
		}
	}
	if !hasUnit {
		// 單字如 "一" / "兩" 不強行轉換以免干擾日常詞彙；兩位以上純中文數字如 "九五零零" 才轉
		if len(runes) < 2 {
			return 0, false
		}
		var acc int64
		for _, r := range runes {
			d, ok := chineseDigitVal(r)
			if !ok {
				return 0, false
			}
			acc = acc*10 + d
		}
		return acc, true
	}

	var total int64
	var section int64
	var currDigit int64 = -1
	var lastUnit int64
	var sawZero bool
	for _, r := range runes {
		if d, ok := chineseDigitVal(r); ok {
			if d == 0 {
				sawZero = true
				lastUnit = 0
				currDigit = -1
			} else {
				currDigit = d
			}
			continue
		}
		u, ok := chineseUnitVal(r)
		if !ok {
			return 0, false
		}
		if u >= 10000 {
			if currDigit >= 0 {
				section += currDigit
				currDigit = -1
			}
			if section == 0 {
				section = 1
			}
			total += section * u
			section = 0
			lastUnit = u
			sawZero = false
		} else {
			d := currDigit
			if d < 0 {
				d = 1 // 支援 "十二"、"十"
			}
			section += d * u
			currDigit = -1
			lastUnit = u
			sawZero = false
		}
	}
	if currDigit >= 0 {
		// 口語省位進位："一萬二" -> 12000，"兩萬六千五" -> 26500，"兩千五" -> 2500，"三百五" -> 350；
		// 若前有顯式「零」（如 "一萬零二" -> 10002），則不套用省位進位。
		if lastUnit >= 100 && currDigit > 0 && !sawZero {
			section += currDigit * (lastUnit / 10)
		} else {
			section += currDigit
		}
	}
	return total + section, true
}

// parseArabicChineseUnit 展開混合阿拉伯數字＋「萬／億」（例如 "1.2萬" -> "12000"、"2.65萬" -> "26500"）。
func parseArabicChineseUnit(runes []rune, start int) (string, int, bool) {
	if start >= len(runes) || runes[start] < '0' || runes[start] > '9' {
		return "", 0, false
	}
	i := start
	for i < len(runes) && runes[i] >= '0' && runes[i] <= '9' {
		i++
	}
	intPart := string(runes[start:i])
	fracPart := ""
	if i < len(runes) && runes[i] == '.' && i+1 < len(runes) && runes[i+1] >= '0' && runes[i+1] <= '9' {
		dotStart := i + 1
		i = dotStart
		for i < len(runes) && runes[i] >= '0' && runes[i] <= '9' {
			i++
		}
		fracPart = string(runes[dotStart:i])
	}
	j := i
	for j < len(runes) && runes[j] == ' ' {
		j++
	}
	if j >= len(runes) {
		return "", 0, false
	}
	pow := 0
	switch runes[j] {
	case '萬':
		pow = 4
	case '億':
		pow = 8
	default:
		return "", 0, false
	}
	digits := intPart + fracPart
	if len(fracPart) <= pow {
		padded := digits + strings.Repeat("0", pow-len(fracPart))
		trimmed := strings.TrimLeft(padded, "0")
		if trimmed == "" {
			trimmed = "0"
		}
		return trimmed, j + 1 - start, true
	}
	shift := len(intPart) + pow
	whole := strings.TrimLeft(digits[:shift], "0")
	if whole == "" {
		whole = "0"
	}
	rem := strings.TrimRight(digits[shift:], "0")
	if rem == "" {
		return whole, j + 1 - start, true
	}
	return whole + "." + rem, j + 1 - start, true
}

type auditNormText struct {
	folded        string
	foldedRunes   []rune
	norm          string
	normOrigStart []int // norm 每個 rune 對應 foldedRunes 之起始索引
	normOrigEnd   []int // norm 每個 rune 對應 foldedRunes 之結束索引（不含）
}

func normalizeAuditDocWithMap(raw string) auditNormText {
	folded := foldAuditTextPreservePunct(raw)
	foldedRunes := []rune(folded)

	var sb strings.Builder
	sb.Grow(len(folded))
	origStart := make([]int, 0, len(foldedRunes))
	origEnd := make([]int, 0, len(foldedRunes))

	appendMapped := func(s string, fStart, fEnd int) {
		for _, r := range s {
			sb.WriteRune(r)
			origStart = append(origStart, fStart)
			origEnd = append(origEnd, fEnd)
		}
	}

	for i := 0; i < len(foldedRunes); {
		if foldedRunes[i] == ' ' && ((i > 0 && unicode.Is(unicode.Han, foldedRunes[i-1])) || (i+1 < len(foldedRunes) && unicode.Is(unicode.Han, foldedRunes[i+1]))) {
			i++
			continue
		}
		if foldedRunes[i] >= '0' && foldedRunes[i] <= '9' {
			if expanded, consumed, ok := parseArabicChineseUnit(foldedRunes, i); ok {
				appendMapped(expanded, i, i+consumed)
				i += consumed
				continue
			}
		}
		if isChineseNumeralRune(foldedRunes[i]) {
			j := i + 1
			for j < len(foldedRunes) && isChineseNumeralRune(foldedRunes[j]) {
				j++
			}
			if val, ok := parseChineseNumeralSpan(foldedRunes[i:j]); ok {
				appendMapped(strconv.FormatInt(val, 10), i, j)
			} else {
				for k := i; k < j; k++ {
					appendMapped(string(foldedRunes[k]), k, k+1)
				}
			}
			i = j
			continue
		}
		appendMapped(string(foldedRunes[i]), i, i+1)
		i++
	}

	return auditNormText{
		folded:        folded,
		foldedRunes:   foldedRunes,
		norm:          sb.String(),
		normOrigStart: origStart,
		normOrigEnd:   origEnd,
	}
}

// normalizeAuditDocText 執行零 LLM、100% 確定性文字正規化（V11 + R10）：
// 僅清除 Unicode Cf 不可見字元、NFKC + 簡繁折疊（保留標點）、移除千分位逗號、並將中文／萬億數字詞轉成阿拉伯數字。
func normalizeAuditDocText(raw string) string {
	return normalizeAuditDocWithMap(raw).norm
}

// ---------- 極簡 AI 喚醒導航卡與文稿防穿幫稽核 ----------

// FormatWorldLens 輸出 < 250 tokens 的極簡交接導航卡，供下一棒無記憶 AI 立即接手且不跑偏。
func FormatWorldLens(w WorldDecl, actorFilter string, compact bool) string {
	var sb strings.Builder
	fmt.Fprintf(&sb, "# LENS world=%s e%d parent=%s\n", w.Name, w.Epoch, w.ParentHash)

	factMap := map[string]WorldFact{}
	for _, f := range w.Facts {
		factMap[f.ID] = f
	}

	// 當指定 --actor 時，除目標角色本身外，同時保留 HANDOFF 依賴（must_keep/forbid_leak）與直接關聯實體，避免喚醒卡漏掉關鍵上下文
	relevantEntities := map[string]bool{}
	if actorFilter != "" {
		relevantEntities[actorFilter] = true
		for _, ho := range w.Handoffs {
			for _, kp := range ho.MustKeep {
				if kp.Entity != "" {
					relevantEntities[kp.Entity] = true
				}
			}
			for _, lk := range ho.ForbidLeaks {
				if lk.Entity != "" {
					relevantEntities[lk.Entity] = true
				}
			}
		}
		for _, rel := range w.Rels {
			if rel.From == actorFilter && rel.To != "" {
				relevantEntities[rel.To] = true
			}
			if rel.To == actorFilter && rel.From != "" {
				relevantEntities[rel.From] = true
			}
		}
	}

	if len(w.Entities) > 0 {
		var entLines []string
		for _, e := range w.Entities {
			if actorFilter != "" && !relevantEntities[e.ID] {
				continue
			}
			var parts []string
			for _, a := range e.Attrs {
				parts = append(parts, fmt.Sprintf("%s=%s", a.Key, a.Value))
			}
			kindTag := ""
			if e.Kind != "" {
				kindTag = "(" + e.Kind + ")"
			}
			entLines = append(entLines, fmt.Sprintf("  %s%s: %s\n", e.ID, kindTag, strings.Join(parts, ", ")))
		}
		if len(entLines) > 0 {
			sb.WriteString("ENTITIES:\n")
			for _, line := range entLines {
				sb.WriteString(line)
			}
		}
	}

	if len(w.Facts) > 0 {
		sb.WriteString("FACTS:\n")
		for _, f := range w.Facts {
			if f.Summary != "" {
				fmt.Fprintf(&sb, "  %s: %s\n", f.ID, f.Summary)
			} else {
				fmt.Fprintf(&sb, "  %s\n", f.ID)
			}
		}
	}

	if len(w.Rels) > 0 {
		var relLines []string
		for _, rel := range w.Rels {
			if actorFilter != "" && !relevantEntities[rel.From] && !relevantEntities[rel.To] {
				continue
			}
			note := ""
			if rel.Note != "" {
				note = " ; " + rel.Note
			}
			relLines = append(relLines, fmt.Sprintf("  %s: %s -> %s%s\n", rel.Kind, rel.From, rel.To, note))
		}
		if len(relLines) > 0 {
			sb.WriteString("RELATIONS:\n")
			for _, line := range relLines {
				sb.WriteString(line)
			}
		}
	}

	if len(w.Lenses) > 0 {
		var lensLines []string
		for _, ln := range w.Lenses {
			if actorFilter != "" && ln.Entity != actorFilter {
				continue
			}
			if len(ln.Knows) > 0 {
				lensLines = append(lensLines, fmt.Sprintf("  %s KNOWS: %s\n", ln.Entity, strings.Join(ln.Knows, ", ")))
			}
			if len(ln.Suspects) > 0 {
				lensLines = append(lensLines, fmt.Sprintf("  %s SUSPECTS: %s\n", ln.Entity, strings.Join(ln.Suspects, ", ")))
			}
			if len(ln.BlindTo) > 0 {
				var blindDescs []string
				for _, fid := range ln.BlindTo {
					if !compact {
						if f, ok := factMap[fid]; ok && f.Summary != "" {
							blindDescs = append(blindDescs, fid+"("+f.Summary+")")
							continue
						}
					}
					blindDescs = append(blindDescs, fid)
				}
				lensLines = append(lensLines, fmt.Sprintf("  %s BLIND_TO [!DO_NOT_LEAK]: %s\n", ln.Entity, strings.Join(blindDescs, ", ")))
			}
		}
		if len(lensLines) > 0 {
			sb.WriteString("EPISTEMIC_LENS:\n")
			for _, line := range lensLines {
				sb.WriteString(line)
			}
		}
	}

	if len(w.Threads) > 0 {
		sb.WriteString("OPEN_THREADS:\n")
		for _, th := range w.Threads {
			if th.Status == "resolved" || th.Status == "abandoned" {
				continue
			}
			dl := ""
			if th.HasDeadline {
				dl = fmt.Sprintf(" due<=e%d", th.MustResolveBy)
			}
			note := ""
			if th.Note != "" {
				note = " ; " + th.Note
			}
			fmt.Fprintf(&sb, "  %s [%s%s]%s\n", th.ID, th.Status, dl, note)
		}
	}

	for _, fb := range w.Forbids {
		extra := ""
		if fb.UntilResolved != "" {
			extra = " (until_resolved " + fb.UntilResolved + ")"
		}
		sb.WriteString("WORLD_FORBID [" + fb.Code + "]" + extra + ": " + fb.Description + "\n")
	}
	for _, rv := range w.Reveals {
		fmt.Fprintf(&sb, "WORLD_REVEAL: %s may learn %s via %s\n", rv.Entity, rv.Fact, rv.Thread)
	}

	for _, ho := range w.Handoffs {
		fmt.Fprintf(&sb, "HANDOFF %s", ho.ID)
		if ho.Target != "" {
			fmt.Fprintf(&sb, " -> %s", ho.Target)
		}
		sb.WriteByte('\n')
		if ho.Goal != "" {
			fmt.Fprintf(&sb, "  GOAL: %s\n", ho.Goal)
		}
		if len(ho.MustAdvance) > 0 {
			fmt.Fprintf(&sb, "  MUST_ADVANCE: %s\n", strings.Join(ho.MustAdvance, ", "))
		}
		for _, kp := range ho.MustKeep {
			extra := ""
			if kp.UntilResolved != "" {
				extra = " (until_resolved " + kp.UntilResolved + ")"
			}
			fmt.Fprintf(&sb, "  MUST_KEEP: %s.%s=%s%s\n", kp.Entity, kp.Attr, kp.Expected, extra)
		}
		for _, fb := range ho.Forbids {
			extra := ""
			if fb.UntilResolved != "" {
				extra = " (until_resolved " + fb.UntilResolved + ")"
			}
			fmt.Fprintf(&sb, "  FORBID [%s]%s: %s\n", fb.Code, extra, fb.Description)
		}
		for _, lk := range ho.ForbidLeaks {
			fmt.Fprintf(&sb, "  FORBID_LEAK [%s]: %s must stay blind_to %s\n", lk.Code, lk.Entity, lk.Fact)
		}
		for _, rv := range ho.Reveals {
			fmt.Fprintf(&sb, "  REVEAL: %s may learn %s via %s\n", rv.Entity, rv.Fact, rv.Thread)
		}
	}
	return sb.String()
}

// AuditDocOptions 控制 --audit-doc 的文稿受眾與語境稽核參數（R10）。
type AuditDocOptions struct {
	Audience string `json:"audience,omitempty"` // "" (預設嚴格/external) | "internal" | "external"
}

type WorldDocViolation struct {
	Code    string `json:"code"`
	Kind    string `json:"kind"` // forbid | forbid_leak
	Matched string `json:"matched"`
	Message string `json:"message"`
}

type WorldDocAuditReport struct {
	Ok         bool                `json:"ok"`
	World      string              `json:"world"`
	Epoch      int64               `json:"epoch"`
	Violations []WorldDocViolation `json:"violations,omitempty"`
}

var docAuditNegations = []string{
	"不可", "不得", "不能", "嚴禁", "禁止", "禁用", "未", "沒有", "沒", "不敢", "避免", "勿", "切勿", "請勿",
	"不准", "不許", "不允許", "不容許", "絕不", "決不", "尚未", "不應", "不該", "千萬別", "千萬不要",
	"never", "not", "no", "don't", "do not", "cannot", "forbid", "forbidden", "prohibit", "prohibited",
}

var docAuditDoubleNegations = []string{
	"不可不", "不得已不", "不得不", "不能不", "不會不", "並非不", "並非沒有", "並非沒",
	"不是不", "並非未", "並非無", "豈能不", "必須不",
	"cannot not", "not fail to", "never not", "not refuse to",
}

var docAuditClauseBreakers = []string{
	"但", "但是", "不過", "然而", "卻", "而是", "反而是", "改為", "轉而", "決定", "直接",
	"but", "however", "instead", "yet", "still", "nevertheless",
}

// docAuditCompoundExclusions 在否定判斷前先遮罩非否定複合詞與違規狀語（R10），
// 防止「未來」「沉沒」「未經核准」等詞中的單字「未／沒」誤把真實違規當成否定放行。
var docAuditCompoundExclusions = []string{
	// 含「未」但為違規條件狀語或非否定複合詞
	"未經核准", "未經許可", "未經授權", "未經同意", "未經允許",
	"未獲核准", "未獲批准", "未獲許可", "未獲同意", "未獲授權",
	"未簽核", "未核准", "未授權",
	"未來", "未必", "未免", "未知", "未央", "未雨綢繆",
	// 含「沒」但非否定
	"沉沒", "沈沒", "淹沒", "沒收", "出沒", "埋沒", "隱沒", "吞沒", "覆沒", "淪沒", "湮沒", "沒落", "沒頂", "神出鬼沒",
	// 含「無」或「不」之常見非否定複合詞
	"無線", "無疑", "無妨", "無數", "無論", "無償", "無縫", "無塵", "無人機", "無損",
	"不顧", "不管", "不妨", "不料", "不斷", "不停", "不止", "不惜", "不擇手段",
}

var docAuditColonNegHeaders = []string{
	"禁止", "禁止事項", "禁止行為", "嚴禁", "嚴禁事項", "不得", "不可", "切勿", "勿", "禁用", "禁令",
	"forbidden", "prohibited", "do not", "never",
}

func init() {
	foldSlice := func(xs []string) {
		for i, s := range xs {
			xs[i] = foldAuditTextPreservePunct(s)
		}
	}
	foldSlice(docAuditNegations)
	foldSlice(docAuditDoubleNegations)
	foldSlice(docAuditClauseBreakers)
	foldSlice(docAuditCompoundExclusions)
	foldSlice(docAuditColonNegHeaders)
}

func isASCIIWordByte(b byte) bool {
	return (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z') || (b >= '0' && b <= '9') || b == '_'
}

func isASCIIToken(s string) bool {
	if s == "" {
		return false
	}
	for i := 0; i < len(s); i++ {
		if s[i] >= 0x80 {
			return false
		}
	}
	return true
}

// findLastTokenIndex 支援英文單詞邊界檢查，避免 "piano" 命中 "no" 或 "butter" 命中 "but"。
func findLastTokenIndex(haystack, needle string) int {
	if needle == "" || len(needle) > len(haystack) {
		return -1
	}
	asciiNeed := isASCIIToken(needle)
	searchEnd := len(haystack)
	for searchEnd >= len(needle) {
		pos := strings.LastIndex(haystack[:searchEnd], needle)
		if pos < 0 {
			return -1
		}
		if !asciiNeed {
			return pos
		}
		end := pos + len(needle)
		leftOK := pos == 0 || !isASCIIWordByte(haystack[pos-1])
		rightOK := end == len(haystack) || !isASCIIWordByte(haystack[end])
		if leftOK && rightOK {
			return pos
		}
		searchEnd = pos + len(needle) - 1
	}
	return -1
}

func containsAuditToken(haystack, needle string) bool {
	return findLastTokenIndex(haystack, needle) >= 0
}

func isDigitByte(b byte) bool {
	return b >= '0' && b <= '9'
}

// hasValidNumericBoundary 防止數字關鍵字在較長數字內部誤配（如 "500" 誤中 "26500"、"1200" 誤中 "12000"）。
func hasValidNumericBoundary(doc string, start, end int) bool {
	if start < 0 || end > len(doc) || start >= end {
		return false
	}
	if isDigitByte(doc[start]) && start > 0 {
		if isDigitByte(doc[start-1]) {
			return false
		}
		if doc[start-1] == '.' && start >= 2 && isDigitByte(doc[start-2]) {
			return false
		}
	}
	if isDigitByte(doc[end-1]) && end < len(doc) && isDigitByte(doc[end]) {
		return false
	}
	return true
}

func endsWithColonNegHeader(beforeColon []rune) bool {
	// 去除緊鄰冒號前的空白與 Markdown 粗斜體符號
	trimmed := strings.TrimRight(string(beforeColon), " \t*_`\"'」）)]")
	for _, hdr := range docAuditColonNegHeaders {
		if strings.HasSuffix(trimmed, hdr) {
			if isASCIIToken(hdr) {
				start := len(trimmed) - len(hdr)
				if start > 0 && isASCIIWordByte(trimmed[start-1]) {
					continue
				}
			}
			return true
		}
	}
	return false
}

// isMatchNegated 執行 R10 子句級否定傳播判斷：
// 允許否定詞跨「、」「或」「**」傳播至同一子句所有並列項目（bounded by 。／；／\n／,），
// 並在判斷否定前先套用轉折詞截斷與複合詞排除清單（未來／沉沒／未經核准／piano 等）。
func isMatchNegated(doc string, matchByteIdx int) bool {
	runes := []rune(doc[:matchByteIdx])
	const maxClauseRunes = 160
	start := len(runes) - maxClauseRunes
	if start < 0 {
		start = 0
	}
	window := runes[start:]
	for i := len(window) - 1; i >= 0; i-- {
		switch window[i] {
		case '\n', '\r', '。', '！', '？', '；', '.', '!', '?', ';', ',', '，':
			window = window[i+1:]
			i = 0
		case ':', '：':
			// 若冒號前為「禁止事項：」「嚴禁：」等禁令導語，允許跨冒號傳播否定；否則截斷
			if !endsWithColonNegHeader(window[:i]) {
				window = window[i+1:]
				i = 0
			}
		}
	}
	left := string(window)
	for _, brk := range docAuditClauseBreakers {
		if pos := findLastTokenIndex(left, brk); pos >= 0 {
			left = left[pos+len(brk):]
		}
	}
	// 先遮罩非否定複合詞與違規條件狀語，再判雙重否定與否定詞
	masked := left
	for _, excl := range docAuditCompoundExclusions {
		if strings.Contains(masked, excl) {
			masked = strings.ReplaceAll(masked, excl, " ")
		}
	}
	for _, dn := range docAuditDoubleNegations {
		if containsAuditToken(masked, dn) {
			return false
		}
	}
	for _, neg := range docAuditNegations {
		if containsAuditToken(masked, neg) {
			return true
		}
	}
	return false
}

// hasAffirmativeMatch 判斷關鍵字在文稿中是否至少出現一次「非否定語境」的命中。
func hasAffirmativeMatch(lowerDoc, lowerKw string) bool {
	if lowerKw == "" {
		return false
	}
	offset := 0
	for {
		rel := strings.Index(lowerDoc[offset:], lowerKw)
		if rel < 0 {
			return false
		}
		idx := offset + rel
		end := idx + len(lowerKw)
		if hasValidNumericBoundary(lowerDoc, idx, end) && !isMatchNegated(lowerDoc, idx) {
			return true
		}
		offset = idx + 1
	}
}

func isSentenceStopRune(r rune) bool {
	switch r {
	case '\n', '\r', '。', '！', '？', '；', '!', '?', ';':
		return true
	}
	return false
}

func matchesUnitGuard(foldedRunes []rune, fStart, fEnd int, units []string) bool {
	if len(units) == 0 {
		return true
	}
	lo := fStart
	for steps := 0; lo > 0 && steps < 8; steps++ {
		if isSentenceStopRune(foldedRunes[lo-1]) {
			break
		}
		lo--
	}
	hi := fEnd
	for steps := 0; hi < len(foldedRunes) && steps < 12; steps++ {
		if isSentenceStopRune(foldedRunes[hi]) {
			break
		}
		hi++
	}
	ctx := string(foldedRunes[lo:hi])
	for _, u := range units {
		fu := foldAuditTextPreservePunct(u)
		if fu == "" {
			continue
		}
		if isASCIIToken(fu) {
			// 英文/ASCII 單位允許緊接數字（如 12000usd / 12m），但避免夾在純英文單字中間（如 from 中的 m）
			off := 0
			for off <= len(ctx)-len(fu) {
				rel := strings.Index(ctx[off:], fu)
				if rel < 0 {
					break
				}
				pos := off + rel
				end := pos + len(fu)
				leftOK := pos == 0 || !((ctx[pos-1] >= 'a' && ctx[pos-1] <= 'z') || (ctx[pos-1] >= 'A' && ctx[pos-1] <= 'Z'))
				rightOK := end == len(ctx) || !((ctx[end] >= 'a' && ctx[end] <= 'z') || (ctx[end] >= 'A' && ctx[end] <= 'Z'))
				if leftOK && rightOK {
					return true
				}
				off = pos + 1
			}
		} else if strings.Contains(ctx, fu) {
			return true
		}
	}
	return false
}

func matchesCooccurGuard(foldedRunes []rune, fStart, fEnd int, cooccurs []string) bool {
	if len(cooccurs) == 0 {
		return true
	}
	lo := fStart
	for steps := 0; lo > 0 && steps < 80; steps++ {
		if isSentenceStopRune(foldedRunes[lo-1]) {
			break
		}
		lo--
	}
	hi := fEnd
	for steps := 0; hi < len(foldedRunes) && steps < 80; steps++ {
		if isSentenceStopRune(foldedRunes[hi]) {
			break
		}
		hi++
	}
	sentFolded := string(foldedRunes[lo:hi])
	sentNorm := normalizeAuditDocText(sentFolded)
	for _, c := range cooccurs {
		fc := foldAuditTextPreservePunct(c)
		nc := normalizeAuditDocText(c)
		if fc != "" && containsAuditToken(sentFolded, fc) {
			return true
		}
		if nc != "" && containsAuditToken(sentNorm, nc) {
			return true
		}
	}
	return false
}

func spansOverlap(a, b [2]int) bool {
	return a[0] < b[1] && b[0] < a[1]
}

// findGuardedMatchSpan 在正規化文稿中尋找符合數值邊界、unit/cooccur 守衛及（對 forbid）否定語境的未重複命中區間。
func findGuardedMatchSpan(nt auditNormText, kw string, checkNegation bool, units, cooccurs []string, seenSpans [][2]int) ([2]int, bool) {
	nk := normalizeAuditDocText(kw)
	if nk == "" {
		nk = foldAuditTextPreservePunct(kw)
	}
	if nk == "" {
		return [2]int{}, false
	}
	offset := 0
	for {
		rel := strings.Index(nt.norm[offset:], nk)
		if rel < 0 {
			return [2]int{}, false
		}
		idx := offset + rel
		end := idx + len(nk)
		offset = idx + 1

		if !hasValidNumericBoundary(nt.norm, idx, end) {
			continue
		}
		if checkNegation && isMatchNegated(nt.norm, idx) {
			continue
		}
		rStart := utf8.RuneCountInString(nt.norm[:idx])
		rLen := utf8.RuneCountInString(nt.norm[idx:end])
		if rLen == 0 || rStart+rLen > len(nt.normOrigStart) {
			continue
		}
		fStart := nt.normOrigStart[rStart]
		fEnd := nt.normOrigEnd[rStart+rLen-1]
		if !matchesUnitGuard(nt.foldedRunes, fStart, fEnd, units) {
			continue
		}
		if !matchesCooccurGuard(nt.foldedRunes, fStart, fEnd, cooccurs) {
			continue
		}
		span := [2]int{fStart, fEnd}
		overlaps := false
		for _, prev := range seenSpans {
			if spansOverlap(prev, span) {
				overlaps = true
				break
			}
		}
		if overlaps {
			continue
		}
		return span, true
	}
}

func auditRuleAppliesToAudience(ruleAudience, docAudience string, defaultExternalOnly bool) bool {
	ra := strings.ToLower(strings.TrimSpace(ruleAudience))
	da := strings.ToLower(strings.TrimSpace(docAudience))
	if da == "" {
		return true
	}
	if defaultExternalOnly {
		// forbid_leak 預設僅於 external（或預設嚴格）文稿攔截；若顯式標記 (audience internal) 則於 internal 亦攔截
		if ra == "internal" {
			return da == "internal"
		}
		return da == "external"
	}
	if ra == "" {
		return true
	}
	return ra == da
}

func sortKeywordsLongestFirst(kws []string) []string {
	out := slices.Clone(kws)
	slices.SortStableFunc(out, func(a, b string) int {
		la := utf8.RuneCountInString(normalizeAuditDocText(a))
		lb := utf8.RuneCountInString(normalizeAuditDocText(b))
		if la != lb {
			return lb - la
		}
		return utf8.RuneCountInString(b) - utf8.RuneCountInString(a)
	})
	return out
}

// AuditDocAgainstWorld 針對 .md 文稿內容執行確定性防吃書與防視角穿幫關鍵字掃描。
func AuditDocAgainstWorld(w WorldDecl, docContent string) WorldDocAuditReport {
	return AuditDocAgainstWorldWithOptions(w, docContent, AuditDocOptions{})
}

// AuditDocAgainstWorldWithOptions 在 AuditDocAgainstWorld 基礎上支援 Audience（internal / external）、
// Unicode Cf 清除 + NFKC + 簡繁折疊、子句級否定傳播、unit/cooccur 守衛與重疊數字去重（R10）。
func AuditDocAgainstWorldWithOptions(w WorldDecl, docContent string, opts AuditDocOptions) WorldDocAuditReport {
	rep := WorldDocAuditReport{
		Ok:    true,
		World: w.Name,
		Epoch: w.Epoch,
	}
	nt := normalizeAuditDocWithMap(docContent)
	factMap := map[string]WorldFact{}
	for _, f := range w.Facts {
		factMap[f.ID] = f
	}

	seenByRule := map[string][][2]int{}
	evalForbid := func(fb WorldForbidRule) {
		if !auditRuleAppliesToAudience(fb.Audience, opts.Audience, false) {
			return
		}
		ruleKey := "forbid:" + fb.Code
		for _, kw := range sortKeywordsLongestFirst(fb.Keywords) {
			if span, hit := findGuardedMatchSpan(nt, kw, true, fb.Units, fb.Cooccur, seenByRule[ruleKey]); hit {
				seenByRule[ruleKey] = append(seenByRule[ruleKey], span)
				rep.Ok = false
				rep.Violations = append(rep.Violations, WorldDocViolation{
					Code:    fb.Code,
					Kind:    "forbid",
					Matched: kw,
					Message: fmt.Sprintf("文稿觸犯禁令 %s（%s），偵測到違規片段 %q", fb.Code, fb.Description, kw),
				})
			}
		}
	}

	for _, fb := range w.Forbids {
		evalForbid(fb)
	}

	for _, ho := range w.Handoffs {
		for _, fb := range ho.Forbids {
			evalForbid(fb)
		}
		for _, lk := range ho.ForbidLeaks {
			if !auditRuleAppliesToAudience(lk.Audience, opts.Audience, true) {
				continue
			}
			fc, ok := factMap[lk.Fact]
			if !ok {
				continue
			}
			ruleKey := "forbid_leak:" + lk.Code
			for _, kw := range sortKeywordsLongestFirst(fc.Keywords) {
				if span, hit := findGuardedMatchSpan(nt, kw, false, fc.Units, fc.Cooccur, seenByRule[ruleKey]); hit {
					seenByRule[ruleKey] = append(seenByRule[ruleKey], span)
					rep.Ok = false
					rep.Violations = append(rep.Violations, WorldDocViolation{
						Code:    lk.Code,
						Kind:    "forbid_leak",
						Matched: kw,
						Message: fmt.Sprintf("文稿發生視角穿幫 %s：實體 %s 不可獲知 %s，但偵測到 %q", lk.Code, lk.Entity, lk.Fact, kw),
					})
				}
			}
		}
	}
	return rep
}

func formatWorldForbidSExpr(sb *strings.Builder, indent string, fb WorldForbidRule, emitSticky bool) {
	fmt.Fprintf(sb, "%s(forbid %s %s", indent, alangQ(fb.Description), alangQ(fb.Code))
	if len(fb.Keywords) > 0 {
		fmt.Fprintf(sb, " (keywords %s)", alangQ(strings.Join(fb.Keywords, ",")))
	}
	if emitSticky && fb.Sticky {
		sb.WriteString(" (sticky)")
	}
	if fb.UntilResolved != "" {
		fmt.Fprintf(sb, " (until_resolved %s)", fb.UntilResolved)
	}
	if len(fb.Units) > 0 {
		fmt.Fprintf(sb, " (unit %s)", alangQ(strings.Join(fb.Units, ",")))
	}
	if len(fb.Cooccur) > 0 {
		fmt.Fprintf(sb, " (cooccur %s)", alangQ(strings.Join(fb.Cooccur, ",")))
	}
	if fb.Audience != "" {
		fmt.Fprintf(sb, " (audience %s)", fb.Audience)
	}
	sb.WriteString(")")
}

// FormatWorldSExpr 將 WorldDecl 無損投影回標準 S-Expression .alang 原始碼（完整保留頂層 forbid、sticky、until_resolved 與 reveal）。
func FormatWorldSExpr(sb *strings.Builder, w WorldDecl) {
	fmt.Fprintf(sb, "(world %s\n", w.Name)
	fmt.Fprintf(sb, "  (epoch %d)\n", w.Epoch)
	if w.ParentHash != "" {
		fmt.Fprintf(sb, "  (parent %s)\n", alangQ(w.ParentHash))
	}
	for _, e := range w.Entities {
		fmt.Fprintf(sb, "  (entity %s", e.ID)
		if e.Kind != "" {
			fmt.Fprintf(sb, " (kind %s)", e.Kind)
		}
		for _, a := range e.Attrs {
			if a.Since != "" {
				fmt.Fprintf(sb, "\n    (attr %s %s (since %s))", a.Key, alangQ(a.Value), alangQ(a.Since))
			} else {
				fmt.Fprintf(sb, "\n    (attr %s %s)", a.Key, alangQ(a.Value))
			}
		}
		sb.WriteString(")\n")
	}
	for _, f := range w.Facts {
		fmt.Fprintf(sb, "  (fact %s %s", f.ID, alangQ(f.Summary))
		if len(f.Keywords) > 0 {
			fmt.Fprintf(sb, " (keywords %s)", alangQ(strings.Join(f.Keywords, ",")))
		}
		if len(f.Units) > 0 {
			fmt.Fprintf(sb, " (unit %s)", alangQ(strings.Join(f.Units, ",")))
		}
		if len(f.Cooccur) > 0 {
			fmt.Fprintf(sb, " (cooccur %s)", alangQ(strings.Join(f.Cooccur, ",")))
		}
		if f.Since != "" {
			fmt.Fprintf(sb, " (since %s)", alangQ(f.Since))
		}
		sb.WriteString(")\n")
	}
	for _, r := range w.Rels {
		fmt.Fprintf(sb, "  (rel %s %s %s", r.Kind, r.From, r.To)
		if r.Note != "" {
			fmt.Fprintf(sb, " (note %s)", alangQ(r.Note))
		}
		sb.WriteString(")\n")
	}
	for _, ln := range w.Lenses {
		fmt.Fprintf(sb, "  (lens %s", ln.Entity)
		if len(ln.Knows) > 0 {
			fmt.Fprintf(sb, " (knows %s)", strings.Join(ln.Knows, " "))
		}
		if len(ln.Suspects) > 0 {
			fmt.Fprintf(sb, " (suspects %s)", strings.Join(ln.Suspects, " "))
		}
		if len(ln.BlindTo) > 0 {
			fmt.Fprintf(sb, " (blind_to %s)", strings.Join(ln.BlindTo, " "))
		}
		sb.WriteString(")\n")
	}
	for _, th := range w.Threads {
		fmt.Fprintf(sb, "  (thread %s (status %s)", th.ID, th.Status)
		if th.PlantedAt != "" {
			fmt.Fprintf(sb, " (planted_at %s)", alangQ(th.PlantedAt))
		}
		if th.HasDeadline {
			fmt.Fprintf(sb, " (must_resolve_by %d)", th.MustResolveBy)
		}
		if th.Owner != "" {
			fmt.Fprintf(sb, " (owner %s)", th.Owner)
		}
		if th.Note != "" {
			fmt.Fprintf(sb, " (note %s)", alangQ(th.Note))
		}
		sb.WriteString(")\n")
	}
	// R9 (CRYPTO-12 Bypass #5)：完整無損投影頂層 forbid 與 reveal，杜絕 ALIR/ALBC 往返遺失禁令
	for _, fb := range w.Forbids {
		formatWorldForbidSExpr(sb, "  ", fb, false)
		sb.WriteByte('\n')
	}
	for _, rv := range w.Reveals {
		fmt.Fprintf(sb, "  (reveal %s %s (via %s))\n", rv.Entity, rv.Fact, rv.Thread)
	}
	for _, ho := range w.Handoffs {
		fmt.Fprintf(sb, "  (handoff %s", ho.ID)
		if ho.Target != "" {
			fmt.Fprintf(sb, "\n    (target %s)", alangQ(ho.Target))
		}
		if ho.Goal != "" {
			fmt.Fprintf(sb, "\n    (goal %s)", alangQ(ho.Goal))
		}
		if len(ho.MustAdvance) > 0 {
			fmt.Fprintf(sb, "\n    (must_advance %s)", strings.Join(ho.MustAdvance, " "))
		}
		for _, kp := range ho.MustKeep {
			fmt.Fprintf(sb, "\n    (must_keep %s.%s %s", kp.Entity, kp.Attr, alangQ(kp.Expected))
			if kp.UntilResolved != "" {
				fmt.Fprintf(sb, " (until_resolved %s)", kp.UntilResolved)
			}
			sb.WriteString(")")
		}
		for _, fb := range ho.Forbids {
			sb.WriteByte('\n')
			formatWorldForbidSExpr(sb, "    ", fb, true)
		}
		for _, lk := range ho.ForbidLeaks {
			fmt.Fprintf(sb, "\n    (forbid_leak %s %s %s", lk.Entity, lk.Fact, alangQ(lk.Code))
			if lk.Audience != "" {
				fmt.Fprintf(sb, " (audience %s)", lk.Audience)
			}
			sb.WriteString(")")
		}
		for _, rv := range ho.Reveals {
			fmt.Fprintf(sb, "\n    (reveal %s %s (via %s))", rv.Entity, rv.Fact, rv.Thread)
		}
		sb.WriteString(")\n")
	}
	sb.WriteString(")\n\n")
}
