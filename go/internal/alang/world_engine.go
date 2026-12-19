package alang

import (
	"fmt"
	"slices"
	"strconv"
	"strings"
	"unicode"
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

// WorldKeepRule 鎖定交接期間不可吃書或篡改的實體屬性值。
type WorldKeepRule struct {
	Entity   string `json:"entity"`
	Attr     string `json:"attr"`
	Expected string `json:"expected"`
	Span     Span   `json:"-"`
}

// WorldForbidRule 描述下一棒文稿或操作禁止出現的違規敘述與關鍵字。
type WorldForbidRule struct {
	Description string   `json:"description"`
	Code        string   `json:"code"`
	Keywords    []string `json:"keywords,omitempty"`
	Sticky      bool     `json:"sticky,omitempty"`
	Span        Span     `json:"-"`
}

// WorldLeakRule 禁止指定實體在下一棒獲知其 blind_to 的事實。
type WorldLeakRule struct {
	Entity string `json:"entity"`
	Fact   string `json:"fact"`
	Code   string `json:"code"`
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
					if len(sub.Items) == 3 {
						lhs, ok1 := worldIdentOrStr(sub.Items[1])
						val, ok2 := worldIdentOrStr(sub.Items[2])
						ent, attr, hasDot := strings.Cut(lhs, ".")
						if ok1 && ok2 && hasDot && ent != "" && attr != "" {
							ho.MustKeep = append(ho.MustKeep, WorldKeepRule{Entity: ent, Attr: attr, Expected: val, Span: sub.Span})
						} else {
							*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, `(must_keep <entity>.<attr> "<預期值>") 格式錯誤`, `例如：(must_keep lin_mo.physical_state "left_arm_fractured")`, "error", nil))
						}
					} else {
						*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, `(must_keep <entity>.<attr> "<預期值>") 需要 2 個參數`, "", "error", nil))
					}
				case "forbid":
					if len(sub.Items) < 2 {
						*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, `(forbid "<禁止事項>" ["<錯誤碼>"] [(keywords "詞1,詞2")] [(sticky)]) 格式錯誤`, "", "error", nil))
						continue
					}
					desc, okD := worldIdentOrStr(sub.Items[1])
					if !okD {
						continue
					}
					code := fmt.Sprintf("E_%s_FORBID_%d", sanitizeAutoCodeIdent(hid), len(ho.Forbids)+1)
					var kws []string
					sticky := false
					for _, extra := range sub.Items[2:] {
						if extra.Kind == SStr {
							code = extra.Str
						} else if extra.Kind == SAtom && extra.Str == "sticky" {
							sticky = true
						} else if eh, okE := headOf(extra); okE && eh == "keywords" {
							for _, kwItem := range extra.Items[1:] {
								if kw, okKw := worldIdentOrStr(kwItem); okKw {
									kws = append(kws, parseKeywordsCSV(kw)...)
								}
							}
						} else if okE && eh == "sticky" {
							sticky = true
						}
					}
					ho.Forbids = append(ho.Forbids, WorldForbidRule{Description: desc, Code: code, Keywords: kws, Sticky: sticky, Span: sub.Span})

				case "forbid_leak":
					if len(sub.Items) < 3 {
						*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, `(forbid_leak <entity_id> <fact_id> ["<錯誤碼>"]) 格式錯誤`, "", "error", nil))
						continue
					}
					ent, ok1 := worldIdentOrStr(sub.Items[1])
					fc, ok2 := worldIdentOrStr(sub.Items[2])
					if !ok1 || !ok2 {
						continue
					}
					code := fmt.Sprintf("E_%s_LEAK_%d", sanitizeAutoCodeIdent(hid), len(ho.ForbidLeaks)+1)
					if len(sub.Items) >= 4 && sub.Items[3].Kind == SStr {
						code = sub.Items[3].Str
					}
					ho.ForbidLeaks = append(ho.ForbidLeaks, WorldLeakRule{Entity: ent, Fact: strings.TrimPrefix(fc, "fact:"), Code: code, Span: sub.Span})

				default:
					*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, "handoff 內不認得 "+sh, "可用子句：target / goal / must_advance / must_keep / forbid / forbid_leak", "error", nil))
				}
			}
			w.Handoffs = append(w.Handoffs, ho)

		case "forbid":
			if len(item.Items) < 2 {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, `(forbid "<禁止事項>" ["<錯誤碼>"] [(keywords "詞1,詞2")]) 格式錯誤`, "", "error", nil))
				continue
			}
			desc, okD := worldIdentOrStr(item.Items[1])
			if !okD {
				continue
			}
			code := fmt.Sprintf("E_%s_FORBID_%d", sanitizeAutoCodeIdent(unit), len(w.Forbids)+1)
			var kws []string
			for _, extra := range item.Items[2:] {
				if extra.Kind == SStr {
					code = extra.Str
				} else if eh, okE := headOf(extra); okE && eh == "keywords" {
					for _, kwItem := range extra.Items[1:] {
						if kw, okKw := worldIdentOrStr(kwItem); okKw {
							kws = append(kws, parseKeywordsCSV(kw)...)
						}
					}
				}
			}
			w.Forbids = append(w.Forbids, WorldForbidRule{Description: desc, Code: code, Keywords: kws, Sticky: true, Span: item.Span})

		default:
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "world 內不認得 "+h, "可用子句：epoch / parent / entity / fact / rel / lens / thread / forbid / handoff", "error", nil))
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

// EvolveWorld 比對相鄰兩代 (world ...) 的語意連續性，攔截伏筆遺忘、屬性吃書與違規視角洩漏。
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

	mustAdvanceSet := map[string]bool{}
	for _, ho := range oldW.Handoffs {
		for _, tid := range ho.MustAdvance {
			mustAdvanceSet[tid] = true
		}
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
	newLensByEnt := map[string]WorldLens{}
	for _, ln := range newW.Lenses {
		newLensByEnt[ln.Entity] = ln
	}
	newForbidCodes := map[string]bool{}
	newForbidTexts := map[string]bool{}
	newHandoffIDs := map[string]bool{}
	for _, fb := range newW.Forbids {
		if fb.Code != "" {
			newForbidCodes[fb.Code] = true
		}
		if fb.Description != "" {
			newForbidTexts[fb.Description] = true
		}
	}
	for _, ho := range newW.Handoffs {
		newHandoffIDs[ho.ID] = true
		for _, fb := range ho.Forbids {
			if fb.Code != "" {
				newForbidCodes[fb.Code] = true
			}
			if fb.Description != "" {
				newForbidTexts[fb.Description] = true
			}
		}
	}

	if !humanAuthorized {
		for _, fb := range oldW.Forbids {
			preserved := (fb.Code != "" && newForbidCodes[fb.Code]) || (fb.Code == "" && fb.Description != "" && newForbidTexts[fb.Description])
			if !preserved {
				rep.Ok = false
				rep.Violations = append(rep.Violations, WorldEvolutionViolation{
					Code:    "E_WORLD_FORBID_DROPPED",
					Message: fmt.Sprintf("world %s 宣告之持久禁令 %q (%s) 在新版 epoch %d 被靜默刪除", oldW.Name, fb.Description, fb.Code, newW.Epoch),
				})
			}
		}
	}

	for _, ho := range oldW.Handoffs {
		for _, fb := range ho.Forbids {
			if humanAuthorized {
				continue
			}
			// 若該 forbid 標記為 (sticky)，或新版沿用同一個 handoff ID 卻把禁令刪掉，則強制攔截
			if !fb.Sticky && !newHandoffIDs[ho.ID] {
				continue
			}
			preserved := (fb.Code != "" && newForbidCodes[fb.Code]) || (fb.Code == "" && fb.Description != "" && newForbidTexts[fb.Description])
			if !preserved {
				rep.Ok = false
				rep.Violations = append(rep.Violations, WorldEvolutionViolation{
					Code:    "E_WORLD_FORBID_DROPPED",
					Message: fmt.Sprintf("上一代 handoff %s 宣告之禁令 %q (%s) 在新版 epoch %d 被靜默刪除", ho.ID, fb.Description, fb.Code, newW.Epoch),
				})
			}
		}
		for _, kp := range ho.MustKeep {
			actual := ""
			if m, ok := newEntAttrs[kp.Entity]; ok {
				actual = m[kp.Attr]
			}
			if actual != kp.Expected && !humanAuthorized {
				rep.Ok = false
				rep.Violations = append(rep.Violations, WorldEvolutionViolation{
					Code:    "E_WORLD_CONTINUITY_BROKEN",
					Message: fmt.Sprintf("上一代 handoff %s 鎖定 %s.%s=%q，但新版 epoch %d 吃書改為 %q", ho.ID, kp.Entity, kp.Attr, kp.Expected, newW.Epoch, actual),
				})
			}
		}
		for _, lk := range ho.ForbidLeaks {
			if ln, ok := newLensByEnt[lk.Entity]; ok && slices.Contains(ln.Knows, lk.Fact) && !humanAuthorized {
				rep.Ok = false
				rep.Violations = append(rep.Violations, WorldEvolutionViolation{
					Code:    "E_WORLD_EPISTEMIC_LEAK",
					Message: fmt.Sprintf("上一代 handoff %s 禁止 %s 獲知事實 %s（%s），但新版視角已標為 knows", ho.ID, lk.Entity, lk.Fact, lk.Code),
				})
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

func toHalfwidthRune(r rune) rune {
	if r == '\u3000' {
		return ' '
	}
	if r >= 0xFF01 && r <= 0xFF5E {
		return r - 0xFEE0
	}
	return r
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

// parseChineseNumeralSpan 將確定性中文數字片段（如 "九千五百"、"一萬二"、"十二"）轉為阿拉伯整數。
func parseChineseNumeralSpan(runes []rune) (int64, bool) {
	if len(runes) == 0 {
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
	for _, r := range runes {
		if d, ok := chineseDigitVal(r); ok {
			currDigit = d
			if d != 0 {
				lastUnit = 0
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
		} else {
			d := currDigit
			if d < 0 {
				d = 1 // 支援 "十二"、"十"
			}
			section += d * u
			currDigit = -1
			lastUnit = u
		}
	}
	if currDigit >= 0 {
		// 口語進位："一萬二" -> 12000，"兩千五" -> 2500，"三百五" -> 350
		if lastUnit >= 100 && currDigit > 0 {
			section += currDigit * (lastUnit / 10)
			if lastUnit == 10000 {
				total += currDigit * 1000
				currDigit = 0
			} else {
				currDigit = 0
			}
		}
		section += currDigit
	}
	return total + section, true
}

// normalizeAuditDocText 執行零 LLM、100% 確定性文字正規化（V11）：
// 全形轉半形、移除數字千分位逗號（9,500 -> 9500）、並將中文數字詞轉成阿拉伯數字（九千五百 -> 9500）。
func normalizeAuditDocText(raw string) string {
	hwRunes := make([]rune, 0, len(raw))
	for _, r := range raw {
		hwRunes = append(hwRunes, unicode.ToLower(toHalfwidthRune(r)))
	}
	// 1. 移除數字間的千分位逗號（例如 9,500 -> 9500、1,200,000.50 -> 1200000.50）
	noComma := make([]rune, 0, len(hwRunes))
	for i, r := range hwRunes {
		if r == ',' && i > 0 && i+1 < len(hwRunes) && hwRunes[i-1] >= '0' && hwRunes[i-1] <= '9' && hwRunes[i+1] >= '0' && hwRunes[i+1] <= '9' {
			continue
		}
		noComma = append(noComma, r)
	}
	// 2. 掃描並轉換中文數字詞，並移除緊鄰漢字前後的空白（如 "調高至 12000" -> "調高至12000"）
	var sb strings.Builder
	sb.Grow(len(noComma))
	for i := 0; i < len(noComma); {
		if noComma[i] == ' ' && ((i > 0 && unicode.Is(unicode.Han, noComma[i-1])) || (i+1 < len(noComma) && unicode.Is(unicode.Han, noComma[i+1]))) {
			i++
			continue
		}
		if isChineseNumeralRune(noComma[i]) {
			j := i + 1
			for j < len(noComma) && isChineseNumeralRune(noComma[j]) {
				j++
			}
			if val, ok := parseChineseNumeralSpan(noComma[i:j]); ok {
				sb.WriteString(strconv.FormatInt(val, 10))
			} else {
				for k := i; k < j; k++ {
					sb.WriteRune(noComma[k])
				}
			}
			i = j
			continue
		}
		sb.WriteRune(noComma[i])
		i++
	}
	return sb.String()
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
		sb.WriteString("WORLD_FORBID [" + fb.Code + "]: " + fb.Description + "\n")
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
			fmt.Fprintf(&sb, "  MUST_KEEP: %s.%s=%s\n", kp.Entity, kp.Attr, kp.Expected)
		}
		for _, fb := range ho.Forbids {
			fmt.Fprintf(&sb, "  FORBID [%s]: %s\n", fb.Code, fb.Description)
		}
		for _, lk := range ho.ForbidLeaks {
			fmt.Fprintf(&sb, "  FORBID_LEAK [%s]: %s must stay blind_to %s\n", lk.Code, lk.Entity, lk.Fact)
		}
	}
	return sb.String()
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
	"不可", "不得", "不能", "嚴禁", "禁止", "未", "沒有", "沒", "不敢", "避免", "勿", "切勿",
	"never", "not ", "no ", "don't", "do not", "cannot", "forbid", "prohibit",
}

var docAuditDoubleNegations = []string{
	"不可不", "不得已不", "不得不", "不能不", "不會不", "並非不", "並非沒有", "並非沒",
	"不是不", "並非未", "並非無", "豈能不", "必須不",
	"cannot not", "not fail to", "never not", "not refuse to",
}

var docAuditClauseBreakers = []string{
	"但", "但是", "不過", "然而", "卻", "而是", "反而是", "改為", "決定", "直接",
	"but ", "however", "instead", "yet ", "still ", "nevertheless",
}

// hasAffirmativeMatch 判斷關鍵字在文稿中是否至少出現一次「非否定語境」的命中，
// 避免「現場嚴格遵守規範，不可啟動 C1 塔吊吊掛」這類重申禁令的句子被誤報違規，
// 同時截斷逗號／冒號／轉折詞並識別雙重否定，防止藉語境包裝繞過禁令。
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
		// 往前取最多 10 個 rune，遇到換行、句讀或逗號/冒號即截斷（僅看最小直接修飾子句）
		runes := []rune(lowerDoc[:idx])
		start := len(runes) - 10
		if start < 0 {
			start = 0
		}
		window := runes[start:]
		for i := len(window) - 1; i >= 0; i-- {
			switch window[i] {
			case '\n', '', '。', '！', '？', '；', '.', '!', '?', ',', '，', '、', ':', '：':
				window = window[i+1:]
				i = 0
			}
		}
		left := string(window)
		for _, brk := range docAuditClauseBreakers {
			if pos := strings.LastIndex(left, brk); pos >= 0 {
				left = left[pos+len(brk):]
			}
		}
		doubleNeg := false
		for _, dn := range docAuditDoubleNegations {
			if strings.Contains(left, dn) {
				doubleNeg = true
				break
			}
		}
		negated := false
		if !doubleNeg {
			for _, neg := range docAuditNegations {
				if strings.Contains(left, neg) {
					negated = true
					break
				}
			}
		}
		if !negated {
			return true
		}
		offset = idx + len(lowerKw)
	}
}

// AuditDocAgainstWorld 針對 .md 文稿內容執行確定性防吃書與防視角穿幫關鍵字掃描。
func AuditDocAgainstWorld(w WorldDecl, docContent string) WorldDocAuditReport {
	rep := WorldDocAuditReport{
		Ok:    true,
		World: w.Name,
		Epoch: w.Epoch,
	}
	lowerDoc := strings.ToLower(docContent)
	normDoc := normalizeAuditDocText(docContent)
	factMap := map[string]WorldFact{}
	for _, f := range w.Facts {
		factMap[f.ID] = f
	}

	matchForbid := func(kw string) bool {
		if kw == "" {
			return false
		}
		lk := strings.ToLower(kw)
		nk := normalizeAuditDocText(kw)
		return hasAffirmativeMatch(lowerDoc, lk) || (nk != "" && hasAffirmativeMatch(normDoc, nk))
	}
	matchLeak := func(kw string) bool {
		if kw == "" {
			return false
		}
		lk := strings.ToLower(kw)
		nk := normalizeAuditDocText(kw)
		return strings.Contains(lowerDoc, lk) || (nk != "" && strings.Contains(normDoc, nk))
	}

	for _, fb := range w.Forbids {
		for _, kw := range fb.Keywords {
			if matchForbid(kw) {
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

	for _, ho := range w.Handoffs {
		for _, fb := range ho.Forbids {
			for _, kw := range fb.Keywords {
				if matchForbid(kw) {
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
		for _, lk := range ho.ForbidLeaks {
			fc, ok := factMap[lk.Fact]
			if !ok {
				continue
			}
			for _, kw := range fc.Keywords {
				if matchLeak(kw) {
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

// FormatWorldSExpr 將 WorldDecl 無損投影回標準 S-Expression .alang 原始碼。
func FormatWorldSExpr(sb *strings.Builder, w WorldDecl) {
	fmt.Fprintf(sb, "(world %s\n", w.Name)
	fmt.Fprintf(sb, "  (epoch %d)\n", w.Epoch)
	if w.ParentHash != "" {
		fmt.Fprintf(sb, "  (parent %s)\n", jsonQ(w.ParentHash))
	}
	for _, e := range w.Entities {
		fmt.Fprintf(sb, "  (entity %s", e.ID)
		if e.Kind != "" {
			fmt.Fprintf(sb, " (kind %s)", e.Kind)
		}
		for _, a := range e.Attrs {
			if a.Since != "" {
				fmt.Fprintf(sb, "\n    (attr %s %s (since %s))", a.Key, jsonQ(a.Value), jsonQ(a.Since))
			} else {
				fmt.Fprintf(sb, "\n    (attr %s %s)", a.Key, jsonQ(a.Value))
			}
		}
		sb.WriteString(")\n")
	}
	for _, f := range w.Facts {
		fmt.Fprintf(sb, "  (fact %s %s", f.ID, jsonQ(f.Summary))
		if len(f.Keywords) > 0 {
			fmt.Fprintf(sb, " (keywords %s)", jsonQ(strings.Join(f.Keywords, ",")))
		}
		if f.Since != "" {
			fmt.Fprintf(sb, " (since %s)", jsonQ(f.Since))
		}
		sb.WriteString(")\n")
	}
	for _, r := range w.Rels {
		fmt.Fprintf(sb, "  (rel %s %s %s", r.Kind, r.From, r.To)
		if r.Note != "" {
			fmt.Fprintf(sb, " (note %s)", jsonQ(r.Note))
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
			fmt.Fprintf(sb, " (planted_at %s)", jsonQ(th.PlantedAt))
		}
		if th.HasDeadline {
			fmt.Fprintf(sb, " (must_resolve_by %d)", th.MustResolveBy)
		}
		if th.Owner != "" {
			fmt.Fprintf(sb, " (owner %s)", th.Owner)
		}
		if th.Note != "" {
			fmt.Fprintf(sb, " (note %s)", jsonQ(th.Note))
		}
		sb.WriteString(")\n")
	}
	for _, ho := range w.Handoffs {
		fmt.Fprintf(sb, "  (handoff %s", ho.ID)
		if ho.Target != "" {
			fmt.Fprintf(sb, "\n    (target %s)", jsonQ(ho.Target))
		}
		if ho.Goal != "" {
			fmt.Fprintf(sb, "\n    (goal %s)", jsonQ(ho.Goal))
		}
		if len(ho.MustAdvance) > 0 {
			fmt.Fprintf(sb, "\n    (must_advance %s)", strings.Join(ho.MustAdvance, " "))
		}
		for _, kp := range ho.MustKeep {
			fmt.Fprintf(sb, "\n    (must_keep %s.%s %s)", kp.Entity, kp.Attr, jsonQ(kp.Expected))
		}
		for _, fb := range ho.Forbids {
			fmt.Fprintf(sb, "\n    (forbid %s %s", jsonQ(fb.Description), jsonQ(fb.Code))
			if len(fb.Keywords) > 0 {
				fmt.Fprintf(sb, " (keywords %s)", jsonQ(strings.Join(fb.Keywords, ",")))
			}
			sb.WriteString(")")
		}
		for _, lk := range ho.ForbidLeaks {
			fmt.Fprintf(sb, "\n    (forbid_leak %s %s %s)", lk.Entity, lk.Fact, jsonQ(lk.Code))
		}
		sb.WriteString(")\n")
	}
	sb.WriteString(")\n\n")
}
