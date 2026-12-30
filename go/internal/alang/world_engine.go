package alang

import (
	"fmt"
	"slices"
	"strconv"
	"strings"
	"unicode"
	"unicode/utf8"
)

// ---------- Non-numeric semantic state layer AST (World / Entity / Fact / Rel / Lens / Thread / Handoff) ----------

// WorldAttr describes a symbolic attribute of an entity at a specific epoch along with its provenance tag.
type WorldAttr struct {
	Key   string `json:"key"`
	Value string `json:"value"`
	Since string `json:"since,omitempty"`
	Span  Span   `json:"-"`
}

// WorldEntity describes a named entity in the world (e.g. a character, microservice, work zone, or contracting party).
type WorldEntity struct {
	ID    string      `json:"id"`
	Kind  string      `json:"kind,omitempty"`
	Attrs []WorldAttr `json:"attrs,omitempty"`
	Span  Span        `json:"-"`
}

// WorldFact describes a symbolic fact in the world and optional keywords (used by --audit-doc to detect POV leaks).
type WorldFact struct {
	ID       string   `json:"id"`
	Summary  string   `json:"summary"`
	Keywords []string `json:"keywords,omitempty"`
	Units    []string `json:"units,omitempty"`
	Cooccur  []string `json:"cooccur,omitempty"`
	Since    string   `json:"since,omitempty"`
	Span     Span     `json:"-"`
}

// WorldRel describes a directed symbolic relationship between entities (e.g. MentorOf elder_shen lin_mo).
type WorldRel struct {
	Kind string `json:"kind"`
	From string `json:"from"`
	To   string `json:"to"`
	Note string `json:"note,omitempty"`
	Span Span   `json:"-"`
}

// WorldLens describes the epistemic POV boundary of a principal: knows/suspects and blind_to are mutually exclusive, preventing omniscient POV leaks across AI handoffs.
type WorldLens struct {
	Entity   string   `json:"entity"`
	Knows    []string `json:"knows,omitempty"`
	Suspects []string `json:"suspects,omitempty"`
	BlindTo  []string `json:"blind_to,omitempty"`
	Span     Span     `json:"-"`
}

// WorldThread describes a foreshadowing thread, long-running narrative arc, or cross-shift commitment ledger.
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

// WorldKeepRule locks an entity attribute value against retconning or tampering across handoffs; optionally supports (until_resolved <thread>) lifecycle.
type WorldKeepRule struct {
	Entity        string `json:"entity"`
	Attr          string `json:"attr"`
	Expected      string `json:"expected"`
	UntilResolved string `json:"until_resolved,omitempty"`
	Span          Span   `json:"-"`
}

// WorldForbidRule describes forbidden statements and keywords for the next-turn document or action;
// supports (sticky), (until_resolved <thread>), (unit ...), (cooccur ...), and (audience internal|external).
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

// WorldLeakRule forbids a specified entity from learning a fact it is blind_to in the next turn.
type WorldLeakRule struct {
	Entity   string `json:"entity"`
	Fact     string `json:"fact"`
	Code     string `json:"code"`
	Audience string `json:"audience,omitempty"`
	Span     Span   `json:"-"`
}

// WorldRevealRule declares a conditional reveal lifecycle: (reveal <entity> <fact> (via <thread>)).
// When <thread> transitions to resolved in the new world, <entity> is allowed to learn <fact> without global --human-authorized.
type WorldRevealRule struct {
	Entity string `json:"entity"`
	Fact   string `json:"fact"`
	Thread string `json:"thread"`
	Span   Span   `json:"-"`
}

// WorldHandoff binds a next-turn handoff contract to a target document (e.g. chapters/ch16.md).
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

// WorldDecl is the top-level non-numeric semantic state primitive: (world <name> ...).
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
		*diags = append(*diags, makeDiag("E_SYNTAX", unit, span, "invalid audience value: "+raw, "Only internal | external are allowed", "error", nil))
		return ""
	}
	return aud
}

func parseWorldReveal(item SExpr, unit string, diags *[]Diagnostic) (WorldRevealRule, bool) {
	if len(item.Items) < 4 {
		*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, `invalid (reveal <entity> <fact> (via <thread>)) syntax`, `Example: (reveal seller buyer_true_max (via th_close_deal))`, "error", nil))
		return WorldRevealRule{}, false
	}
	ent, ok1 := worldIdentOrStr(item.Items[1])
	fc, ok2 := worldIdentOrStr(item.Items[2])
	if !ok1 || !ok2 {
		*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "reveal entity and fact must be identifiers or strings", "", "error", nil))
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
		*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "(reveal <entity> <fact> (via <thread>)) is missing target thread", "", "error", nil))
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
		*diags = append(*diags, makeDiag("E_SYNTAX", unit, span, `invalid (forbid "<rule>" ["<code>"] [(keywords "k1,k2")] [(sticky)] [(until_resolved <thread>)] [(unit "...")] [(cooccur "...")] [(audience internal|external)]) syntax`, "", "error", nil))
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
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, extra.Span, "(until_resolved <thread>) requires 1 thread name", "", "error", nil))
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
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, extra.Span, "(audience internal|external) requires 1 argument", "", "error", nil))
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
		*diags = append(*diags, makeDiag("E_SYNTAX", "top", form.Span, "(world <name> ...) is missing a name", `Example: (world chronicles (epoch 1) ...)`, "error", nil))
		return
	}
	unit := form.Items[1].Str
	w := WorldDecl{Name: unit, Epoch: 1, ParentHash: "genesis", Span: form.Span}

	for _, item := range form.Items[2:] {
		h, ok := headOf(item)
		if !ok {
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "each clause inside world must be (<keyword> ...)", "Allowed clauses: epoch / parent / entity / fact / rel / lens / thread / handoff", "error", nil))
			continue
		}
		switch h {
		case "epoch":
			if len(item.Items) != 2 || item.Items[1].Kind != SNum {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "invalid (epoch <non-negative int>) syntax", "Example: (epoch 15)", "error", nil))
			} else {
				w.Epoch = item.Items[1].Num
			}
		case "parent", "parent_hash":
			if len(item.Items) != 2 || (item.Items[1].Kind != SStr && item.Items[1].Kind != SAtom) {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, `invalid (parent "<id-or-hash>") syntax`, `Example: (parent "ch14")`, "error", nil))
			} else {
				w.ParentHash = item.Items[1].Str
			}
		case "entity":
			if len(item.Items) < 2 {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "(entity <id> (kind ...) (attr ...) ...) is missing entity ID", "", "error", nil))
				continue
			}
			eid, okID := worldIdentOrStr(item.Items[1])
			if !okID {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Items[1].Span, "entity ID must be an identifier or string", "", "error", nil))
				continue
			}
			ent := WorldEntity{ID: eid, Span: item.Span}
			for _, sub := range item.Items[2:] {
				sh, okS := headOf(sub)
				if !okS {
					*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, "invalid clause syntax inside entity", "", "error", nil))
					continue
				}
				switch sh {
				case "kind":
					if len(sub.Items) != 2 {
						*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, "(kind <type>) requires 1 argument", "", "error", nil))
					} else if kv, okK := worldIdentOrStr(sub.Items[1]); okK {
						ent.Kind = kv
					}
				case "attr", "state":
					if sh == "state" && len(sub.Items) >= 2 && sub.Items[1].Kind == SList {
						// Compatible with nested (state (k "v") ...) syntax.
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
						*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, `invalid (attr <key> "<value>" [(since "<tag>")]) syntax`, "", "error", nil))
						continue
					}
					ak, okA := worldIdentOrStr(sub.Items[1])
					av, okV := worldIdentOrStr(sub.Items[2])
					if !okA || !okV {
						*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, "attr key and value must be identifiers or strings", "", "error", nil))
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
					*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, "unrecognized clause "+sh+" inside entity", "Allowed clauses: kind / attr / state", "error", nil))
				}
			}
			w.Entities = append(w.Entities, ent)

		case "fact":
			if len(item.Items) < 3 {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, `invalid (fact <fact_id> "<summary>" [(keywords "k1,k2")] [(since "...")]) syntax`, "", "error", nil))
				continue
			}
			fid, okF := worldIdentOrStr(item.Items[1])
			sum, okSum := worldIdentOrStr(item.Items[2])
			if !okF || !okSum {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "fact ID and summary must be identifiers or strings", "", "error", nil))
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
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, `invalid (rel <kind> <from_entity> <to_entity> [(note "...")]) syntax`, "", "error", nil))
				continue
			}
			rk, ok1 := worldIdentOrStr(item.Items[1])
			rf, ok2 := worldIdentOrStr(item.Items[2])
			rt, ok3 := worldIdentOrStr(item.Items[3])
			if !ok1 || !ok2 || !ok3 {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "rel arguments must be identifiers or strings", "", "error", nil))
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
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "invalid (lens <entity_id> (knows ...) (suspects ...) (blind_to ...)) syntax", "", "error", nil))
				continue
			}
			eid, okE := worldIdentOrStr(item.Items[1])
			if !okE {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Items[1].Span, "invalid lens entity name", "", "error", nil))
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
					*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, "unrecognized clause "+sh+" inside lens", "Allowed clauses: knows / suspects / blind_to", "error", nil))
				}
			}
			w.Lenses = append(w.Lenses, ln)

		case "thread":
			if len(item.Items) < 2 {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "invalid (thread <id> (status planted|active|advanced|resolved|abandoned) ...) syntax", "", "error", nil))
				continue
			}
			tid, okT := worldIdentOrStr(item.Items[1])
			if !okT {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Items[1].Span, "invalid thread ID", "", "error", nil))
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
						*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, "("+sh+" <int-epoch>) requires an integer", "", "error", nil))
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
					*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, "unrecognized clause "+sh+" inside thread", "Allowed clauses: status / planted_at / must_resolve_by / owner / note", "error", nil))
				}
			}
			w.Threads = append(w.Threads, th)

		case "handoff", "intent":
			if len(item.Items) < 2 {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "(handoff <id> ...) is missing a name", "", "error", nil))
				continue
			}
			hid, okH := worldIdentOrStr(item.Items[1])
			if !okH {
				*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Items[1].Span, "invalid handoff name", "", "error", nil))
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
									*diags = append(*diags, makeDiag("E_SYNTAX", unit, extra.Span, "must_keep only supports optional clause (until_resolved <thread>)", "", "error", nil))
								}
							}
							ho.MustKeep = append(ho.MustKeep, kp)
						} else {
							*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, `invalid (must_keep <entity>.<attr> "<expected>" [(until_resolved <thread>)]) syntax`, `Example: (must_keep lin_mo.physical_state "left_arm_fractured")`, "error", nil))
						}
					} else {
						*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, `(must_keep <entity>.<attr> "<expected>") requires at least 2 arguments`, "", "error", nil))
					}
				case "forbid":
					defaultCode := fmt.Sprintf("E_%s_FORBID_%d", sanitizeAutoCodeIdent(hid), len(ho.Forbids)+1)
					if fb, okFB := parseWorldForbidClause(sub.Items, sub.Span, unit, defaultCode, false, diags); okFB {
						ho.Forbids = append(ho.Forbids, fb)
					}

				case "forbid_leak":
					if len(sub.Items) < 3 {
						*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, `invalid (forbid_leak <entity_id> <fact_id> ["<code>"] [(audience internal|external)]) syntax`, "", "error", nil))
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
					*diags = append(*diags, makeDiag("E_SYNTAX", unit, sub.Span, "unrecognized clause "+sh+" inside handoff", "Allowed clauses: target / goal / must_advance / must_keep / forbid / forbid_leak / reveal", "error", nil))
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
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, item.Span, "unrecognized clause "+h+" inside world", "Allowed clauses: epoch / parent / entity / fact / rel / lens / thread / forbid / reveal / handoff", "error", nil))
		}
	}

	ast.Worlds = append(ast.Worlds, w)
}

// ---------- Zero-Z3 millisecond symbolic static verification ----------

func validThreadStatus(s string) bool {
	switch s {
	case "planted", "active", "advanced", "resolved", "abandoned":
		return true
	}
	return false
}

// VerifyWorlds performs millisecond relational and POV static verification across all (world ...) units (no numeric arithmetic or Z3 required).
func VerifyWorlds(ast *ProgramAst) []Diagnostic {
	var diags []Diagnostic
	worldSeen := map[string]bool{}

	for _, w := range ast.Worlds {
		if worldSeen[w.Name] {
			diags = append(diags, makeDiag("E_WORLD_DUPLICATE_ID", w.Name, w.Span, "duplicate world name "+w.Name, "", "error", nil))
			continue
		}
		worldSeen[w.Name] = true

		entities := map[string]map[string]string{}
		for _, e := range w.Entities {
			if _, dup := entities[e.ID]; dup {
				diags = append(diags, makeDiag("E_WORLD_DUPLICATE_ID", w.Name, e.Span, "duplicate entity ID: "+e.ID, "", "error", nil))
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
				diags = append(diags, makeDiag("E_WORLD_DUPLICATE_ID", w.Name, f.Span, "duplicate fact ID: "+f.ID, "", "error", nil))
				continue
			}
			facts[f.ID] = f
		}

		threads := map[string]WorldThread{}
		for _, th := range w.Threads {
			if _, dup := threads[th.ID]; dup {
				diags = append(diags, makeDiag("E_WORLD_DUPLICATE_ID", w.Name, th.Span, "duplicate thread ID: "+th.ID, "", "error", nil))
				continue
			}
			if !validThreadStatus(th.Status) {
				diags = append(diags, makeDiag("E_SYNTAX", w.Name, th.Span, "invalid thread status: "+th.Status, "Only planted | active | advanced | resolved | abandoned are allowed", "error", nil))
			}
			if th.Owner != "" {
				if _, ok := entities[th.Owner]; !ok {
					diags = append(diags, makeDiag("E_WORLD_UNKNOWN_REF", w.Name, th.Span, "thread "+th.ID+" owner references undeclared entity "+th.Owner, "", "error", nil))
				}
			}
			if th.HasDeadline && th.MustResolveBy < w.Epoch && th.Status != "resolved" && th.Status != "abandoned" {
				diags = append(diags, makeDiag("E_WORLD_THREAD_OVERDUE", w.Name, th.Span,
					fmt.Sprintf("thread %s is overdue (must_resolve_by=%d < epoch=%d), still in status %s", th.ID, th.MustResolveBy, w.Epoch, th.Status),
					"Resolve it in this epoch and update to (status resolved), or explicitly mark (status abandoned)", "error",
					map[string]any{"thread": th.ID, "deadline_epoch": th.MustResolveBy, "current_epoch": w.Epoch, "status": th.Status}))
			}
			threads[th.ID] = th
		}

		for _, r := range w.Rels {
			if _, ok := entities[r.From]; !ok {
				diags = append(diags, makeDiag("E_WORLD_UNKNOWN_REF", w.Name, r.Span, "rel "+r.Kind+" references undeclared source entity "+r.From, "", "error", nil))
			}
			if _, ok := entities[r.To]; !ok {
				diags = append(diags, makeDiag("E_WORLD_UNKNOWN_REF", w.Name, r.Span, "rel "+r.Kind+" references undeclared target entity "+r.To, "", "error", nil))
			}
		}

		lensByEntity := map[string]WorldLens{}
		for _, ln := range w.Lenses {
			if _, dup := lensByEntity[ln.Entity]; dup {
				// R9 (CRYPTO-12): forbid duplicate lens declarations for the same entity to prevent overwriting knows with a second empty lens and bypassing leak checks.
				diags = append(diags, makeDiag("E_WORLD_DUPLICATE_ID", w.Name, ln.Span, "duplicate lens entity definition: "+ln.Entity, "Each entity may declare at most one lens per epoch; merge knows / suspects / blind_to", "error", nil))
				continue
			}
			if _, ok := entities[ln.Entity]; !ok {
				diags = append(diags, makeDiag("E_WORLD_UNKNOWN_REF", w.Name, ln.Span, "lens references undeclared entity "+ln.Entity, "", "error", nil))
			}
			knownOrSus := map[string]string{}
			for _, f := range ln.Knows {
				if _, ok := facts[f]; !ok {
					diags = append(diags, makeDiag("E_WORLD_UNKNOWN_REF", w.Name, ln.Span, "lens "+ln.Entity+" knows references undeclared fact "+f, "", "error", nil))
				}
				knownOrSus[f] = "knows"
			}
			for _, f := range ln.Suspects {
				if _, ok := facts[f]; !ok {
					diags = append(diags, makeDiag("E_WORLD_UNKNOWN_REF", w.Name, ln.Span, "lens "+ln.Entity+" suspects references undeclared fact "+f, "", "error", nil))
				}
				if _, exists := knownOrSus[f]; !exists {
					knownOrSus[f] = "suspects"
				}
			}
			for _, f := range ln.BlindTo {
				if _, ok := facts[f]; !ok {
					diags = append(diags, makeDiag("E_WORLD_UNKNOWN_REF", w.Name, ln.Span, "lens "+ln.Entity+" blind_to references undeclared fact "+f, "", "error", nil))
				}
				if prevState, clash := knownOrSus[f]; clash {
					diags = append(diags, makeDiag("E_WORLD_EPISTEMIC_CONFLICT", w.Name, ln.Span,
						fmt.Sprintf("POV contradiction for entity %s: fact %s appears in both %s and blind_to", ln.Entity, f, prevState),
						"An entity cannot simultaneously know/suspect a fact and be blind_to it in the same epoch; keep only one", "error",
						map[string]any{"entity": ln.Entity, "fact": f, "conflict": []string{prevState, "blind_to"}}))
				}
			}
			lensByEntity[ln.Entity] = ln
		}

		for _, fb := range w.Forbids {
			if fb.UntilResolved != "" {
				if _, ok := threads[fb.UntilResolved]; !ok {
					diags = append(diags, makeDiag("E_WORLD_UNKNOWN_REF", w.Name, fb.Span, "world forbid until_resolved references undeclared thread "+fb.UntilResolved, "", "error", nil))
				}
			}
		}
		for _, rv := range w.Reveals {
			if _, ok := entities[rv.Entity]; !ok {
				diags = append(diags, makeDiag("E_WORLD_UNKNOWN_REF", w.Name, rv.Span, "reveal references undeclared entity "+rv.Entity, "", "error", nil))
			}
			if _, ok := facts[rv.Fact]; !ok {
				diags = append(diags, makeDiag("E_WORLD_UNKNOWN_REF", w.Name, rv.Span, "reveal references undeclared fact "+rv.Fact, "", "error", nil))
			}
			if _, ok := threads[rv.Thread]; !ok {
				diags = append(diags, makeDiag("E_WORLD_UNKNOWN_REF", w.Name, rv.Span, "reveal via references undeclared thread "+rv.Thread, "", "error", nil))
			}
		}

		for _, ho := range w.Handoffs {
			for _, tid := range ho.MustAdvance {
				th, ok := threads[tid]
				if !ok {
					diags = append(diags, makeDiag("E_WORLD_UNKNOWN_REF", w.Name, ho.Span, "handoff "+ho.ID+" must_advance references undeclared thread "+tid, "", "error", nil))
					continue
				}
				if th.Status == "resolved" || th.Status == "abandoned" {
					diags = append(diags, makeDiag("E_WORLD_HANDOFF_CONFLICT", w.Name, ho.Span,
						fmt.Sprintf("handoff %s requires advancing already-closed thread %s (status=%s)", ho.ID, tid, th.Status),
						"Remove closed threads from must_advance", "error", nil))
				}
			}
			for _, kp := range ho.MustKeep {
				if kp.UntilResolved != "" {
					if _, ok := threads[kp.UntilResolved]; !ok {
						diags = append(diags, makeDiag("E_WORLD_UNKNOWN_REF", w.Name, kp.Span, "handoff must_keep until_resolved references undeclared thread "+kp.UntilResolved, "", "error", nil))
					}
				}
				attrMap, ok := entities[kp.Entity]
				if !ok {
					diags = append(diags, makeDiag("E_WORLD_UNKNOWN_REF", w.Name, kp.Span, "handoff must_keep references undeclared entity "+kp.Entity, "", "error", nil))
					continue
				}
				actual, exists := attrMap[kp.Attr]
				if !exists || actual != kp.Expected {
					diags = append(diags, makeDiag("E_WORLD_HANDOFF_CONFLICT", w.Name, kp.Span,
						fmt.Sprintf("handoff must_keep requires %s.%s=%q, but current state is %q", kp.Entity, kp.Attr, kp.Expected, actual),
						"Update the entity attribute or synchronize the must_keep expected value", "error", nil))
				}
			}
			for _, fb := range ho.Forbids {
				if fb.UntilResolved != "" {
					if _, ok := threads[fb.UntilResolved]; !ok {
						diags = append(diags, makeDiag("E_WORLD_UNKNOWN_REF", w.Name, fb.Span, "handoff forbid until_resolved references undeclared thread "+fb.UntilResolved, "", "error", nil))
					}
				}
			}
			for _, rv := range ho.Reveals {
				if _, ok := entities[rv.Entity]; !ok {
					diags = append(diags, makeDiag("E_WORLD_UNKNOWN_REF", w.Name, rv.Span, "handoff reveal references undeclared entity "+rv.Entity, "", "error", nil))
				}
				if _, ok := facts[rv.Fact]; !ok {
					diags = append(diags, makeDiag("E_WORLD_UNKNOWN_REF", w.Name, rv.Span, "handoff reveal references undeclared fact "+rv.Fact, "", "error", nil))
				}
				if _, ok := threads[rv.Thread]; !ok {
					diags = append(diags, makeDiag("E_WORLD_UNKNOWN_REF", w.Name, rv.Span, "handoff reveal via references undeclared thread "+rv.Thread, "", "error", nil))
				}
			}
			for _, lk := range ho.ForbidLeaks {
				if _, ok := entities[lk.Entity]; !ok {
					diags = append(diags, makeDiag("E_WORLD_UNKNOWN_REF", w.Name, lk.Span, "handoff forbid_leak references undeclared entity "+lk.Entity, "", "error", nil))
					continue
				}
				if _, ok := facts[lk.Fact]; !ok {
					diags = append(diags, makeDiag("E_WORLD_UNKNOWN_REF", w.Name, lk.Span, "handoff forbid_leak references undeclared fact "+lk.Fact, "", "error", nil))
					continue
				}
				if ln, ok := lensByEntity[lk.Entity]; ok && slices.Contains(ln.Knows, lk.Fact) {
					diags = append(diags, makeDiag("W_REDUNDANT_LEAK_GUARD", w.Name, lk.Span,
						fmt.Sprintf("entity %s already knows %s; forbid_leak guard is no longer effective", lk.Entity, lk.Fact),
						"Remove the obsolete forbid_leak or confirm the entity should remain blind_to", "warning", nil))
				}
			}
		}
	}

	return diags
}

// ---------- Cross-epoch world evolution verification (prevents amnesia, retcons, and POV leaks) ----------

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
	// 1. Cannot downgrade from top-level/sticky to a non-sticky handoff forbid (blocks two-step downgrade-then-delete bypass).
	if oldPersistent && !cand.topLevel && !cand.rule.Sticky {
		return false, "forbid downgraded from top-level/sticky to non-sticky handoff forbid"
	}
	// 2. Keyword set cannot shrink (adding new keywords is allowed; removing existing keywords is forbidden).
	if len(oldFb.Keywords) > 0 {
		newSet := worldKeywordSet(cand.rule.Keywords)
		for _, okw := range oldFb.Keywords {
			nk := normalizeAuditDocText(okw)
			if nk == "" {
				nk = strings.ToLower(strings.TrimSpace(okw))
			}
			if nk != "" && !newSet[nk] {
				return false, fmt.Sprintf("forbid keyword %q was removed", okw)
			}
		}
	}
	// 3. Cannot retroactively attach until_resolved to a permanent forbid, nor swap to another thread (tightening to permanent "" is allowed).
	if oldFb.UntilResolved == "" && cand.rule.UntilResolved != "" {
		return false, fmt.Sprintf("permanent forbid had (until_resolved %s) retroactively attached", cand.rule.UntilResolved)
	}
	if oldFb.UntilResolved != "" && cand.rule.UntilResolved != "" && cand.rule.UntilResolved != oldFb.UntilResolved {
		return false, fmt.Sprintf("forbid until_resolved condition changed from %s to %s", oldFb.UntilResolved, cand.rule.UntilResolved)
	}
	// 4. Cannot retroactively add or narrow unit/cooccur guards (empty set represents the strictest unconditional match).
	if len(oldFb.Units) == 0 && len(cand.rule.Units) > 0 {
		return false, "unrestricted forbid was retroactively narrowed with unit constraints"
	}
	if len(oldFb.Units) > 0 && len(cand.rule.Units) > 0 {
		newUnits := worldFoldedTokenSet(cand.rule.Units)
		for _, u := range oldFb.Units {
			if fu := foldAuditTextPreservePunct(u); fu != "" && !newUnits[fu] {
				return false, fmt.Sprintf("forbid unit %q was removed", u)
			}
		}
	}
	if len(oldFb.Cooccur) == 0 && len(cand.rule.Cooccur) > 0 {
		return false, "unrestricted forbid was retroactively narrowed with cooccur constraints"
	}
	if len(oldFb.Cooccur) > 0 && len(cand.rule.Cooccur) > 0 {
		newCo := worldFoldedTokenSet(cand.rule.Cooccur)
		for _, c := range oldFb.Cooccur {
			if fc := foldAuditTextPreservePunct(c); fc != "" && !newCo[fc] {
				return false, fmt.Sprintf("forbid cooccur %q was removed", c)
			}
		}
	}
	// 5. Cannot narrow audience ("" means all audiences; cannot downgrade to internal-only or external-only).
	oldAud := strings.ToLower(strings.TrimSpace(oldFb.Audience))
	newAud := strings.ToLower(strings.TrimSpace(cand.rule.Audience))
	if oldAud == "" && newAud != "" {
		return false, fmt.Sprintf("all-audience forbid was narrowed to audience=%s", newAud)
	}
	if oldAud != "" && newAud != "" && newAud != oldAud {
		return false, fmt.Sprintf("forbid audience changed from %s to %s", oldAud, newAud)
	}
	return true, ""
}

// EvolveWorld compares semantic continuity across two adjacent (world ...) epochs, blocking dropped threads, retconned attributes, two-step forbid weakening,
// epoch rollback, unauthorized abandonment, and POV leaks; also supports (until_resolved <thread>) and (reveal ... (via <thread>)) conditional lifecycles.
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

	// R9 (CRYPTO-12 Bypass #3): forbid rolling back world epoch (e.g. 2 -> 1) without human authorization.
	if newW.Epoch < oldW.Epoch && !humanAuthorized {
		rep.Ok = false
		rep.Violations = append(rep.Violations, WorldEvolutionViolation{
			Code:    "E_WORLD_EPOCH_DOWNGRADE",
			Message: fmt.Sprintf("world %s cannot roll back epoch from %d to %d without authorization", oldW.Name, oldW.Epoch, newW.Epoch),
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
				Message: fmt.Sprintf("open thread %s (previous status %s) vanished in epoch %d", oldTh.ID, oldTh.Status, newW.Epoch),
			})
			continue
		}
		if nt.Status != oldTh.Status {
			rep.Changes = append(rep.Changes, fmt.Sprintf("thread %s: %s -> %s", oldTh.ID, oldTh.Status, nt.Status))
		}
		// R9 (CRYPTO-12 Bypass #4): forbid marking active/planted threads as abandoned without human authorization.
		if nt.Status == "abandoned" && !humanAuthorized {
			rep.Ok = false
			rep.Violations = append(rep.Violations, WorldEvolutionViolation{
				Code:    "E_WORLD_UNAUTHORIZED_ABANDON",
				Message: fmt.Sprintf("open thread %s (previous status %s) cannot be marked abandoned at epoch %d without authorization", oldTh.ID, oldTh.Status, newW.Epoch),
			})
			continue
		}
		if nt.Status != "resolved" && nt.Status != "abandoned" && !humanAuthorized {
			if oldTh.HasDeadline && (!nt.HasDeadline || nt.MustResolveBy > oldTh.MustResolveBy) {
				rep.Ok = false
				rep.Violations = append(rep.Violations, WorldEvolutionViolation{
					Code:    "E_WORLD_DEADLINE_POSTPONED",
					Message: fmt.Sprintf("open thread %s had deadline epoch=%d, which cannot be extended or removed at epoch %d without authorization", oldTh.ID, oldTh.MustResolveBy, newW.Epoch),
				})
			}
			if mustAdvanceSet[oldTh.ID] && oldTh.Status != "planted" && nt.Status == "planted" {
				rep.Ok = false
				rep.Violations = append(rep.Violations, WorldEvolutionViolation{
					Code:    "E_WORLD_THREAD_REGRESSED",
					Message: fmt.Sprintf("must_advance thread %s (previous status %s) cannot regress to planted without authorization", oldTh.ID, oldTh.Status),
				})
			}
		}
	}

	// Verify whether previous handoff must_keep, forbid, and forbid_leak contracts are preserved in the new epoch.
	newEntAttrs := map[string]map[string]string{}
	for _, e := range newW.Entities {
		m := map[string]string{}
		for _, a := range e.Attrs {
			m[a.Key] = a.Value
		}
		newEntAttrs[e.ID] = m
	}

	// R9 (CRYPTO-12 Bypass #2): defense-in-depth detection and merging of duplicate lenses to prevent a second empty lens from overwriting knows.
	newLensByEnt := map[string]WorldLens{}
	seenNewLens := map[string]bool{}
	for _, ln := range newW.Lenses {
		if seenNewLens[ln.Entity] {
			rep.Ok = false
			rep.Violations = append(rep.Violations, WorldEvolutionViolation{
				Code:    "E_WORLD_DUPLICATE_LENS",
				Message: fmt.Sprintf("world %s epoch %d declares duplicate lens for entity %s", oldW.Name, newW.Epoch, ln.Entity),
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
		// Conditional lifecycle: (until_resolved <thread>) retires legitimately when that thread transitions to resolved in this epoch.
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
				Message: fmt.Sprintf("forbid %q (%s) declared by %swas silently dropped in epoch %d", fb.Description, fb.Code, scopeLabel, newW.Epoch),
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
			Message: fmt.Sprintf("forbid %q (%s) declared by %swas weakened in epoch %d (%s)", fb.Description, fb.Code, scopeLabel, newW.Epoch, lastReason),
		})
	}

	for _, fb := range oldW.Forbids {
		checkForbidPreserved(fb, true, fmt.Sprintf("world %s ", oldW.Name))
	}

	// Only trust (reveal <entity> <fact> (via <thread>)) already declared in the previous epoch (oldW) to prevent self-signed reveals smuggling leaks.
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
			// Enforce preservation and strength if the forbid is marked (sticky) or the new epoch reuses the same handoff ID.
			if !fb.Sticky && !newHandoffIDs[ho.ID] {
				continue
			}
			checkForbidPreserved(fb, fb.Sticky, fmt.Sprintf("previous handoff %s ", ho.ID))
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
						Message: fmt.Sprintf("previous handoff %s locked %s.%s=%q, but epoch %d retconned it to %q", ho.ID, kp.Entity, kp.Attr, kp.Expected, newW.Epoch, actual),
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
						Message: fmt.Sprintf("previous handoff %s forbade %s from learning fact %s (%s), but new lens marks it as knows", ho.ID, lk.Entity, lk.Fact, lk.Code),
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

// kangxiRadicalsNFKC maps all 214 Kangxi Radicals (Unicode U+2F00..U+2FD5) to their standard NFKC CJK Unified Ideographs.
var kangxiRadicalsNFKC = []rune("一丨丶丿乙亅二亠人儿入八冂冖冫几凵刀力勹匕匚匸十卜卩厂厶又口囗土士夂夊夕大女子宀寸小尢尸屮山巛工己巾干幺广廴廾弋弓彐彡彳心戈戶手支攴文斗斤方无日曰月木欠止歹殳毋比毛氏气水火爪父爻爿片牙牛犬玄玉瓜瓦甘生用田疋疒癶白皮皿目矛矢石示禸禾穴立竹米糸缶网羊羽老而耒耳聿肉臣自至臼舌舛舟艮色艸虍虫血行衣襾見角言谷豆豕豸貝赤走足身車辛辰辵邑酉釆里金長門阜隶隹雨靑非面革韋韭音頁風飛食首香馬骨高髟鬥鬯鬲鬼魚鳥鹵鹿麥麻黃黍黑黹黽鼎鼓鼠鼻齊齒龍龜龠")

// s2tPairs provides a zero-dependency deterministic Simplified-to-Traditional CJK folding table (covering numerals, engineering, finance, contracts, security, and narrative terms).
var s2tPairs = []string{
	// Numerals and financial uppercase digits
	"万萬", "亿億", "两兩", "贰貳", "叁參", "陆陸",
	// High-frequency verbs, adverbs, and conjunctions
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

// foldAuditRuneNFKC performs R10 (CRYPTO-13) pure-Go deterministic normalization:
// strips only invisible Unicode Cf format characters (\u200B / \uFEFF / \u200D, etc.), preserves all punctuation,
// and applies NFKC compatibility folding (fullwidth, math bold/italic alphanumerics, Kangxi radicals, superscript/circled digits) plus Simplified-to-Traditional CJK folding.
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
		// Kangxi Radicals -> standard CJK Unified Ideographs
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

// s2tPhraseReplacer handles one-to-many Simplified-to-Traditional phrase disambiguation before character-level folding.
var s2tPhraseReplacer = strings.NewReplacer(
	"标准", "標準",
	"准备", "準備",
	"精准", "精準",
	"水准", "水準",
	"基准", "基準",
	"准确", "準確",
	"准时", "準時",
)

// foldAuditTextPreservePunct performs Cf stripping + NFKC + Simplified-to-Traditional folding + thousands-separator comma removal while preserving punctuation and original digits/units.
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

// parseChineseNumeralSpan converts deterministic Chinese numeral spans (e.g. 9500, 12000, 26500, 12) into Arabic integers.
// R10 fix: non-zero trailing digits no longer clear lastUnit, and colloquial shorthand (e.g. 1.2 wan -> 12000) is not double-counted while explicit zero (1 wan 0 2 -> 10002) is preserved.
func parseChineseNumeralSpan(runes []rune) (int64, bool) {
	if len(runes) == 0 {
		return 0, false
	}
	// Keep the bare 2-character adverbial phrase (without a leading digit) as literal text rather than parsing it as 10000000.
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
		// Do not force-convert single characters to avoid disrupting ordinary prose; only convert 2+ digit pure Chinese numerals.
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
				d = 1 // Support shorthand leading ten (e.g. 10, 12).
			}
			section += d * u
			currDigit = -1
			lastUnit = u
			sawZero = false
		}
	}
	if currDigit >= 0 {
		// Colloquial omitted-unit carry (e.g. 1 wan 2 -> 12000, 2 wan 6 qian 5 -> 26500);
		// skipped when preceded by an explicit zero (e.g. 1 wan 0 2 -> 10002).
		if lastUnit >= 100 && currDigit > 0 && !sawZero {
			section += currDigit * (lastUnit / 10)
		} else {
			section += currDigit
		}
	}
	return total + section, true
}

// parseArabicChineseUnit expands mixed Arabic digits + CJK 10^4 / 10^8 unit suffixes (e.g. 1.2*10^4 -> "12000", 2.65*10^4 -> "26500").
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
	normOrigStart []int // Start index in foldedRunes for each rune in norm
	normOrigEnd   []int // Exclusive end index in foldedRunes for each rune in norm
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

// normalizeAuditDocText performs zero-LLM, 100% deterministic text normalization (V11 + R10):
// strips invisible Unicode Cf characters, applies NFKC + Simplified-to-Traditional folding (preserving punctuation), removes thousands commas, and converts Chinese/unit numeral phrases to Arabic digits.
func normalizeAuditDocText(raw string) string {
	return normalizeAuditDocWithMap(raw).norm
}

// ---------- Compact AI wake-up lens card and document POV-leak auditing ----------

// FormatWorldLens outputs a <250-token compact handoff navigation card so the next stateless AI can resume immediately without drifting.
func FormatWorldLens(w WorldDecl, actorFilter string, compact bool) string {
	var sb strings.Builder
	fmt.Fprintf(&sb, "# LENS world=%s e%d parent=%s\n", w.Name, w.Epoch, w.ParentHash)

	factMap := map[string]WorldFact{}
	for _, f := range w.Facts {
		factMap[f.ID] = f
	}

	// When --actor is specified, retain HANDOFF dependencies (must_keep/forbid_leak) and directly related entities alongside the target actor so the wake-up card never drops key context.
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

// AuditDocOptions controls audience and context auditing parameters for --audit-doc (R10).
type AuditDocOptions struct {
	Audience string `json:"audience,omitempty"` // "" (default strict/external) | "internal" | "external"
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

// docAuditCompoundExclusions masks non-negating compound words and violation adverbials before negation checks (R10),
// preventing single-character negation substrings inside benign or violation-condition compounds from falsely clearing real violations.
var docAuditCompoundExclusions = []string{
	// Violation-condition adverbials or non-negating compounds containing the "not-yet" character
	"未經核准", "未經許可", "未經授權", "未經同意", "未經允許",
	"未獲核准", "未獲批准", "未獲許可", "未獲同意", "未獲授權",
	"未簽核", "未核准", "未授權",
	"未來", "未必", "未免", "未知", "未央", "未雨綢繆",
	// Non-negating compounds containing the "submerge/confiscate" homograph character
	"沉沒", "沈沒", "淹沒", "沒收", "出沒", "埋沒", "隱沒", "吞沒", "覆沒", "淪沒", "湮沒", "沒落", "沒頂", "神出鬼沒",
	// Common non-negating compounds containing "no/not" characters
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

// findLastTokenIndex enforces ASCII word boundaries so e.g. "piano" does not match "no" and "butter" does not match "but".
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

// hasValidNumericBoundary prevents numeric keywords from matching inside longer numbers (e.g. "500" inside "26500" or "1200" inside "12000").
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
	// Trim whitespace and Markdown bold/italic markers immediately preceding the colon.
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

// isMatchNegated performs R10 clause-level negation propagation:
// allows negation tokens to propagate across list separators and Markdown markers to parallel items in the same clause (bounded by sentence/clause delimiters),
// applying adversative truncation and compound-exclusion masking before checking negation.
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
			// If the text before the colon is a prohibition lead-in header, allow negation to propagate across the colon; otherwise truncate.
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
	// Mask non-negating compounds and violation adverbials first, then check double negation and negation tokens.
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

// hasAffirmativeMatch reports whether a keyword occurs at least once in a non-negated context in the document.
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
			// Allow ASCII units directly adjacent to digits (e.g. 12000usd / 12m) while avoiding matches inside pure alphabetic words (e.g. "m" in "from").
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

// findGuardedMatchSpan finds a non-overlapping match span in normalized text satisfying numeric boundaries, unit/cooccur guards, and (for forbid) non-negated context.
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
		// forbid_leak defaults to blocking external (or default strict) documents; if explicitly tagged (audience internal), also blocks internal documents.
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

// AuditDocAgainstWorld runs deterministic anti-retcon and anti-POV-leak keyword scanning on .md document content.
func AuditDocAgainstWorld(w WorldDecl, docContent string) WorldDocAuditReport {
	return AuditDocAgainstWorldWithOptions(w, docContent, AuditDocOptions{})
}

// AuditDocAgainstWorldWithOptions extends AuditDocAgainstWorld with Audience (internal / external),
// Unicode Cf stripping + NFKC + Simplified-to-Traditional folding, clause-level negation propagation, unit/cooccur guards, and overlapping numeric deduplication (R10).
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
					Message: fmt.Sprintf("document violated forbid %s (%s): detected forbidden fragment %q", fb.Code, fb.Description, kw),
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
						Message: fmt.Sprintf("document POV leak %s: entity %s must not know %s, but detected %q", lk.Code, lk.Entity, lk.Fact, kw),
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

// FormatWorldSExpr losslessly projects a WorldDecl back into standard S-Expression .alang source (preserving top-level forbid, sticky, until_resolved, and reveal).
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
	// R9 (CRYPTO-12 Bypass #5): losslessly project top-level forbid and reveal so ALIR/ALBC round-trips never drop prohibitions.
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
