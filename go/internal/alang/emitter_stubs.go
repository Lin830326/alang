package alang

import (
	"encoding/json"
	"fmt"
	"path/filepath"
	"sort"
	"strings"
)

// stubGateReq records the principal gate authorization required by a flow transition edge.
type stubGateReq struct {
	Gate      string `json:"gate"`
	Principal string `json:"principal"`
}

// stubGoPrefix generates a unique identifier prefix for Go stubs so multiple specs compiled into the same Go package never collide.
func stubGoPrefix(ast ProgramAst, sourceName string) string {
	base := strings.TrimSpace(ast.Module)
	if base == "" {
		base = filepath.Base(sourceName)
		for _, ext := range []string{".alang", ".al", ".alir", ".albc"} {
			if strings.HasSuffix(strings.ToLower(base), ext) {
				base = base[:len(base)-len(ext)]
				break
			}
		}
	}
	var cleaned strings.Builder
	for _, r := range base {
		if (r >= 'a' && r <= 'z') || (r >= 'A' && r <= 'Z') || (r >= '0' && r <= '9') {
			cleaned.WriteRune(r)
		} else {
			cleaned.WriteByte('_')
		}
	}
	p := pascal(cleaned.String())
	if p == "" {
		return "AlangSpec"
	}
	if p[0] >= '0' && p[0] <= '9' {
		return "Spec" + p
	}
	return p
}

func stubModuleName(ast ProgramAst, sourceName string) string {
	if strings.TrimSpace(ast.Module) != "" {
		return sanitizeCommentText(ast.Module)
	}
	base := sanitizeCommentText(filepath.Base(sourceName))
	for _, ext := range []string{".alang", ".al", ".alir", ".albc"} {
		if strings.HasSuffix(strings.ToLower(base), ext) {
			return base[:len(base)-len(ext)]
		}
	}
	if base == "" {
		return "alang_spec"
	}
	return base
}

func stubCoreImportDefault(sourceName string, target TargetLang) string {
	base := filepath.Base(sourceName)
	for _, ext := range []string{".alang", ".al", ".alir", ".albc"} {
		if strings.HasSuffix(strings.ToLower(base), ext) {
			base = base[:len(base)-len(ext)]
			break
		}
	}
	if base == "" {
		base = "out"
	}
	switch target {
	case TargetPy:
		return "./" + base + ".py"
	case TargetGo:
		return "./" + base + ".go"
	default:
		return "./" + base + ".ts"
	}
}

func collectFlowEdgePrincipals(flow FlowDecl) map[string][]stubGateReq {
	out := map[string][]stubGateReq{}
	for _, e := range flow.Edges {
		var reqs []stubGateReq
		for _, g := range e.Passes {
			if p := strings.ToLower(strings.TrimSpace(flow.GatePrincipals[g])); p != "" && p != "any" {
				reqs = append(reqs, stubGateReq{Gate: g, Principal: p})
			}
		}
		if len(reqs) > 0 {
			out[e.From+":"+e.Action] = reqs
		}
	}
	return out
}

func flowActionList(flow FlowDecl) []string {
	seen := map[string]bool{}
	var actions []string
	for _, e := range flow.Edges {
		if !seen[e.Action] {
			seen[e.Action] = true
			actions = append(actions, e.Action)
		}
	}
	sort.Strings(actions)
	return actions
}

func flowUsedRuleNames(flow FlowDecl) []string {
	seen := map[string]bool{}
	var names []string
	add := func(rn string) {
		if !seen[rn] {
			seen[rn] = true
			names = append(names, rn)
		}
	}
	for _, e := range flow.Edges {
		for _, rn := range e.RequiresRules {
			add(rn)
		}
	}
	for _, rr := range flow.RequireRules {
		add(rr.Rule)
	}
	return names
}

// rtypeToJSONSchema projects an exact A-Lang type into a standard JSON Schema (for MCP tools/list inputSchema).
func rtypeToJSONSchema(ty RType) map[string]any {
	switch ty.Kind {
	case TyInt:
		return map[string]any{
			"type":    "integer",
			"minimum": ty.Min,
			"maximum": ty.Max,
		}
	case TyDecimal:
		div := float64(pow10(ty.Scale))
		return map[string]any{
			"type":        "number",
			"minimum":     float64(ty.Min) / div,
			"maximum":     float64(ty.Max) / div,
			"description": fmt.Sprintf("Fixed-scale decimal (scale=%d)", ty.Scale),
		}
	case TyStr:
		return map[string]any{
			"type":      "string",
			"minLength": ty.Min,
			"maxLength": ty.Max,
		}
	case TyBool:
		return map[string]any{
			"type": "boolean",
		}
	case TyDate:
		return map[string]any{
			"type":        "string",
			"pattern":     `^\d{4}-\d{2}-\d{2}$`,
			"description": "ISO-8601 date (YYYY-MM-DD)",
		}
	case TyEnum:
		vals := make([]string, len(ty.Values))
		copy(vals, ty.Values)
		return map[string]any{
			"type": "string",
			"enum": vals,
		}
	case TyOpinion:
		ppm := map[string]any{"type": "integer", "minimum": 0, "maximum": 1000000}
		return map[string]any{
			"type":                 "object",
			"additionalProperties": false,
			"required":             []string{"b", "d", "u", "a"},
			"properties": map[string]any{
				"b":        ppm,
				"d":        ppm,
				"u":        ppm,
				"a":        ppm,
				"ancestry": map[string]any{"type": "integer", "minimum": 0},
			},
			"description": "Josang subjective logic opinion tuple (b+d+u=1000000)",
		}
	case TyRecord:
		props := map[string]any{}
		req := make([]string, 0, len(ty.Fields))
		for _, f := range ty.Fields {
			props[f.Name] = rtypeToJSONSchema(f.Ty)
			req = append(req, f.Name)
		}
		return map[string]any{
			"type":       "object",
			"properties": props,
			"required":   req,
		}
	case TyVec:
		m := map[string]any{
			"type":     "array",
			"minItems": ty.Min,
			"maxItems": ty.Max,
		}
		if ty.Elem != nil {
			m["items"] = rtypeToJSONSchema(*ty.Elem)
		}
		return m
	default:
		return map[string]any{"type": "string"}
	}
}

func fieldsToObjectSchema(fields []ResolvedField) map[string]any {
	props := map[string]any{}
	req := make([]string, 0, len(fields))
	for _, f := range fields {
		props[f.Name] = rtypeToJSONSchema(f.Ty)
		req = append(req, f.Name)
	}
	return map[string]any{
		"type":       "object",
		"properties": props,
		"required":   req,
	}
}

func buildStubMCPToolDefs(ast ProgramAst) []map[string]any {
	unitSchemas := map[string]map[string]any{}
	for _, r := range ast.Rules {
		unitSchemas[r.Name] = fieldsToObjectSchema(r.Resolved)
	}
	for _, m := range ast.Memories {
		unitSchemas[m.Name] = fieldsToObjectSchema(m.Resolved)
	}
	for _, tr := range ast.Transforms {
		unitSchemas[tr.Name] = fieldsToObjectSchema(tr.ResolvedInputs)
	}

	var tools []map[string]any
	for _, r := range ast.Rules {
		tools = append(tools, map[string]any{
			"name":        "check_" + r.Name,
			"description": fmt.Sprintf("Run A-Lang business rule check: rule %s (Z3 verified)", r.Name),
			"inputSchema": unitSchemas[r.Name],
		})
	}
	for _, m := range ast.Memories {
		tools = append(tools, map[string]any{
			"name":        "check_" + m.Name,
			"description": fmt.Sprintf("Run A-Lang crystallized memory invariant check: memory %s (epoch %d)", m.Name, m.Epoch),
			"inputSchema": unitSchemas[m.Name],
		})
	}
	for _, tr := range ast.Transforms {
		tools = append(tools, map[string]any{
			"name":        "transform_" + tr.Name,
			"description": fmt.Sprintf("Run A-Lang exact data transform: transform %s (128-bit fixed-point and type guards)", tr.Name),
			"inputSchema": unitSchemas[tr.Name],
		})
	}
	for _, fl := range ast.Flows {
		ruleInputProps := map[string]any{}
		for _, rn := range flowUsedRuleNames(fl) {
			if sc, ok := unitSchemas[rn]; ok {
				ruleInputProps[rn] = sc
			}
		}
		actionSchema := map[string]any{
			"type":        "string",
			"description": "Transition action to execute (omit or pass __create__ to start a new session and return initial state)",
		}
		if acts := flowActionList(fl); len(acts) > 0 {
			actionSchema["enum"] = append([]string{"__create__"}, acts...)
		}
		props := map[string]any{
			"session_id": map[string]any{
				"type":        "string",
				"description": "Flow session ID (optional on create; provide either session_id or ctx_token when stepping)",
			},
			"action": actionSchema,
			"ctx_token": map[string]any{
				"type":        "string",
				"description": "Optional: server HMAC-SHA256-signed ctx_token for stateless stepping (raw unsigned ctx is rejected)",
			},
			"rule_inputs": map[string]any{
				"type":        "object",
				"description": "Rule/memory/transform inputs map required by this transition edge",
				"properties":  ruleInputProps,
			},
			"principal_kind": map[string]any{
				"type":        "string",
				"enum":        []string{"human", "verifier", "agent"},
				"description": "Caller principal kind (verified only with principal_verifier or allow_insecure_dev_mode)",
			},
			"token": map[string]any{
				"type":        "object",
				"description": "Optional: capability token object verified by principal_verifier",
			},
		}
		tools = append(tools, map[string]any{
			"name":        "step_" + fl.Name,
			"description": fmt.Sprintf("Advance A-Lang product automaton flow %s (start %s; enforces principal gates and loop budgets)", fl.Name, fl.Start),
			"inputSchema": map[string]any{
				"type":       "object",
				"properties": props,
			},
		})
	}
	if tools == nil {
		tools = []map[string]any{}
	}
	return tools
}

// EmitHTTPStub generates a zero-dependency HTTP router/dispatcher glue template for the target language.
func EmitHTTPStub(ast ProgramAst, target TargetLang, sourceName, coreImportPath, goPkg string) string {
	if strings.TrimSpace(coreImportPath) == "" {
		coreImportPath = stubCoreImportDefault(sourceName, target)
	}
	switch target {
	case TargetPy:
		return emitPyHTTPStub(ast, sourceName, coreImportPath)
	case TargetGo:
		return emitGoHTTPStub(ast, sourceName, goPkg)
	default:
		return emitTSHTTPStub(ast, sourceName, coreImportPath)
	}
}

// EmitMCPStub generates a zero-dependency MCP Tool Schema + JSON-RPC 2.0 Stdio Server template for the target language.
func EmitMCPStub(ast ProgramAst, target TargetLang, sourceName, coreImportPath, goPkg string) string {
	if strings.TrimSpace(coreImportPath) == "" {
		coreImportPath = stubCoreImportDefault(sourceName, target)
	}
	switch target {
	case TargetPy:
		return emitPyMCPStub(ast, sourceName, coreImportPath)
	case TargetGo:
		return emitGoMCPStub(ast, sourceName, goPkg)
	default:
		return emitTSMCPStub(ast, sourceName, coreImportPath)
	}
}

// ============================================================================
// Python 3.12 HTTP & MCP Stubs
// ============================================================================

func emitPyStubLoaderLines(coreImportPath string) []string {
	return []string{
		"_CORE_REL_PATH = " + jsonQ(coreImportPath),
		"",
		"def _load_core_module() -> Any:",
		"    core_path = (Path(__file__).resolve().parent / _CORE_REL_PATH).resolve()",
		`    mod_name = f"_alang_core_{hashlib.sha256(str(core_path).encode('utf-8')).hexdigest()[:12]}"`,
		"    if mod_name in sys.modules:",
		"        return sys.modules[mod_name]",
		"    spec = importlib.util.spec_from_file_location(mod_name, str(core_path))",
		"    if spec is None or spec.loader is None:",
		`        raise ImportError(f"failed to load A-Lang core module: {core_path}")`,
		"    mod = importlib.util.module_from_spec(spec)",
		"    # Must register in sys.modules before exec_module so Python 3.12 @dataclass resolution succeeds",
		"    sys.modules[mod_name] = mod",
		"    spec.loader.exec_module(mod)",
		"    return mod",
		"",
		"_core = _load_core_module()",
	}
}

func emitPyFlowHelperLines(ast ProgramAst) []string {
	edgeGateMap := map[string]map[string][]stubGateReq{}
	for _, fl := range ast.Flows {
		edgeGateMap[fl.Name] = collectFlowEdgePrincipals(fl)
	}
	out := []string{
		"_FLOW_EDGE_PRINCIPALS: dict[str, dict[str, list[dict[str, str]]]] = " + jsonQ(edgeGateMap),
		"_FLOW_SESSIONS: dict[str, dict[str, Any]] = {",
	}
	for _, fl := range ast.Flows {
		out = append(out, "    "+jsonQ(fl.Name)+": {},")
	}
	out = append(out,
		"}",
		"_FLOW_SEQ = 0",
		`_DEFAULT_CTX_SECRET: bytes = (os.environ.get("ALANG_CTX_SECRET", "").encode("utf-8") or secrets.token_bytes(32))`,
		"",
		"def _resolve_ctx_secret(ctx_secret: str | bytes | None) -> bytes:",
		"    if isinstance(ctx_secret, bytes) and len(ctx_secret) > 0:",
		"        return ctx_secret",
		"    if isinstance(ctx_secret, str) and len(ctx_secret) > 0:",
		`        return ctx_secret.encode("utf-8")`,
		"    return _DEFAULT_CTX_SECRET",
		"",
		"def _sign_ctx_token(flow_name: str, ctx_dict: dict[str, Any], ctx_secret: str | bytes | None = None) -> str:",
		`    raw = json.dumps(ctx_dict, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")`,
		`    b64 = base64.urlsafe_b64encode(raw).rstrip(b"=").decode("ascii")`,
		`    msg = f"alang-ctx-v1:{flow_name}:{b64}".encode("utf-8")`,
		"    mac = hmac.new(_resolve_ctx_secret(ctx_secret), msg, hashlib.sha256).hexdigest()",
		`    return f"{b64}.{mac}"`,
		"",
		"def _verify_ctx_token(flow_name: str, token: Any, ctx_secret: str | bytes | None = None) -> dict[str, Any] | None:",
		"    if not isinstance(token, str) or \".\" not in token:",
		"        return None",
		"    parts = token.split(\".\")",
		"    if len(parts) != 2 or not parts[0] or not parts[1]:",
		"        return None",
		"    b64, got_mac = parts[0], parts[1]",
		`    msg = f"alang-ctx-v1:{flow_name}:{b64}".encode("utf-8")`,
		"    expected_mac = hmac.new(_resolve_ctx_secret(ctx_secret), msg, hashlib.sha256).hexdigest()",
		"    if not hmac.compare_digest(got_mac, expected_mac):",
		"        return None",
		"    try:",
		`        pad = "=" * ((4 - len(b64) % 4) % 4)`,
		`        raw = base64.urlsafe_b64decode((b64 + pad).encode("ascii"))`,
		`        parsed = json.loads(raw.decode("utf-8"))`,
		"        return parsed if isinstance(parsed, dict) else None",
		"    except Exception:",
		"        return None",
		"",
		"def _extract_principal_kind(body: dict[str, Any], headers: dict[str, str] | None = None) -> str:",
		`    pk = body.get("principal_kind")`,
		"    if isinstance(pk, str) and pk.strip():",
		"        return pk.strip().lower()",
		`    tok = body.get("token")`,
		"    if isinstance(tok, dict):",
		`        tpk = tok.get("principal_kind")`,
		"        if isinstance(tpk, str) and tpk.strip():",
		"            return tpk.strip().lower()",
		"    if headers:",
		"        for k, v in headers.items():",
		`            if k.lower() == "x-alang-principal-kind" and isinstance(v, str) and v.strip():`,
		"                return v.strip().lower()",
		`    return ""`,
		"",
		"def _check_flow_principal(flow_name: str, state: str, action: str, body: dict[str, Any], headers: dict[str, str] | None, verifier: Callable[..., bool] | None, allow_insecure_dev_mode: bool = False) -> str | None:",
		`    reqs = _FLOW_EDGE_PRINCIPALS.get(flow_name, {}).get(f"{state}:{action}", [])`,
		"    if not reqs:",
		"        return None",
		"    caller = _extract_principal_kind(body, headers)",
		"    for req in reqs:",
		`        gate = req["gate"]`,
		`        required = req["principal"]`,
		"        if verifier is not None:",
		"            if not bool(verifier(gate, required, body, headers or {})):",
		`                return f"principal_forbidden:{gate}:requires_{required}"`,
		`        elif required == "agent":`,
		"            continue",
		"        elif allow_insecure_dev_mode:",
		"            if caller != required:",
		`                return f"principal_forbidden:{gate}:requires_{required}"`,
		"        else:",
		`            return f"principal_forbidden:{gate}:requires_{required}"`,
		"    return None",
		"",
		"def _ctx_to_dict(ctx: Any) -> dict[str, Any]:",
		"    if is_dataclass(ctx):",
		"        return asdict(ctx)",
		"    if isinstance(ctx, dict):",
		"        return dict(ctx)",
		`    return {"state": getattr(ctx, "state", "")}`,
		"",
		"def _dict_to_ctx(ctx_cls: Any, raw: dict[str, Any]) -> Any:",
		"    return ctx_cls(",
		`        state=str(raw.get("state", "")),`,
		`        passed_gates=list(raw.get("passed_gates", [])),`,
		`        passed_rules=list(raw.get("passed_rules", [])),`,
		`        loop_counts=dict(raw.get("loop_counts", {})),`,
		`        history=list(raw.get("history", [])),`,
		"    )",
		"",
		"def _handle_flow_call(flow_name: str, ctx_cls: Any, create_fn: Any, step_fn: Any, body: dict[str, Any], headers: dict[str, str] | None = None, verifier: Callable[..., bool] | None = None, ctx_secret: str | bytes | None = None, allow_insecure_dev_mode: bool = False) -> tuple[int, dict[str, Any]]:",
		"    global _FLOW_SEQ",
		`    if "ctx" in body and body.get("ctx") is not None:`,
		`        return 403, {"ok": False, "error": "unsigned_ctx_forbidden"}`,
		`    action = body.get("action")`,
		`    sid = body.get("session_id")`,
		"    sessions = _FLOW_SESSIONS.setdefault(flow_name, {})",
		`    if not isinstance(action, str) or not action.strip() or action.strip() == "__create__":`,
		"        ctx = create_fn()",
		"        if not isinstance(sid, str) or not sid.strip():",
		"            _FLOW_SEQ += 1",
		`            sid = f"sess_{_FLOW_SEQ}"`,
		"        sessions[sid] = ctx",
		"        ctx_d = _ctx_to_dict(ctx)",
		`        return 200, {"ok": True, "session_id": sid, "ctx": ctx_d, "ctx_token": _sign_ctx_token(flow_name, ctx_d, ctx_secret), "effects": []}`,
		"    act = action.strip()",
		"    stateless = False",
		`    if "ctx_token" in body and body.get("ctx_token") is not None:`,
		`        verified_ctx = _verify_ctx_token(flow_name, body.get("ctx_token"), ctx_secret)`,
		"        if verified_ctx is None:",
		`            return 403, {"ok": False, "error": "invalid_ctx_token"}`,
		"        ctx = _dict_to_ctx(ctx_cls, verified_ctx)",
		"        stateless = True",
		"    elif isinstance(sid, str) and sid.strip():",
		"        if sid not in sessions:",
		`            return 404, {"ok": False, "error": "session_not_found"}`,
		"        ctx = sessions[sid]",
		"    else:",
		"        ctx = create_fn()",
		"        _FLOW_SEQ += 1",
		`        sid = f"sess_{_FLOW_SEQ}"`,
		"    p_err = _check_flow_principal(flow_name, ctx.state, act, body, headers, verifier, allow_insecure_dev_mode)",
		"    if p_err is not None:",
		`        return 403, {"ok": False, "error": p_err}`,
		`    rule_inputs = body.get("rule_inputs")`,
		"    if rule_inputs is not None and not isinstance(rule_inputs, dict):",
		`        return 422, {"ok": False, "error": "invalid_rule_inputs"}`,
		"    res = step_fn(ctx, act, rule_inputs, authorize_gate=lambda _g, _p: True)",
		`    if not res.get("ok"):`,
		`        err_code = str(res.get("error", "transition_failed"))`,
		`        status = 403 if err_code.startswith("principal_forbidden:") else (422 if err_code.startswith("rule_failed:") else 409)`,
		`        out: dict[str, Any] = {"ok": False, "error": err_code}`,
		`        if "rule_errors" in res:`,
		`            out["rule_errors"] = res["rule_errors"]`,
		"        return status, out",
		`    new_ctx = res["ctx"]`,
		"    if not stateless and isinstance(sid, str) and sid.strip():",
		"        sessions[sid] = new_ctx",
		"    new_ctx_d = _ctx_to_dict(new_ctx)",
		`    resp: dict[str, Any] = {"ok": True, "ctx": new_ctx_d, "ctx_token": _sign_ctx_token(flow_name, new_ctx_d, ctx_secret), "effects": list(res.get("effects", []))}`,
		"    if not stateless and isinstance(sid, str) and sid.strip():",
		`        resp["session_id"] = sid`,
		"    return 200, resp",
	)
	return out
}

func emitPyHTTPStub(ast ProgramAst, sourceName, coreImportPath string) string {
	modName := stubModuleName(ast, sourceName)
	ruleNames := make([]string, 0, len(ast.Rules))
	for _, r := range ast.Rules {
		ruleNames = append(ruleNames, r.Name)
	}
	memNames := make([]string, 0, len(ast.Memories))
	for _, m := range ast.Memories {
		memNames = append(memNames, m.Name)
	}
	trNames := make([]string, 0, len(ast.Transforms))
	for _, t := range ast.Transforms {
		trNames = append(trNames, t.Name)
	}
	flowNames := make([]string, 0, len(ast.Flows))
	for _, f := range ast.Flows {
		flowNames = append(flowNames, f.Name)
	}

	out := []string{
		"# Auto-generated by alang --emit-http-stub; do not edit manually.",
		"# Source: " + sanitizeCommentText(sourceName) + " (module " + modName + ")",
		"# Zero external dependencies: includes stdlib HTTP Server, Starlette routes, and FastAPI Router adapter.",
		"from __future__ import annotations",
		"",
		"import base64",
		"from dataclasses import asdict, is_dataclass",
		"from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer",
		"import hashlib",
		"import hmac",
		"import importlib.util",
		"import json",
		"import os",
		"from pathlib import Path",
		"import secrets",
		"import sys",
		"from typing import Any, Callable",
		"from urllib.parse import parse_qs, urlsplit",
		"",
		"_MAX_HTTP_BODY_BYTES = 4 * 1024 * 1024",
		"",
	}
	out = append(out, emitPyStubLoaderLines(coreImportPath)...)
	out = append(out, "",
		"MANIFEST: dict[str, Any] = json.loads("+jsonQ(jsonQ(map[string]any{
			"ok":         true,
			"module":     modName,
			"rules":      ruleNames,
			"memories":   memNames,
			"transforms": trNames,
			"flows":      flowNames,
		}))+")",
		"",
	)
	out = append(out, emitPyFlowHelperLines(ast)...)
	out = append(out, "",
		"def _normalize_path(path: str, prefix: str = \"\") -> tuple[str, dict[str, list[str]]]:",
		"    parsed = urlsplit(path)",
		"    clean_path = parsed.path or \"/\"",
		"    pfx = prefix.rstrip(\"/\")",
		"    if pfx and clean_path.startswith(pfx + \"/\"):",
		"        clean_path = clean_path[len(pfx):]",
		"    elif pfx and clean_path == pfx:",
		"        clean_path = \"/\"",
		"    return clean_path, parse_qs(parsed.query)",
		"",
		"def dispatch_alang_http(",
		"    method: str,",
		"    path: str,",
		"    body: dict[str, Any] | None = None,",
		"    headers: dict[str, str] | None = None,",
		"    prefix: str = \"\",",
		"    principal_verifier: Callable[..., bool] | None = None,",
		"    ctx_secret: str | bytes | None = None,",
		"    allow_insecure_dev_mode: bool = False,",
		") -> tuple[int, dict[str, Any]]:",
		"    m = method.upper()",
		"    rel, query = _normalize_path(path, prefix)",
		"    payload = body if isinstance(body, dict) else {}",
		`    if m == "GET" and rel == "/manifest":`,
		"        return 200, dict(MANIFEST)",
	)
	for _, r := range ast.Rules {
		out = append(out,
			fmt.Sprintf(`    if m == "POST" and rel == %s:`, jsonQ("/rule/"+r.Name)),
			fmt.Sprintf("        res = _core.check_%s(payload)", r.Name),
			`        return (200 if res.get("ok") else 422), res`,
		)
	}
	for _, m := range ast.Memories {
		out = append(out,
			fmt.Sprintf(`    if m == "POST" and rel == %s:`, jsonQ("/memory/"+m.Name)),
			fmt.Sprintf("        res = _core.check_%s(payload)", m.Name),
			`        return (200 if res.get("ok") else 422), res`,
		)
	}
	for _, tr := range ast.Transforms {
		out = append(out,
			fmt.Sprintf(`    if m == "POST" and rel == %s:`, jsonQ("/transform/"+tr.Name)),
			fmt.Sprintf("        res = _core.transform_%s(payload)", tr.Name),
			`        return (200 if res.get("ok") else 422), res`,
		)
	}
	for _, fl := range ast.Flows {
		P := pascal(fl.Name)
		out = append(out,
			fmt.Sprintf(`    if m == "POST" and rel == %s:`, jsonQ("/flow/"+fl.Name)),
			fmt.Sprintf("        return _handle_flow_call(%s, _core.%sContext, _core.create_%s, _core.step_%s, payload, headers, principal_verifier, ctx_secret, allow_insecure_dev_mode)", jsonQ(fl.Name), P, fl.Name, fl.Name),
			fmt.Sprintf(`    if m == "GET" and rel == %s:`, jsonQ("/flow/"+fl.Name)),
			`        sid_vals = query.get("session_id") or []`,
			`        sid = sid_vals[0] if sid_vals else str(payload.get("session_id", ""))`,
			fmt.Sprintf("        ctx = _FLOW_SESSIONS.get(%s, {}).get(sid)", jsonQ(fl.Name)),
			"        if ctx is None:",
			`            return 404, {"ok": False, "error": "session_not_found"}`,
			"        ctx_d = _ctx_to_dict(ctx)",
			fmt.Sprintf(`        return 200, {"ok": True, "session_id": sid, "ctx": ctx_d, "ctx_token": _sign_ctx_token(%s, ctx_d, ctx_secret)}`, jsonQ(fl.Name)),
		)
	}
	out = append(out,
		`    return 404, {"ok": False, "error": "not_found", "path": rel}`,
		"",
		"def create_starlette_routes(prefix: str = \"\", principal_verifier: Callable[..., bool] | None = None, ctx_secret: str | bytes | None = None, allow_insecure_dev_mode: bool = False) -> list[Any]:",
		"    from starlette.responses import JSONResponse",
		"    from starlette.routing import Route",
		"    pfx = prefix.rstrip(\"/\")",
		"    def _make_endpoint(rel_path: str, methods: list[str]):",
		"        async def _endpoint(request: Any) -> Any:",
		`            cl_hdr = request.headers.get("content-length")`,
		"            if cl_hdr is not None:",
		"                try:",
		"                    cl_val = int(cl_hdr)",
		"                except ValueError:",
		`                    return JSONResponse({"ok": False, "error": "invalid_content_length"}, status_code=400)`,
		"                if cl_val < 0:",
		`                    return JSONResponse({"ok": False, "error": "invalid_content_length"}, status_code=400)`,
		"                if cl_val > _MAX_HTTP_BODY_BYTES:",
		`                    return JSONResponse({"ok": False, "error": "payload_too_large"}, status_code=413)`,
		"            raw = await request.body()",
		"            if len(raw) > _MAX_HTTP_BODY_BYTES:",
		`                return JSONResponse({"ok": False, "error": "payload_too_large"}, status_code=413)`,
		"            body: dict[str, Any] = {}",
		"            if raw:",
		"                try:",
		"                    parsed = json.loads(raw.decode(\"utf-8\"))",
		"                    if isinstance(parsed, dict):",
		"                        body = parsed",
		"                    else:",
		`                        return JSONResponse({"ok": False, "error": "invalid_json_object"}, status_code=400)`,
		"                except Exception:",
		`                    return JSONResponse({"ok": False, "error": "invalid_json"}, status_code=400)`,
		"            q = str(request.url.query)",
		`            full_rel = f"{rel_path}?{q}" if q else rel_path`,
		"            status, data = dispatch_alang_http(request.method, full_rel, body, dict(request.headers), \"\", principal_verifier, ctx_secret, allow_insecure_dev_mode)",
		"            return JSONResponse(data, status_code=status)",
		"        return _endpoint",
		"    routes = [Route(f\"{pfx}/manifest\", _make_endpoint(\"/manifest\", [\"GET\"]), methods=[\"GET\"])]",
	)
	for _, r := range ast.Rules {
		p := "/rule/" + r.Name
		out = append(out, fmt.Sprintf(`    routes.append(Route(f"{pfx}%s", _make_endpoint(%s, ["POST"]), methods=["POST"]))`, p, jsonQ(p)))
	}
	for _, m := range ast.Memories {
		p := "/memory/" + m.Name
		out = append(out, fmt.Sprintf(`    routes.append(Route(f"{pfx}%s", _make_endpoint(%s, ["POST"]), methods=["POST"]))`, p, jsonQ(p)))
	}
	for _, tr := range ast.Transforms {
		p := "/transform/" + tr.Name
		out = append(out, fmt.Sprintf(`    routes.append(Route(f"{pfx}%s", _make_endpoint(%s, ["POST"]), methods=["POST"]))`, p, jsonQ(p)))
	}
	for _, fl := range ast.Flows {
		p := "/flow/" + fl.Name
		out = append(out, fmt.Sprintf(`    routes.append(Route(f"{pfx}%s", _make_endpoint(%s, ["GET", "POST"]), methods=["GET", "POST"]))`, p, jsonQ(p)))
	}
	out = append(out,
		"    return routes",
		"",
		"def create_fastapi_router(prefix: str = \"\", principal_verifier: Callable[..., bool] | None = None, ctx_secret: str | bytes | None = None, allow_insecure_dev_mode: bool = False) -> Any:",
		"    from fastapi import APIRouter, Request",
		"    from fastapi.responses import JSONResponse",
		"    router = APIRouter(prefix=prefix.rstrip(\"/\"))",
		"    def _register(rel_path: str, methods: list[str]) -> None:",
		"        async def _endpoint(request: Request) -> JSONResponse:",
		`            cl_hdr = request.headers.get("content-length")`,
		"            if cl_hdr is not None:",
		"                try:",
		"                    cl_val = int(cl_hdr)",
		"                except ValueError:",
		`                    return JSONResponse({"ok": False, "error": "invalid_content_length"}, status_code=400)`,
		"                if cl_val < 0:",
		`                    return JSONResponse({"ok": False, "error": "invalid_content_length"}, status_code=400)`,
		"                if cl_val > _MAX_HTTP_BODY_BYTES:",
		`                    return JSONResponse({"ok": False, "error": "payload_too_large"}, status_code=413)`,
		"            raw = await request.body()",
		"            if len(raw) > _MAX_HTTP_BODY_BYTES:",
		`                return JSONResponse({"ok": False, "error": "payload_too_large"}, status_code=413)`,
		"            body: dict[str, Any] = {}",
		"            if raw:",
		"                try:",
		"                    parsed = json.loads(raw.decode(\"utf-8\"))",
		"                    if isinstance(parsed, dict):",
		"                        body = parsed",
		"                    else:",
		`                        return JSONResponse({"ok": False, "error": "invalid_json_object"}, status_code=400)`,
		"                except Exception:",
		`                    return JSONResponse({"ok": False, "error": "invalid_json"}, status_code=400)`,
		"            q = str(request.url.query)",
		`            full_rel = f"{rel_path}?{q}" if q else rel_path`,
		"            status, data = dispatch_alang_http(request.method, full_rel, body, dict(request.headers), \"\", principal_verifier, ctx_secret, allow_insecure_dev_mode)",
		"            return JSONResponse(data, status_code=status)",
		"        router.add_api_route(rel_path, _endpoint, methods=methods)",
		`    _register("/manifest", ["GET"])`,
	)
	for _, r := range ast.Rules {
		out = append(out, fmt.Sprintf(`    _register(%s, ["POST"])`, jsonQ("/rule/"+r.Name)))
	}
	for _, m := range ast.Memories {
		out = append(out, fmt.Sprintf(`    _register(%s, ["POST"])`, jsonQ("/memory/"+m.Name)))
	}
	for _, tr := range ast.Transforms {
		out = append(out, fmt.Sprintf(`    _register(%s, ["POST"])`, jsonQ("/transform/"+tr.Name)))
	}
	for _, fl := range ast.Flows {
		out = append(out, fmt.Sprintf(`    _register(%s, ["GET", "POST"])`, jsonQ("/flow/"+fl.Name)))
	}
	out = append(out,
		"    return router",
		"",
		"def create_stdlib_http_server(host: str = \"127.0.0.1\", port: int = 0, prefix: str = \"\", principal_verifier: Callable[..., bool] | None = None, ctx_secret: str | bytes | None = None, allow_insecure_dev_mode: bool = False) -> ThreadingHTTPServer:",
		"    class _Handler(BaseHTTPRequestHandler):",
		"        def log_message(self, format: str, *args: Any) -> None:",
		"            return",
		"        def _handle(self) -> None:",
		`            raw_cl = self.headers.get("Content-Length", "0") or "0"`,
		"            try:",
		"                length = int(raw_cl)",
		"            except ValueError:",
		`                self._send(400, {"ok": False, "error": "invalid_content_length"})`,
		"                return",
		"            if length < 0:",
		`                self._send(400, {"ok": False, "error": "invalid_content_length"})`,
		"                return",
		"            if length > _MAX_HTTP_BODY_BYTES:",
		`                self._send(413, {"ok": False, "error": "payload_too_large"})`,
		"                return",
		"            raw = self.rfile.read(length) if length > 0 else b\"\"",
		"            body: dict[str, Any] = {}",
		"            if raw:",
		"                try:",
		"                    parsed = json.loads(raw.decode(\"utf-8\"))",
		"                    if isinstance(parsed, dict):",
		"                        body = parsed",
		"                    else:",
		`                        self._send(400, {"ok": False, "error": "invalid_json_object"})`,
		"                        return",
		"                except Exception:",
		`                    self._send(400, {"ok": False, "error": "invalid_json"})`,
		"                    return",
		"            hdrs = {k: v for k, v in self.headers.items()}",
		"            status, data = dispatch_alang_http(self.command, self.path, body, hdrs, prefix, principal_verifier, ctx_secret, allow_insecure_dev_mode)",
		"            self._send(status, data)",
		"        def _send(self, status: int, data: dict[str, Any]) -> None:",
		`            raw_out = json.dumps(data, ensure_ascii=False).encode("utf-8")`,
		"            self.send_response(status)",
		`            self.send_header("Content-Type", "application/json; charset=utf-8")`,
		`            self.send_header("Content-Length", str(len(raw_out)))`,
		"            self.end_headers()",
		"            self.wfile.write(raw_out)",
		"        def do_GET(self) -> None:",
		"            self._handle()",
		"        def do_POST(self) -> None:",
		"            self._handle()",
		"    return ThreadingHTTPServer((host, port), _Handler)",
		"",
		`if __name__ == "__main__":`,
		"    srv = create_stdlib_http_server(\"127.0.0.1\", 8080)",
		`    print(f"alang HTTP stub listening on http://127.0.0.1:{srv.server_address[1]}", flush=True)`,
		"    srv.serve_forever()",
		"",
	)
	return strings.Join(out, "\n")
}

func emitPyMCPStub(ast ProgramAst, sourceName, coreImportPath string) string {
	modName := stubModuleName(ast, sourceName)
	toolsJSON := jsonQ(buildStubMCPToolDefs(ast))
	out := []string{
		"# Auto-generated by alang --emit-mcp-stub; do not edit manually.",
		"# Source: " + sanitizeCommentText(sourceName) + " (module " + modName + ")",
		"# Zero external dependencies: includes MCP Tool Schema, in-process dispatcher, and JSON-RPC 2.0 Stdio Server.",
		"from __future__ import annotations",
		"",
		"import base64",
		"from dataclasses import asdict, is_dataclass",
		"import hashlib",
		"import hmac",
		"import importlib.util",
		"import json",
		"import os",
		"from pathlib import Path",
		"import secrets",
		"import sys",
		"from typing import Any, Callable",
		"",
	}
	out = append(out, emitPyStubLoaderLines(coreImportPath)...)
	out = append(out, "",
		"MCP_SERVER_NAME = "+jsonQ("alang-"+modName),
		`MCP_PROTOCOL_VERSION = "2024-11-05"`,
		"MCP_TOOLS: list[dict[str, Any]] = json.loads("+jsonQ(toolsJSON)+")",
		"",
	)
	out = append(out, emitPyFlowHelperLines(ast)...)
	out = append(out, "",
		"def call_mcp_tool(name: str, arguments: dict[str, Any] | None = None, principal_verifier: Callable[..., bool] | None = None, ctx_secret: str | bytes | None = None, allow_insecure_dev_mode: bool = False) -> dict[str, Any]:",
		"    args = arguments if isinstance(arguments, dict) else {}",
	)
	for _, r := range ast.Rules {
		out = append(out,
			fmt.Sprintf("    if name == %s:", jsonQ("check_"+r.Name)),
			fmt.Sprintf("        return _core.check_%s(args)", r.Name),
		)
	}
	for _, m := range ast.Memories {
		out = append(out,
			fmt.Sprintf("    if name == %s:", jsonQ("check_"+m.Name)),
			fmt.Sprintf("        return _core.check_%s(args)", m.Name),
		)
	}
	for _, tr := range ast.Transforms {
		out = append(out,
			fmt.Sprintf("    if name == %s:", jsonQ("transform_"+tr.Name)),
			fmt.Sprintf("        return _core.transform_%s(args)", tr.Name),
		)
	}
	for _, fl := range ast.Flows {
		P := pascal(fl.Name)
		out = append(out,
			fmt.Sprintf("    if name == %s:", jsonQ("step_"+fl.Name)),
			fmt.Sprintf("        _, res = _handle_flow_call(%s, _core.%sContext, _core.create_%s, _core.step_%s, args, None, principal_verifier, ctx_secret, allow_insecure_dev_mode)", jsonQ(fl.Name), P, fl.Name, fl.Name),
			"        return res",
		)
	}
	out = append(out,
		`    return {"ok": False, "error": f"unknown_tool:{name}"}`,
		"",
		"def handle_mcp_jsonrpc(msg: dict[str, Any], principal_verifier: Callable[..., bool] | None = None, ctx_secret: str | bytes | None = None, allow_insecure_dev_mode: bool = False) -> dict[str, Any] | None:",
		`    method = msg.get("method", "")`,
		`    req_id = msg.get("id")`,
		`    if method == "notifications/initialized":`,
		"        return None",
		`    if method == "initialize":`,
		`        return {"jsonrpc": "2.0", "id": req_id, "result": {"protocolVersion": MCP_PROTOCOL_VERSION, "capabilities": {"tools": {}}, "serverInfo": {"name": MCP_SERVER_NAME, "version": "2.6.0"}}}`,
		`    if method == "ping":`,
		`        return {"jsonrpc": "2.0", "id": req_id, "result": {}}`,
		`    if method == "tools/list":`,
		`        return {"jsonrpc": "2.0", "id": req_id, "result": {"tools": MCP_TOOLS}}`,
		`    if method == "tools/call":`,
		`        params = msg.get("params") if isinstance(msg.get("params"), dict) else {}`,
		`        tname = str(params.get("name", ""))`,
		`        targs = params.get("arguments") if isinstance(params.get("arguments"), dict) else {}`,
		"        res = call_mcp_tool(tname, targs, principal_verifier, ctx_secret, allow_insecure_dev_mode)",
		`        is_err = not bool(res.get("ok")) and str(res.get("error", "")).startswith("unknown_tool:")`,
		`        return {"jsonrpc": "2.0", "id": req_id, "result": {"content": [{"type": "text", "text": json.dumps(res, ensure_ascii=False)}], "isError": is_err}}`,
		"    if req_id is None:",
		"        return None",
		`    return {"jsonrpc": "2.0", "id": req_id, "error": {"code": -32601, "message": f"Method not found: {method}"}}`,
		"",
		"def serve_mcp_stdio(in_stream: Any = None, out_stream: Any = None, principal_verifier: Callable[..., bool] | None = None, ctx_secret: str | bytes | None = None, allow_insecure_dev_mode: bool = False) -> None:",
		"    inp = in_stream or sys.stdin",
		"    outp = out_stream or sys.stdout",
		"    for line in inp:",
		"        s = line.strip()",
		"        if not s:",
		"            continue",
		"        try:",
		"            msg = json.loads(s)",
		"        except Exception as e:",
		`            err_resp = {"jsonrpc": "2.0", "id": None, "error": {"code": -32700, "message": str(e)}}`,
		`            outp.write(json.dumps(err_resp, ensure_ascii=False) + "\n")`,
		"            outp.flush()",
		"            continue",
		"        resp = handle_mcp_jsonrpc(msg, principal_verifier, ctx_secret, allow_insecure_dev_mode)",
		"        if resp is not None:",
		`            outp.write(json.dumps(resp, ensure_ascii=False) + "\n")`,
		"            outp.flush()",
		"",
		`if __name__ == "__main__":`,
		"    serve_mcp_stdio()",
		"",
	)
	return strings.Join(out, "\n")
}

// ============================================================================
// TypeScript HTTP & MCP Stubs
// ============================================================================

func emitTSFlowHelperLines(ast ProgramAst) []string {
	edgeGateMap := map[string]map[string][]stubGateReq{}
	for _, fl := range ast.Flows {
		edgeGateMap[fl.Name] = collectFlowEdgePrincipals(fl)
	}
	out := []string{
		"export type PrincipalVerifier = (gate: string, requiredPrincipal: string, body: Record<string, unknown>, headers: Record<string, string>) => boolean;",
		"",
		"export interface StubOptions {",
		"  prefix?: string;",
		"  principalVerifier?: PrincipalVerifier;",
		"  ctxSecret?: string;",
		"  allowInsecureDevMode?: boolean;",
		"}",
		"",
		"const FLOW_EDGE_PRINCIPALS: Record<string, Record<string, { gate: string; principal: string }[]>> = " + jsonQ(edgeGateMap) + ";",
		"const FLOW_SESSIONS: Record<string, Map<string, unknown>> = {",
	}
	for _, fl := range ast.Flows {
		out = append(out, "  "+jsonQ(fl.Name)+": new Map(),")
	}
	out = append(out,
		"};",
		"let flowSeq = 0;",
		"const DEFAULT_CTX_SECRET: Buffer = (() => {",
		"  const envSecret = (typeof process !== 'undefined' && process.env && process.env.ALANG_CTX_SECRET) ? process.env.ALANG_CTX_SECRET : '';",
		"  return envSecret ? Buffer.from(envSecret, 'utf8') : randomBytes(32);",
		"})();",
		"",
		"function resolveCtxSecret(ctxSecret?: string): Buffer {",
		"  return ctxSecret && ctxSecret.length > 0 ? Buffer.from(ctxSecret, 'utf8') : DEFAULT_CTX_SECRET;",
		"}",
		"",
		"function signCtxToken(flowName: string, ctx: unknown, ctxSecret?: string): string {",
		"  const b64 = Buffer.from(JSON.stringify(ctx), 'utf8').toString('base64url');",
		"  const mac = createHmac('sha256', resolveCtxSecret(ctxSecret)).update('alang-ctx-v1:' + flowName + ':' + b64).digest('hex');",
		"  return b64 + '.' + mac;",
		"}",
		"",
		"function verifyCtxToken(flowName: string, token: unknown, ctxSecret?: string): Record<string, unknown> | null {",
		"  if (typeof token !== 'string') return null;",
		"  const parts = token.split('.');",
		"  if (parts.length !== 2 || !parts[0] || !parts[1]) return null;",
		"  const [b64, gotMac] = parts;",
		"  const expectedMac = createHmac('sha256', resolveCtxSecret(ctxSecret)).update('alang-ctx-v1:' + flowName + ':' + b64).digest('hex');",
		"  const gotBuf = Buffer.from(gotMac, 'utf8');",
		"  const expBuf = Buffer.from(expectedMac, 'utf8');",
		"  if (gotBuf.length !== expBuf.length || !timingSafeEqual(gotBuf, expBuf)) return null;",
		"  try {",
		"    const parsed = JSON.parse(Buffer.from(b64, 'base64url').toString('utf8'));",
		"    if (!parsed || typeof parsed !== 'object' || Array.isArray(parsed)) return null;",
		"    return normalizeVerifiedCtx(parsed as Record<string, unknown>);",
		"  } catch {",
		"    return null;",
		"  }",
		"}",
		"",
		"function extractPrincipalKind(body: Record<string, unknown>, headers?: Record<string, string>): string {",
		"  if (typeof body.principal_kind === 'string' && body.principal_kind.trim()) return body.principal_kind.trim().toLowerCase();",
		"  if (body.token && typeof body.token === 'object' && !Array.isArray(body.token)) {",
		"    const tpk = (body.token as Record<string, unknown>).principal_kind;",
		"    if (typeof tpk === 'string' && tpk.trim()) return tpk.trim().toLowerCase();",
		"  }",
		"  if (headers) {",
		"    for (const [k, v] of Object.entries(headers)) {",
		"      if (k.toLowerCase() === 'x-alang-principal-kind' && typeof v === 'string' && v.trim()) return v.trim().toLowerCase();",
		"    }",
		"  }",
		"  return '';",
		"}",
		"",
		"function checkFlowPrincipal(flowName: string, state: string, action: string, body: Record<string, unknown>, headers?: Record<string, string>, verifier?: PrincipalVerifier, allowInsecureDevMode = false): string | null {",
		"  const reqs = FLOW_EDGE_PRINCIPALS[flowName]?.[state + ':' + action] ?? [];",
		"  if (reqs.length === 0) return null;",
		"  const caller = extractPrincipalKind(body, headers);",
		"  for (const req of reqs) {",
		"    if (verifier) {",
		"      if (!verifier(req.gate, req.principal, body, headers ?? {})) return 'principal_forbidden:' + req.gate + ':requires_' + req.principal;",
		"    } else if (req.principal === 'agent') {",
		"      continue;",
		"    } else if (allowInsecureDevMode) {",
		"      if (caller !== req.principal) return 'principal_forbidden:' + req.gate + ':requires_' + req.principal;",
		"    } else {",
		"      return 'principal_forbidden:' + req.gate + ':requires_' + req.principal;",
		"    }",
		"  }",
		"  return null;",
		"}",
		"",
		"function normalizeVerifiedCtx(raw: Record<string, unknown>): Record<string, unknown> {",
		"  return {",
		"    state: String(raw.state ?? ''),",
		"    passedGates: Array.isArray(raw.passedGates) ? raw.passedGates : Array.isArray(raw.passed_gates) ? raw.passed_gates : [],",
		"    passedRules: Array.isArray(raw.passedRules) ? raw.passedRules : Array.isArray(raw.passed_rules) ? raw.passed_rules : [],",
		"    loopCounts: (raw.loopCounts && typeof raw.loopCounts === 'object') ? raw.loopCounts : (raw.loop_counts && typeof raw.loop_counts === 'object') ? raw.loop_counts : {},",
		"    history: Array.isArray(raw.history) ? raw.history : [],",
		"  };",
		"}",
		"",
		"function handleFlowCall(",
		"  flowName: string,",
		"  createFn: () => unknown,",
		"  stepFn: (ctx: never, action: string, ruleInputs?: Record<string, unknown>, opts?: { principal?: string; authorizeGate?: (gate: string, requiredPrincipal: string) => boolean }) => Record<string, unknown>,",
		"  body: Record<string, unknown>,",
		"  headers?: Record<string, string>,",
		"  options?: StubOptions,",
		"): { status: number; body: Record<string, unknown> } {",
		"  if (body.ctx !== undefined && body.ctx !== null) {",
		"    return { status: 403, body: { ok: false, error: 'unsigned_ctx_forbidden' } };",
		"  }",
		"  const sessions = FLOW_SESSIONS[flowName] ?? (FLOW_SESSIONS[flowName] = new Map());",
		"  let sid = typeof body.session_id === 'string' && body.session_id.trim() ? body.session_id.trim() : '';",
		"  const action = typeof body.action === 'string' ? body.action.trim() : '';",
		"  if (!action || action === '__create__') {",
		"    const ctx = createFn();",
		"    if (!sid) sid = 'sess_' + (++flowSeq);",
		"    sessions.set(sid, ctx);",
		"    return { status: 200, body: { ok: true, session_id: sid, ctx, ctx_token: signCtxToken(flowName, ctx, options?.ctxSecret), effects: [] } };",
		"  }",
		"  let ctx: unknown;",
		"  let stateless = false;",
		"  if (body.ctx_token !== undefined && body.ctx_token !== null) {",
		"    const verified = verifyCtxToken(flowName, body.ctx_token, options?.ctxSecret);",
		"    if (!verified) return { status: 403, body: { ok: false, error: 'invalid_ctx_token' } };",
		"    ctx = verified;",
		"    stateless = true;",
		"  } else if (sid) {",
		"    if (!sessions.has(sid)) return { status: 404, body: { ok: false, error: 'session_not_found' } };",
		"    ctx = sessions.get(sid);",
		"  } else {",
		"    ctx = createFn();",
		"    sid = 'sess_' + (++flowSeq);",
		"  }",
		"  const curState = String((ctx as Record<string, unknown>).state ?? '');",
		"  const pErr = checkFlowPrincipal(flowName, curState, action, body, headers, options?.principalVerifier, Boolean(options?.allowInsecureDevMode));",
		"  if (pErr) return { status: 403, body: { ok: false, error: pErr } };",
		"  const ruleInputs = body.rule_inputs;",
		"  if (ruleInputs !== undefined && (typeof ruleInputs !== 'object' || ruleInputs === null || Array.isArray(ruleInputs))) {",
		"    return { status: 422, body: { ok: false, error: 'invalid_rule_inputs' } };",
		"  }",
		"  const res = stepFn(ctx as never, action, ruleInputs as Record<string, unknown> | undefined, { authorizeGate: () => true });",
		"  if (!res.ok) {",
		"    const errCode = String(res.error ?? 'transition_failed');",
		"    const status = errCode.startsWith('principal_forbidden:') ? 403 : (errCode.startsWith('rule_failed:') ? 422 : 409);",
		"    const out: Record<string, unknown> = { ok: false, error: errCode };",
		"    if (res.ruleErrors !== undefined) out.rule_errors = res.ruleErrors;",
		"    return { status, body: out };",
		"  }",
		"  if (!stateless && sid) sessions.set(sid, res.ctx);",
		"  const out: Record<string, unknown> = { ok: true, ctx: res.ctx, ctx_token: signCtxToken(flowName, res.ctx, options?.ctxSecret), effects: res.effects ?? [] };",
		"  if (!stateless && sid) out.session_id = sid;",
		"  return { status: 200, body: out };",
		"}",
	)
	return out
}

func emitTSHTTPStub(ast ProgramAst, sourceName, coreImportPath string) string {
	modName := stubModuleName(ast, sourceName)
	ruleNames := make([]string, 0, len(ast.Rules))
	for _, r := range ast.Rules {
		ruleNames = append(ruleNames, r.Name)
	}
	memNames := make([]string, 0, len(ast.Memories))
	for _, m := range ast.Memories {
		memNames = append(memNames, m.Name)
	}
	trNames := make([]string, 0, len(ast.Transforms))
	for _, t := range ast.Transforms {
		trNames = append(trNames, t.Name)
	}
	flowNames := make([]string, 0, len(ast.Flows))
	for _, f := range ast.Flows {
		flowNames = append(flowNames, f.Name)
	}

	out := []string{
		"// Auto-generated by alang --emit-http-stub; do not edit manually.",
		"// Source: " + sanitizeCommentText(sourceName) + " (module " + modName + ")",
		"// Zero external dependencies: provides framework-agnostic dispatcher, Web Fetch Handler (Workers/Bun/Deno/Next), and Node.js http Listener.",
		"import { createHmac, randomBytes, timingSafeEqual } from 'node:crypto';",
		"import type { IncomingMessage, ServerResponse } from 'node:http';",
		"import * as spec from " + jsonQ(coreImportPath) + ";",
		"",
		"const MAX_HTTP_BODY_BYTES = 4 * 1024 * 1024;",
		"",
		"export const MANIFEST = " + jsonQ(map[string]any{
			"ok":         true,
			"module":     modName,
			"rules":      ruleNames,
			"memories":   memNames,
			"transforms": trNames,
			"flows":      flowNames,
		}) + ";",
		"",
	}
	out = append(out, emitTSFlowHelperLines(ast)...)
	out = append(out, "",
		"function normalizePath(rawPath: string, prefix = ''): { rel: string; query: URLSearchParams } {",
		"  const u = new URL(rawPath, 'http://alang.local');",
		"  let rel = u.pathname || '/';",
		"  const pfx = prefix.replace(/\\/+$/, '');",
		"  if (pfx && rel.startsWith(pfx + '/')) rel = rel.slice(pfx.length);",
		"  else if (pfx && rel === pfx) rel = '/';",
		"  return { rel, query: u.searchParams };",
		"}",
		"",
		"export function dispatchAlangHttp(",
		"  method: string,",
		"  path: string,",
		"  body?: unknown,",
		"  headers?: Record<string, string>,",
		"  options?: StubOptions,",
		"): { status: number; body: Record<string, unknown> } {",
		"  const m = method.toUpperCase();",
		"  const { rel, query } = normalizePath(path, options?.prefix ?? '');",
		"  const payload = (body && typeof body === 'object' && !Array.isArray(body)) ? (body as Record<string, unknown>) : {};",
		"  if (m === 'GET' && rel === '/manifest') return { status: 200, body: { ...MANIFEST } };",
	)
	for _, r := range ast.Rules {
		out = append(out,
			fmt.Sprintf("  if (m === 'POST' && rel === %s) {", jsonQ("/rule/"+r.Name)),
			fmt.Sprintf("    const res = spec.check_%s(payload as never) as unknown as Record<string, unknown>;", r.Name),
			"    return { status: res.ok ? 200 : 422, body: res };",
			"  }",
		)
	}
	for _, m := range ast.Memories {
		out = append(out,
			fmt.Sprintf("  if (m === 'POST' && rel === %s) {", jsonQ("/memory/"+m.Name)),
			fmt.Sprintf("    const res = spec.check_%s(payload as never) as unknown as Record<string, unknown>;", m.Name),
			"    return { status: res.ok ? 200 : 422, body: res };",
			"  }",
		)
	}
	for _, tr := range ast.Transforms {
		out = append(out,
			fmt.Sprintf("  if (m === 'POST' && rel === %s) {", jsonQ("/transform/"+tr.Name)),
			fmt.Sprintf("    const res = spec.transform_%s(payload as never) as unknown as Record<string, unknown>;", tr.Name),
			"    return { status: res.ok ? 200 : 422, body: res };",
			"  }",
		)
	}
	for _, fl := range ast.Flows {
		out = append(out,
			fmt.Sprintf("  if (m === 'POST' && rel === %s) {", jsonQ("/flow/"+fl.Name)),
			fmt.Sprintf("    return handleFlowCall(%s, spec.create_%s, spec.step_%s as unknown as (ctx: never, action: string, ruleInputs?: Record<string, unknown>, opts?: { principal?: string; authorizeGate?: (gate: string, requiredPrincipal: string) => boolean }) => Record<string, unknown>, payload, headers, options);", jsonQ(fl.Name), fl.Name, fl.Name),
			"  }",
			fmt.Sprintf("  if (m === 'GET' && rel === %s) {", jsonQ("/flow/"+fl.Name)),
			"    const sid = query.get('session_id') ?? String(payload.session_id ?? '');",
			fmt.Sprintf("    const ctx = FLOW_SESSIONS[%s]?.get(sid);", jsonQ(fl.Name)),
			"    if (!ctx) return { status: 404, body: { ok: false, error: 'session_not_found' } };",
			fmt.Sprintf("    return { status: 200, body: { ok: true, session_id: sid, ctx, ctx_token: signCtxToken(%s, ctx, options?.ctxSecret) } };", jsonQ(fl.Name)),
			"  }",
		)
	}
	out = append(out,
		"  return { status: 404, body: { ok: false, error: 'not_found', path: rel } };",
		"}",
		"",
		"export function createFetchHandler(prefix = '', options?: Omit<StubOptions, 'prefix'>): (req: Request) => Promise<Response> {",
		"  return async (req: Request): Promise<Response> => {",
		"    let body: unknown = {};",
		"    if (req.method !== 'GET' && req.method !== 'HEAD') {",
		"      const clHdr = req.headers.get('content-length');",
		"      if (clHdr !== null) {",
		"        const cl = Number(clHdr);",
		"        if (!Number.isFinite(cl) || cl < 0) {",
		"          return new Response(JSON.stringify({ ok: false, error: 'invalid_content_length' }), { status: 400, headers: { 'content-type': 'application/json; charset=utf-8' } });",
		"        }",
		"        if (cl > MAX_HTTP_BODY_BYTES) {",
		"          return new Response(JSON.stringify({ ok: false, error: 'payload_too_large' }), { status: 413, headers: { 'content-type': 'application/json; charset=utf-8' } });",
		"        }",
		"      }",
		"      const text = await req.text();",
		"      if (new TextEncoder().encode(text).length > MAX_HTTP_BODY_BYTES) {",
		"        return new Response(JSON.stringify({ ok: false, error: 'payload_too_large' }), { status: 413, headers: { 'content-type': 'application/json; charset=utf-8' } });",
		"      }",
		"      if (text.trim()) {",
		"        try {",
		"          body = JSON.parse(text);",
		"        } catch {",
		"          return new Response(JSON.stringify({ ok: false, error: 'invalid_json' }), { status: 400, headers: { 'content-type': 'application/json; charset=utf-8' } });",
		"        }",
		"      }",
		"    }",
		"    const hdrs: Record<string, string> = {};",
		"    req.headers.forEach((v, k) => { hdrs[k] = v; });",
		"    const url = new URL(req.url);",
		"    const out = dispatchAlangHttp(req.method, url.pathname + url.search, body, hdrs, { ...options, prefix });",
		"    return new Response(JSON.stringify(out.body), { status: out.status, headers: { 'content-type': 'application/json; charset=utf-8' } });",
		"  };",
		"}",
		"",
		"export function createNodeHttpListener(prefix = '', options?: Omit<StubOptions, 'prefix'>): (req: IncomingMessage, res: ServerResponse) => void {",
		"  return (req: IncomingMessage, res: ServerResponse): void => {",
		"    const chunks: Buffer[] = [];",
		"    let totalBytes = 0;",
		"    let tooLarge = false;",
		"    const clRaw = req.headers['content-length'];",
		"    if (typeof clRaw === 'string' && clRaw.trim() !== '') {",
		"      const cl = Number(clRaw);",
		"      if (!Number.isFinite(cl) || cl < 0) {",
		"        res.writeHead(400, { 'content-type': 'application/json; charset=utf-8' });",
		"        res.end(JSON.stringify({ ok: false, error: 'invalid_content_length' }));",
		"        return;",
		"      }",
		"      if (cl > MAX_HTTP_BODY_BYTES) {",
		"        res.writeHead(413, { 'content-type': 'application/json; charset=utf-8' });",
		"        res.end(JSON.stringify({ ok: false, error: 'payload_too_large' }));",
		"        return;",
		"      }",
		"    }",
		"    req.on('data', (c: Buffer) => {",
		"      if (tooLarge) return;",
		"      totalBytes += c.length;",
		"      if (totalBytes > MAX_HTTP_BODY_BYTES) {",
		"        tooLarge = true;",
		"        chunks.length = 0;",
		"        res.writeHead(413, { 'content-type': 'application/json; charset=utf-8' });",
		"        res.end(JSON.stringify({ ok: false, error: 'payload_too_large' }));",
		"        return;",
		"      }",
		"      chunks.push(c);",
		"    });",
		"    req.on('end', () => {",
		"      if (tooLarge) return;",
		"      const text = Buffer.concat(chunks).toString('utf8').trim();",
		"      let body: unknown = {};",
		"      if (text) {",
		"        try {",
		"          body = JSON.parse(text);",
		"        } catch {",
		"          res.writeHead(400, { 'content-type': 'application/json; charset=utf-8' });",
		"          res.end(JSON.stringify({ ok: false, error: 'invalid_json' }));",
		"          return;",
		"        }",
		"      }",
		"      const hdrs: Record<string, string> = {};",
		"      for (const [k, v] of Object.entries(req.headers)) {",
		"        if (typeof v === 'string') hdrs[k] = v;",
		"        else if (Array.isArray(v) && v.length > 0) hdrs[k] = String(v[0]);",
		"      }",
		"      const out = dispatchAlangHttp(req.method ?? 'GET', req.url ?? '/', body, hdrs, { ...options, prefix });",
		"      res.writeHead(out.status, { 'content-type': 'application/json; charset=utf-8' });",
		"      res.end(JSON.stringify(out.body));",
		"    });",
		"  };",
		"}",
		"",
	)
	return strings.Join(out, "\n")
}

func emitTSMCPStub(ast ProgramAst, sourceName, coreImportPath string) string {
	modName := stubModuleName(ast, sourceName)
	out := []string{
		"// Auto-generated by alang --emit-mcp-stub; do not edit manually.",
		"// Source: " + sanitizeCommentText(sourceName) + " (module " + modName + ")",
		"// Zero external dependencies: includes MCP Tool Schema, in-process dispatcher, and JSON-RPC 2.0 Stdio Server.",
		"import { createHmac, randomBytes, timingSafeEqual } from 'node:crypto';",
		"import * as spec from " + jsonQ(coreImportPath) + ";",
		"",
		"export const MCP_SERVER_NAME = " + jsonQ("alang-"+modName) + ";",
		"export const MCP_PROTOCOL_VERSION = '2024-11-05';",
		"export const MCP_TOOLS = " + jsonQ(buildStubMCPToolDefs(ast)) + ";",
		"",
	}
	out = append(out, emitTSFlowHelperLines(ast)...)
	out = append(out, "",
		"export function callMcpTool(name: string, args?: Record<string, unknown>, options?: StubOptions): Record<string, unknown> {",
		"  const payload = (args && typeof args === 'object' && !Array.isArray(args)) ? args : {};",
	)
	for _, r := range ast.Rules {
		out = append(out,
			fmt.Sprintf("  if (name === %s) return spec.check_%s(payload as never) as unknown as Record<string, unknown>;", jsonQ("check_"+r.Name), r.Name),
		)
	}
	for _, m := range ast.Memories {
		out = append(out,
			fmt.Sprintf("  if (name === %s) return spec.check_%s(payload as never) as unknown as Record<string, unknown>;", jsonQ("check_"+m.Name), m.Name),
		)
	}
	for _, tr := range ast.Transforms {
		out = append(out,
			fmt.Sprintf("  if (name === %s) return spec.transform_%s(payload as never) as unknown as Record<string, unknown>;", jsonQ("transform_"+tr.Name), tr.Name),
		)
	}
	for _, fl := range ast.Flows {
		out = append(out,
			fmt.Sprintf("  if (name === %s) return handleFlowCall(%s, spec.create_%s, spec.step_%s as unknown as (ctx: never, action: string, ruleInputs?: Record<string, unknown>, opts?: { principal?: string; authorizeGate?: (gate: string, requiredPrincipal: string) => boolean }) => Record<string, unknown>, payload, undefined, options).body;", jsonQ("step_"+fl.Name), jsonQ(fl.Name), fl.Name, fl.Name),
		)
	}
	out = append(out,
		"  return { ok: false, error: 'unknown_tool:' + name };",
		"}",
		"",
		"export function handleMcpJsonRpc(msg: Record<string, unknown>, options?: StubOptions): Record<string, unknown> | null {",
		"  const method = String(msg.method ?? '');",
		"  const reqId = msg.id ?? null;",
		"  if (method === 'notifications/initialized') return null;",
		"  if (method === 'initialize') {",
		"    return { jsonrpc: '2.0', id: reqId, result: { protocolVersion: MCP_PROTOCOL_VERSION, capabilities: { tools: {} }, serverInfo: { name: MCP_SERVER_NAME, version: '2.6.0' } } };",
		"  }",
		"  if (method === 'ping') return { jsonrpc: '2.0', id: reqId, result: {} };",
		"  if (method === 'tools/list') return { jsonrpc: '2.0', id: reqId, result: { tools: MCP_TOOLS } };",
		"  if (method === 'tools/call') {",
		"    const params = (msg.params && typeof msg.params === 'object') ? (msg.params as Record<string, unknown>) : {};",
		"    const tname = String(params.name ?? '');",
		"    const targs = (params.arguments && typeof params.arguments === 'object') ? (params.arguments as Record<string, unknown>) : {};",
		"    const res = callMcpTool(tname, targs, options);",
		"    const isError = !res.ok && String(res.error ?? '').startsWith('unknown_tool:');",
		"    return { jsonrpc: '2.0', id: reqId, result: { content: [{ type: 'text', text: JSON.stringify(res) }], isError } };",
		"  }",
		"  if (msg.id === undefined) return null;",
		"  return { jsonrpc: '2.0', id: reqId, error: { code: -32601, message: 'Method not found: ' + method } };",
		"}",
		"",
		"export async function serveMcpStdio(options?: StubOptions): Promise<void> {",
		"  const rlMod = await import('node:readline');",
		"  const rl = rlMod.createInterface({ input: process.stdin, crlfDelay: Infinity });",
		"  for await (const line of rl) {",
		"    const trimmed = line.trim();",
		"    if (!trimmed) continue;",
		"    let msg: Record<string, unknown>;",
		"    try {",
		"      msg = JSON.parse(trimmed) as Record<string, unknown>;",
		"    } catch (e) {",
		"      process.stdout.write(JSON.stringify({ jsonrpc: '2.0', id: null, error: { code: -32700, message: String(e) } }) + '\\n');",
		"      continue;",
		"    }",
		"    const resp = handleMcpJsonRpc(msg, options);",
		"    if (resp !== null) process.stdout.write(JSON.stringify(resp) + '\\n');",
		"  }",
		"}",
		"",
	)
	return strings.Join(out, "\n")
}

// ============================================================================
// Go HTTP & MCP Stubs (collision-free across multiple files in the same package, zero unused imports)
// ============================================================================

func stubInputsUseVec(ast ProgramAst) bool {
	has := func(fields []ResolvedField) bool {
		for _, f := range fields {
			if typeHasKind(f.Ty, TyVec) {
				return true
			}
		}
		return false
	}
	for _, r := range ast.Rules {
		if has(r.Resolved) {
			return true
		}
	}
	for _, m := range ast.Memories {
		if has(m.Resolved) {
			return true
		}
	}
	for _, tr := range ast.Transforms {
		if has(tr.ResolvedInputs) {
			return true
		}
	}
	return false
}

// emitGoStrictDecodeValue generates strict JSON decoding code for any nested RType: case-exact keys, required fields without zero-value defaults, and rejecting null elements.
func emitGoStrictDecodeValue(rawVar, dstExpr, pathExpr string, pathIsLit bool, ty RType, seq *int, ind string) []string {
	appendErr := func(suffix string) string {
		if pathIsLit {
			return ind + "errs = append(errs, " + jsonQ(pathExpr+":"+suffix) + ")"
		}
		return ind + "errs = append(errs, " + pathExpr + " + " + jsonQ(":"+suffix) + ")"
	}
	appendSubErr := func(subField, suffix string) string {
		if pathIsLit {
			return ind + "\terrs = append(errs, " + jsonQ(pathExpr+"."+subField+":"+suffix) + ")"
		}
		return ind + "\terrs = append(errs, " + pathExpr + " + " + jsonQ("."+subField+":"+suffix) + ")"
	}

	switch ty.Kind {
	case TyRecord:
		*seq++
		mVar := fmt.Sprintf("_m%d", *seq)
		errVar := fmt.Sprintf("_me%d", *seq)
		lines := []string{
			ind + "var " + mVar + " map[string]json.RawMessage",
			ind + "if " + errVar + " := json.Unmarshal(" + rawVar + ", &" + mVar + "); " + errVar + " != nil || " + mVar + " == nil {",
			"\t" + appendErr("bad_type"),
			ind + "} else {",
		}
		for _, rf := range ty.Fields {
			*seq++
			rvVar := fmt.Sprintf("_rv%d", *seq)
			okVar := fmt.Sprintf("_ok%d", *seq)
			trVar := fmt.Sprintf("_tr%d", *seq)
			subPath := pathExpr + "." + rf.Name
			subLit := true
			if !pathIsLit {
				subPath = "(" + pathExpr + " + " + jsonQ("."+rf.Name) + ")"
				subLit = false
			}
			lines = append(lines,
				ind+"\tif "+rvVar+", "+okVar+" := "+mVar+"["+jsonQ(rf.Name)+"]; !"+okVar+" {",
				"\t"+appendSubErr(rf.Name, "missing"),
				ind+"\t} else if "+trVar+" := bytes.TrimSpace("+rvVar+"); len("+trVar+") == 0 || string("+trVar+") == \"null\" {",
				"\t"+appendSubErr(rf.Name, "missing"),
				ind+"\t} else {",
			)
			lines = append(lines, emitGoStrictDecodeValue(trVar, dstExpr+"."+pascal(rf.Name), subPath, subLit, rf.Ty, seq, ind+"\t\t")...)
			lines = append(lines, ind+"\t}")
		}
		lines = append(lines, ind+"}")
		return lines

	case TyOpinion:
		*seq++
		mVar := fmt.Sprintf("_om%d", *seq)
		errVar := fmt.Sprintf("_oe%d", *seq)
		lines := []string{
			ind + "var " + mVar + " map[string]json.RawMessage",
			ind + "if " + errVar + " := json.Unmarshal(" + rawVar + ", &" + mVar + "); " + errVar + " != nil || " + mVar + " == nil {",
			"\t" + appendErr("bad_type"),
			ind + "} else {",
		}
		for _, comp := range []struct {
			key   string
			field string
		}{
			{"b", "B"}, {"d", "D"}, {"u", "U"}, {"a", "A"},
		} {
			*seq++
			rvVar := fmt.Sprintf("_orv%d", *seq)
			okVar := fmt.Sprintf("_ook%d", *seq)
			trVar := fmt.Sprintf("_otr%d", *seq)
			ueVar := fmt.Sprintf("_oue%d", *seq)
			lines = append(lines,
				ind+"\tif "+rvVar+", "+okVar+" := "+mVar+"["+jsonQ(comp.key)+"]; !"+okVar+" {",
				"\t"+appendSubErr(comp.key, "missing"),
				ind+"\t} else if "+trVar+" := bytes.TrimSpace("+rvVar+"); len("+trVar+") == 0 || string("+trVar+") == \"null\" {",
				"\t"+appendSubErr(comp.key, "missing"),
				ind+"\t} else if "+ueVar+" := json.Unmarshal("+trVar+", &"+dstExpr+"."+comp.field+"); "+ueVar+" != nil {",
				"\t"+appendSubErr(comp.key, "bad_type"),
				ind+"\t}",
			)
		}
		*seq++
		ancRv := fmt.Sprintf("_orv%d", *seq)
		ancOk := fmt.Sprintf("_ook%d", *seq)
		ancTr := fmt.Sprintf("_otr%d", *seq)
		ancErr := fmt.Sprintf("_oue%d", *seq)
		lines = append(lines,
			ind+"\tif "+ancRv+", "+ancOk+" := "+mVar+"[\"ancestry\"]; "+ancOk+" {",
			ind+"\t\tif "+ancTr+" := bytes.TrimSpace("+ancRv+"); len("+ancTr+") > 0 && string("+ancTr+") != \"null\" {",
			ind+"\t\t\tif "+ancErr+" := json.Unmarshal("+ancTr+", &"+dstExpr+".Ancestry); "+ancErr+" != nil {",
			"\t\t"+appendSubErr("ancestry", "bad_type"),
			ind+"\t\t\t}",
			ind+"\t\t}",
			ind+"\t}",
			ind+"}",
		)
		return lines

	case TyVec:
		*seq++
		arrVar := fmt.Sprintf("_arr%d", *seq)
		errVar := fmt.Sprintf("_ve%d", *seq)
		iVar := fmt.Sprintf("_i%d", *seq)
		evVar := fmt.Sprintf("_ev%d", *seq)
		etVar := fmt.Sprintf("_et%d", *seq)
		elemPathExpr := fmt.Sprintf("fmt.Sprintf(%s, %s)", jsonQ(pathExpr+"[%d]"), iVar)
		if !pathIsLit {
			elemPathExpr = fmt.Sprintf("fmt.Sprintf(\"%%s[%%d]\", %s, %s)", pathExpr, iVar)
		}
		lines := []string{
			ind + "var " + arrVar + " []json.RawMessage",
			ind + "if " + errVar + " := json.Unmarshal(" + rawVar + ", &" + arrVar + "); " + errVar + " != nil || " + arrVar + " == nil {",
			"\t" + appendErr("bad_type"),
			ind + "} else {",
			ind + "\t" + dstExpr + " = make(" + goType(ty) + ", len(" + arrVar + "))",
			ind + "\tfor " + iVar + ", " + evVar + " := range " + arrVar + " {",
			ind + "\t\t" + etVar + " := bytes.TrimSpace(" + evVar + ")",
			ind + "\t\tif len(" + etVar + ") == 0 || string(" + etVar + ") == \"null\" {",
			ind + "\t\t\terrs = append(errs, " + elemPathExpr + " + \":bad_type\")",
			ind + "\t\t} else {",
		}
		if ty.Elem != nil {
			lines = append(lines, emitGoStrictDecodeValue(etVar, dstExpr+"["+iVar+"]", elemPathExpr, false, *ty.Elem, seq, ind+"\t\t\t")...)
		} else {
			lines = append(lines,
				ind+"\t\t\tif err := json.Unmarshal("+etVar+", &"+dstExpr+"["+iVar+"]); err != nil {",
				ind+"\t\t\t\terrs = append(errs, "+elemPathExpr+" + \":bad_type\")",
				ind+"\t\t\t}",
			)
		}
		lines = append(lines,
			ind+"\t\t}",
			ind+"\t}",
			ind+"}",
		)
		return lines

	default:
		*seq++
		errVar := fmt.Sprintf("_ue%d", *seq)
		return []string{
			ind + "if " + errVar + " := json.Unmarshal(" + rawVar + ", &" + dstExpr + "); " + errVar + " != nil {",
			"\t" + appendErr("bad_type"),
			ind + "}",
		}
	}
}

func emitGoStrictDecodeFunc(fnName, structType string, fields []ResolvedField) []string {
	out := []string{
		"func " + fnName + "(raw []byte) (" + structType + ", []string) {",
		"\tvar out " + structType,
		"\tvar m map[string]json.RawMessage",
		"\tif err := json.Unmarshal(raw, &m); err != nil || m == nil {",
		"\t\treturn out, []string{\"invalid_json\"}",
		"\t}",
		"\tvar errs []string",
	}
	seq := 0
	for _, f := range fields {
		seq++
		rvVar := fmt.Sprintf("_rv%d", seq)
		okVar := fmt.Sprintf("_ok%d", seq)
		trVar := fmt.Sprintf("_tr%d", seq)
		out = append(out,
			"\tif "+rvVar+", "+okVar+" := m["+jsonQ(f.Name)+"]; !"+okVar+" {",
			"\t\terrs = append(errs, "+jsonQ(f.Name+":missing")+")",
			"\t} else if "+trVar+" := bytes.TrimSpace("+rvVar+"); len("+trVar+") == 0 || string("+trVar+") == \"null\" {",
			"\t\terrs = append(errs, "+jsonQ(f.Name+":missing")+")",
			"\t} else {",
		)
		out = append(out, emitGoStrictDecodeValue(trVar, "out."+pascal(f.Name), f.Name, true, f.Ty, &seq, "\t\t")...)
		out = append(out, "\t}")
	}
	out = append(out, "\treturn out, errs", "}")
	return out
}

func emitGoFlowDecodeRuleInputsFunc(fnName, decPrefix string, ast ProgramAst, flow FlowDecl) []string {
	unitKind := map[string]bool{}
	for _, r := range ast.Rules {
		unitKind[r.Name] = true
	}
	for _, m := range ast.Memories {
		unitKind[m.Name] = true
	}
	for _, tr := range ast.Transforms {
		unitKind[tr.Name] = true
	}
	used := flowUsedRuleNames(flow)
	var cases []string
	for _, rn := range used {
		if !unitKind[rn] {
			continue
		}
		cases = append(cases,
			"\t\tcase "+jsonQ(rn)+":",
			"\t\t\tin, errs := "+decPrefix+pascal(rn)+"(rv)",
			"\t\t\tif len(errs) > 0 { return nil, \"rule_failed:\"+k, errs }",
			"\t\t\tout[k] = in",
		)
	}
	if len(cases) == 0 {
		return []string{
			"func " + fnName + "(rawMap map[string]json.RawMessage) (map[string]any, string, []string) {",
			"\t_ = rawMap",
			"\treturn nil, \"\", nil",
			"}",
		}
	}
	out := []string{
		"func " + fnName + "(rawMap map[string]json.RawMessage) (map[string]any, string, []string) {",
		"\tif len(rawMap) == 0 { return nil, \"\", nil }",
		"\tout := make(map[string]any, len(rawMap))",
		"\tfor k, rv := range rawMap {",
		"\t\tswitch k {",
	}
	out = append(out, cases...)
	out = append(out,
		"\t\t}",
		"\t}",
		"\treturn out, \"\", nil",
		"}",
	)
	return out
}

func emitGoFlowPrincipalHelpers(prefix, kindTag string, ast ProgramAst) []string {
	reqType := "alang" + prefix + kindTag + "GateReq"
	edgeMapVar := "alang" + prefix + kindTag + "FlowPrincipals"
	extractFn := "alang" + prefix + kindTag + "ExtractPrincipal"
	checkFn := "alang" + prefix + kindTag + "CheckPrincipal"
	secretFn := "alang" + prefix + kindTag + "DefaultCtxSecret"
	signFn := "alang" + prefix + kindTag + "SignCtxToken"
	verifyFn := "alang" + prefix + kindTag + "VerifyCtxToken"
	verifierType := prefix + kindTag + "PrincipalVerifier"

	out := []string{
		"type " + verifierType + " func(gate, requiredPrincipal string, body map[string]json.RawMessage, headers map[string]string) bool",
		"",
		"type " + reqType + " struct { gate, principal string }",
		"",
		"var " + edgeMapVar + " = map[string]map[string][]" + reqType + "{",
	}
	for _, fl := range ast.Flows {
		edges := collectFlowEdgePrincipals(fl)
		if len(edges) == 0 {
			continue
		}
		keys := make([]string, 0, len(edges))
		for k := range edges {
			keys = append(keys, k)
		}
		sort.Strings(keys)
		out = append(out, "\t"+jsonQ(fl.Name)+": {")
		for _, k := range keys {
			var items []string
			for _, req := range edges[k] {
				items = append(items, fmt.Sprintf("{gate: %s, principal: %s}", jsonQ(req.Gate), jsonQ(req.Principal)))
			}
			out = append(out, "\t\t"+jsonQ(k)+": {"+strings.Join(items, ", ")+"},")
		}
		out = append(out, "\t},")
	}
	out = append(out,
		"}",
		"",
		"func "+secretFn+"() []byte {",
		"\tif s := os.Getenv(\"ALANG_CTX_SECRET\"); s != \"\" { return []byte(s) }",
		"\tb := make([]byte, 32)",
		"\t_, _ = rand.Read(b)",
		"\treturn b",
		"}",
		"",
		"func "+signFn+"(secret []byte, flowName string, ctx any) string {",
		"\tif len(secret) == 0 { return \"\" }",
		"\traw, err := json.Marshal(ctx)",
		"\tif err != nil { return \"\" }",
		"\tb64 := base64.RawURLEncoding.EncodeToString(raw)",
		"\tmac := hmac.New(sha256.New, secret)",
		"\t_, _ = mac.Write([]byte(\"alang-ctx-v1:\" + flowName + \":\" + b64))",
		"\treturn b64 + \".\" + hex.EncodeToString(mac.Sum(nil))",
		"}",
		"",
		"func "+verifyFn+"(secret []byte, flowName, token string, dst any) bool {",
		"\tif len(secret) == 0 { return false }",
		"\tdot := strings.IndexByte(token, '.')",
		"\tif dot <= 0 || dot >= len(token)-1 || strings.IndexByte(token[dot+1:], '.') >= 0 { return false }",
		"\tb64 := token[:dot]",
		"\tgotMac, err := hex.DecodeString(token[dot+1:])",
		"\tif err != nil { return false }",
		"\tmac := hmac.New(sha256.New, secret)",
		"\t_, _ = mac.Write([]byte(\"alang-ctx-v1:\" + flowName + \":\" + b64))",
		"\tif !hmac.Equal(gotMac, mac.Sum(nil)) { return false }",
		"\traw, err := base64.RawURLEncoding.DecodeString(b64)",
		"\tif err != nil { return false }",
		"\treturn json.Unmarshal(raw, dst) == nil",
		"}",
		"",
		"func "+extractFn+"(body map[string]json.RawMessage, headers map[string]string) string {",
		"\tif raw, ok := body[\"principal_kind\"]; ok {",
		"\t\tvar s string",
		"\t\tif json.Unmarshal(raw, &s) == nil && strings.TrimSpace(s) != \"\" { return strings.ToLower(strings.TrimSpace(s)) }",
		"\t}",
		"\tif raw, ok := body[\"token\"]; ok {",
		"\t\tvar tok struct { PrincipalKind string `json:\"principal_kind\"` }",
		"\t\tif json.Unmarshal(raw, &tok) == nil && strings.TrimSpace(tok.PrincipalKind) != \"\" { return strings.ToLower(strings.TrimSpace(tok.PrincipalKind)) }",
		"\t}",
		"\tfor k, v := range headers {",
		"\t\tif strings.EqualFold(k, \"X-Alang-Principal-Kind\") && strings.TrimSpace(v) != \"\" { return strings.ToLower(strings.TrimSpace(v)) }",
		"\t}",
		"\treturn \"\"",
		"}",
		"",
		"func "+checkFn+"(flowName, state, action string, body map[string]json.RawMessage, headers map[string]string, verifier "+verifierType+", allowInsecureDevMode bool) string {",
		"\treqs := "+edgeMapVar+"[flowName][state+\":\"+action]",
		"\tif len(reqs) == 0 { return \"\" }",
		"\tcaller := "+extractFn+"(body, headers)",
		"\tfor _, r := range reqs {",
		"\t\tif verifier != nil {",
		"\t\t\tif !verifier(r.gate, r.principal, body, headers) { return \"principal_forbidden:\" + r.gate + \":requires_\" + r.principal }",
		"\t\t} else if r.principal == \"agent\" {",
		"\t\t\tcontinue",
		"\t\t} else if allowInsecureDevMode {",
		"\t\t\tif caller != r.principal { return \"principal_forbidden:\" + r.gate + \":requires_\" + r.principal }",
		"\t\t} else {",
		"\t\t\treturn \"principal_forbidden:\" + r.gate + \":requires_\" + r.principal",
		"\t\t}",
		"\t}",
		"\treturn \"\"",
		"}",
	)
	return out
}

func emitGoHTTPStub(ast ProgramAst, sourceName, pkgName string) string {
	pkgName = sanitizeGoPkgName(pkgName)
	P := stubGoPrefix(ast, sourceName)
	modName := stubModuleName(ast, sourceName)
	hasFlows := len(ast.Flows) > 0

	imports := []string{`"bytes"`, `"encoding/json"`, `"io"`, `"net/http"`, `"strings"`}
	if hasFlows || stubInputsUseVec(ast) {
		imports = append(imports, `"fmt"`)
	}
	if hasFlows {
		imports = append(imports, `"crypto/hmac"`, `"crypto/rand"`, `"crypto/sha256"`, `"encoding/base64"`, `"encoding/hex"`, `"os"`, `"sync"`)
	}
	sort.Strings(imports)

	ruleNames := make([]string, 0, len(ast.Rules))
	for _, r := range ast.Rules {
		ruleNames = append(ruleNames, r.Name)
	}
	memNames := make([]string, 0, len(ast.Memories))
	for _, m := range ast.Memories {
		memNames = append(memNames, m.Name)
	}
	trNames := make([]string, 0, len(ast.Transforms))
	for _, t := range ast.Transforms {
		trNames = append(trNames, t.Name)
	}
	flowNames := make([]string, 0, len(ast.Flows))
	for _, f := range ast.Flows {
		flowNames = append(flowNames, f.Name)
	}

	out := []string{
		"// Code generated by alang --emit-http-stub. DO NOT EDIT.",
		"// Source: " + sanitizeCommentText(sourceName) + " (module " + modName + ")",
		"package " + pkgName,
		"",
		"import (",
	}
	for _, imp := range imports {
		out = append(out, "\t"+imp)
	}
	out = append(out, ")", "")

	// Strict JSON decode helpers (one per unit, prefixed to avoid collisions)
	decPfx := "alang" + P + "HTTPDecode"
	for _, r := range ast.Rules {
		out = append(out, emitGoStrictDecodeFunc(decPfx+pascal(r.Name), pascal(r.Name)+"Input", r.Resolved)...)
		out = append(out, "")
	}
	for _, m := range ast.Memories {
		out = append(out, emitGoStrictDecodeFunc(decPfx+pascal(m.Name), pascal(m.Name)+"Input", m.Resolved)...)
		out = append(out, "")
	}
	for _, tr := range ast.Transforms {
		out = append(out, emitGoStrictDecodeFunc(decPfx+pascal(tr.Name), pascal(tr.Name)+"Input", tr.ResolvedInputs)...)
		out = append(out, "")
	}
	if hasFlows {
		out = append(out, emitGoFlowPrincipalHelpers(P, "HTTP", ast)...)
		out = append(out, "")
		for _, fl := range ast.Flows {
			out = append(out, emitGoFlowDecodeRuleInputsFunc(decPfx+"FlowRules"+pascal(fl.Name), decPfx, ast, fl)...)
			out = append(out, "")
		}
	} else {
		out = append(out,
			"type "+P+"HTTPPrincipalVerifier func(gate, requiredPrincipal string, body map[string]json.RawMessage, headers map[string]string) bool",
			"",
		)
	}

	out = append(out,
		"type "+P+"HTTPServer struct {",
		"\tprefix               string",
		"\tverifier             "+P+"HTTPPrincipalVerifier",
		"\tctxSecret            []byte",
		"\tallowInsecureDevMode bool",
	)
	if hasFlows {
		out = append(out, "\tmu       sync.RWMutex", "\tseq      int64")
		for _, fl := range ast.Flows {
			out = append(out, "\tsess"+pascal(fl.Name)+" map[string]"+pascal(fl.Name)+"Context")
		}
	}
	out = append(out, "}", "",
		"func New"+P+"HTTPServer(prefix string, verifier "+P+"HTTPPrincipalVerifier) *"+P+"HTTPServer {",
		"\treturn &"+P+"HTTPServer{",
		"\t\tprefix:   strings.TrimRight(prefix, \"/\"),",
		"\t\tverifier: verifier,",
	)
	if hasFlows {
		out = append(out, "\t\tctxSecret: alang"+P+"HTTPDefaultCtxSecret(),")
	}
	for _, fl := range ast.Flows {
		out = append(out, "\t\tsess"+pascal(fl.Name)+": map[string]"+pascal(fl.Name)+"Context{},")
	}
	out = append(out,
		"\t}",
		"}",
		"",
		"func (s *"+P+"HTTPServer) WithCtxSecret(secret string) *"+P+"HTTPServer {",
	)
	if hasFlows {
		out = append(out, "\ts.mu.Lock()", "\tdefer s.mu.Unlock()")
	}
	out = append(out,
		"\tif secret != \"\" { s.ctxSecret = []byte(secret) }",
		"\treturn s",
		"}",
		"",
		"func (s *"+P+"HTTPServer) WithAllowInsecureDevMode(allow bool) *"+P+"HTTPServer {",
	)
	if hasFlows {
		out = append(out, "\ts.mu.Lock()", "\tdefer s.mu.Unlock()")
	}
	out = append(out,
		"\ts.allowInsecureDevMode = allow",
		"\treturn s",
		"}",
		"",
		"func (s *"+P+"HTTPServer) Dispatch(method, rawPath string, rawBody []byte, headers map[string]string) (int, map[string]any) {",
		"\tm := strings.ToUpper(strings.TrimSpace(method))",
		"\tpathPart := rawPath",
		"\tqueryPart := \"\"",
		"\tif idx := strings.IndexByte(rawPath, '?'); idx >= 0 {",
		"\t\tpathPart = rawPath[:idx]",
		"\t\tqueryPart = rawPath[idx+1:]",
		"\t}",
		"\t_ = queryPart",
		"\trel := pathPart",
		"\tif s.prefix != \"\" {",
		"\t\tif strings.HasPrefix(rel, s.prefix+\"/\") { rel = rel[len(s.prefix):] } else if rel == s.prefix { rel = \"/\" }",
		"\t}",
		"\ttrimmedBody := bytes.TrimSpace(rawBody)",
		"\tif len(trimmedBody) == 0 { trimmedBody = []byte(\"{}\") }",
		"\tif m == http.MethodGet && rel == \"/manifest\" {",
		"\t\treturn http.StatusOK, map[string]any{",
		"\t\t\t\"ok\": true, \"module\": "+jsonQ(modName)+",",
		"\t\t\t\"rules\": "+goStrSliceNonNil(ruleNames)+",",
		"\t\t\t\"memories\": "+goStrSliceNonNil(memNames)+",",
		"\t\t\t\"transforms\": "+goStrSliceNonNil(trNames)+",",
		"\t\t\t\"flows\": "+goStrSliceNonNil(flowNames)+",",
		"\t\t}",
		"\t}",
	)
	for _, r := range ast.Rules {
		RP := pascal(r.Name)
		out = append(out,
			"\tif m == http.MethodPost && rel == "+jsonQ("/rule/"+r.Name)+" {",
			"\t\tin, errs := "+decPfx+RP+"(trimmedBody)",
			"\t\tif len(errs) > 0 { return http.StatusUnprocessableEntity, map[string]any{\"ok\": false, \"errors\": errs} }",
			"\t\tres := Check"+RP+"(in)",
			"\t\tif !res.Ok { return http.StatusUnprocessableEntity, map[string]any{\"ok\": false, \"errors\": res.Errors} }",
			"\t\treturn http.StatusOK, map[string]any{\"ok\": true}",
			"\t}",
		)
	}
	for _, m := range ast.Memories {
		MP := pascal(m.Name)
		out = append(out,
			"\tif m == http.MethodPost && rel == "+jsonQ("/memory/"+m.Name)+" {",
			"\t\tin, errs := "+decPfx+MP+"(trimmedBody)",
			"\t\tif len(errs) > 0 { return http.StatusUnprocessableEntity, map[string]any{\"ok\": false, \"errors\": errs} }",
			"\t\tres := Check"+MP+"(in)",
			"\t\tif !res.Ok { return http.StatusUnprocessableEntity, map[string]any{\"ok\": false, \"errors\": res.Errors} }",
			"\t\treturn http.StatusOK, map[string]any{\"ok\": true}",
			"\t}",
		)
	}
	for _, tr := range ast.Transforms {
		TP := pascal(tr.Name)
		out = append(out,
			"\tif m == http.MethodPost && rel == "+jsonQ("/transform/"+tr.Name)+" {",
			"\t\tin, errs := "+decPfx+TP+"(trimmedBody)",
			"\t\tif len(errs) > 0 { return http.StatusUnprocessableEntity, map[string]any{\"ok\": false, \"errors\": errs} }",
			"\t\tres := Transform"+TP+"(in)",
			"\t\tif !res.Ok { return http.StatusUnprocessableEntity, map[string]any{\"ok\": false, \"errors\": res.Errors} }",
			"\t\treturn http.StatusOK, map[string]any{\"ok\": true, \"value\": res.Value}",
			"\t}",
		)
	}
	for _, fl := range ast.Flows {
		FP := pascal(fl.Name)
		out = append(out,
			"\tif m == http.MethodPost && rel == "+jsonQ("/flow/"+fl.Name)+" {",
			"\t\tvar rawMap map[string]json.RawMessage",
			"\t\tif err := json.Unmarshal(trimmedBody, &rawMap); err != nil || rawMap == nil {",
			"\t\t\treturn http.StatusBadRequest, map[string]any{\"ok\": false, \"error\": \"invalid_json\"}",
			"\t\t}",
			"\t\tif rawCtx, hasCtx := rawMap[\"ctx\"]; hasCtx && string(bytes.TrimSpace(rawCtx)) != \"null\" {",
			"\t\t\treturn http.StatusForbidden, map[string]any{\"ok\": false, \"error\": \"unsigned_ctx_forbidden\"}",
			"\t\t}",
			"\t\tvar req struct {",
			"\t\t\tSessionID  string                     `json:\"session_id\"`",
			"\t\t\tAction     string                     `json:\"action\"`",
			"\t\t\tRuleInputs map[string]json.RawMessage `json:\"rule_inputs\"`",
			"\t\t}",
			"\t\tif err := json.Unmarshal(trimmedBody, &req); err != nil {",
			"\t\t\treturn http.StatusBadRequest, map[string]any{\"ok\": false, \"error\": \"invalid_json\"}",
			"\t\t}",
			"\t\ts.mu.RLock()",
			"\t\tsecret := s.ctxSecret",
			"\t\tallowDev := s.allowInsecureDevMode",
			"\t\ts.mu.RUnlock()",
			"\t\tact := strings.TrimSpace(req.Action)",
			"\t\tsid := strings.TrimSpace(req.SessionID)",
			"\t\tif act == \"\" || act == \"__create__\" {",
			"\t\t\tctx := Create"+FP+"()",
			"\t\t\ts.mu.Lock()",
			"\t\t\tif sid == \"\" { s.seq++; sid = fmt.Sprintf(\"sess_%d\", s.seq) }",
			"\t\t\ts.sess"+FP+"[sid] = ctx",
			"\t\t\ts.mu.Unlock()",
			"\t\t\treturn http.StatusOK, map[string]any{\"ok\": true, \"session_id\": sid, \"ctx\": ctx, \"ctx_token\": alang"+P+"HTTPSignCtxToken(secret, "+jsonQ(fl.Name)+", ctx), \"effects\": []string{}}",
			"\t\t}",
			"\t\tvar ctx "+FP+"Context",
			"\t\tstateless := false",
			"\t\tif rawTok, hasTok := rawMap[\"ctx_token\"]; hasTok && string(bytes.TrimSpace(rawTok)) != \"null\" {",
			"\t\t\tvar tokStr string",
			"\t\t\tif json.Unmarshal(rawTok, &tokStr) != nil || !alang"+P+"HTTPVerifyCtxToken(secret, "+jsonQ(fl.Name)+", tokStr, &ctx) {",
			"\t\t\t\treturn http.StatusForbidden, map[string]any{\"ok\": false, \"error\": \"invalid_ctx_token\"}",
			"\t\t\t}",
			"\t\t\tif ctx.LoopCounts == nil { ctx.LoopCounts = map[string]int{} }",
			"\t\t\tstateless = true",
			"\t\t} else if sid != \"\" {",
			"\t\t\ts.mu.RLock()",
			"\t\t\tfoundCtx, exists := s.sess"+FP+"[sid]",
			"\t\t\ts.mu.RUnlock()",
			"\t\t\tif !exists { return http.StatusNotFound, map[string]any{\"ok\": false, \"error\": \"session_not_found\"} }",
			"\t\t\tctx = foundCtx",
			"\t\t} else {",
			"\t\t\tctx = Create"+FP+"()",
			"\t\t\ts.mu.Lock()",
			"\t\t\ts.seq++",
			"\t\t\tsid = fmt.Sprintf(\"sess_%d\", s.seq)",
			"\t\t\ts.mu.Unlock()",
			"\t\t}",
			"\t\tif pErr := alang"+P+"HTTPCheckPrincipal("+jsonQ(fl.Name)+", ctx.State, act, rawMap, headers, s.verifier, allowDev); pErr != \"\" {",
			"\t\t\treturn http.StatusForbidden, map[string]any{\"ok\": false, \"error\": pErr}",
			"\t\t}",
			"\t\trInputs, rErrCode, rErrs := "+decPfx+"FlowRules"+FP+"(req.RuleInputs)",
			"\t\tif rErrCode != \"\" {",
			"\t\t\treturn http.StatusUnprocessableEntity, map[string]any{\"ok\": false, \"error\": rErrCode, \"rule_errors\": rErrs}",
			"\t\t}",
			"\t\tstepRes := Step"+FP+"WithPrincipal(ctx, act, rInputs, \"agent\", func(string, string) bool { return true })",
			"\t\tif !stepRes.Ok {",
			"\t\t\tst := http.StatusConflict",
			"\t\t\tif strings.HasPrefix(stepRes.Error, \"principal_forbidden:\") { st = http.StatusForbidden } else if strings.HasPrefix(stepRes.Error, \"rule_failed:\") { st = http.StatusUnprocessableEntity }",
			"\t\t\toutMap := map[string]any{\"ok\": false, \"error\": stepRes.Error}",
			"\t\t\tif len(stepRes.RuleErrors) > 0 { outMap[\"rule_errors\"] = stepRes.RuleErrors }",
			"\t\t\treturn st, outMap",
			"\t\t}",
			"\t\tif !stateless && sid != \"\" {",
			"\t\t\ts.mu.Lock()",
			"\t\t\ts.sess"+FP+"[sid] = stepRes.Ctx",
			"\t\t\ts.mu.Unlock()",
			"\t\t}",
			"\t\teffs := stepRes.Effects",
			"\t\tif effs == nil { effs = []string{} }",
			"\t\toutMap := map[string]any{\"ok\": true, \"ctx\": stepRes.Ctx, \"ctx_token\": alang"+P+"HTTPSignCtxToken(secret, "+jsonQ(fl.Name)+", stepRes.Ctx), \"effects\": effs}",
			"\t\tif !stateless && sid != \"\" { outMap[\"session_id\"] = sid }",
			"\t\treturn http.StatusOK, outMap",
			"\t}",
			"\tif m == http.MethodGet && rel == "+jsonQ("/flow/"+fl.Name)+" {",
			"\t\tsid := \"\"",
			"\t\tfor _, pair := range strings.Split(queryPart, \"&\") {",
			"\t\t\tif strings.HasPrefix(pair, \"session_id=\") { sid = strings.TrimPrefix(pair, \"session_id=\") }",
			"\t\t}",
			"\t\ts.mu.RLock()",
			"\t\tfoundCtx, exists := s.sess"+FP+"[sid]",
			"\t\tsecret := s.ctxSecret",
			"\t\ts.mu.RUnlock()",
			"\t\tif !exists { return http.StatusNotFound, map[string]any{\"ok\": false, \"error\": \"session_not_found\"} }",
			"\t\treturn http.StatusOK, map[string]any{\"ok\": true, \"session_id\": sid, \"ctx\": foundCtx, \"ctx_token\": alang"+P+"HTTPSignCtxToken(secret, "+jsonQ(fl.Name)+", foundCtx)}",
			"\t}",
		)
	}
	out = append(out,
		"\treturn http.StatusNotFound, map[string]any{\"ok\": false, \"error\": \"not_found\", \"path\": rel}",
		"}",
		"",
		"func (s *"+P+"HTTPServer) ServeHTTP(w http.ResponseWriter, r *http.Request) {",
		"\tconst maxHTTPBodyBytes = 4 * 1024 * 1024",
		"\tbody, _ := io.ReadAll(io.LimitReader(r.Body, maxHTTPBodyBytes+1))",
		"\tif len(body) > maxHTTPBodyBytes {",
		"\t\tw.Header().Set(\"Content-Type\", \"application/json; charset=utf-8\")",
		"\t\tw.WriteHeader(http.StatusRequestEntityTooLarge)",
		"\t\t_ = json.NewEncoder(w).Encode(map[string]any{\"ok\": false, \"error\": \"payload_too_large\"})",
		"\t\treturn",
		"\t}",
		"\thdrs := make(map[string]string, len(r.Header))",
		"\tfor k, vs := range r.Header {",
		"\t\tif len(vs) > 0 { hdrs[k] = vs[0] }",
		"\t}",
		"\tfullPath := r.URL.Path",
		"\tif r.URL.RawQuery != \"\" { fullPath += \"?\" + r.URL.RawQuery }",
		"\tstatus, resp := s.Dispatch(r.Method, fullPath, body, hdrs)",
		"\tw.Header().Set(\"Content-Type\", \"application/json; charset=utf-8\")",
		"\tw.WriteHeader(status)",
		"\t_ = json.NewEncoder(w).Encode(resp)",
		"}",
		"",
		"func Register"+P+"HTTPRoutes(mux *http.ServeMux, prefix string, verifier "+P+"HTTPPrincipalVerifier) *"+P+"HTTPServer {",
		"\ts := New"+P+"HTTPServer(prefix, verifier)",
		"\tp := strings.TrimRight(prefix, \"/\")",
		"\tmux.Handle(p+\"/manifest\", s)",
	)
	for _, r := range ast.Rules {
		out = append(out, "\tmux.Handle(p+"+jsonQ("/rule/"+r.Name)+", s)")
	}
	for _, m := range ast.Memories {
		out = append(out, "\tmux.Handle(p+"+jsonQ("/memory/"+m.Name)+", s)")
	}
	for _, tr := range ast.Transforms {
		out = append(out, "\tmux.Handle(p+"+jsonQ("/transform/"+tr.Name)+", s)")
	}
	for _, fl := range ast.Flows {
		out = append(out, "\tmux.Handle(p+"+jsonQ("/flow/"+fl.Name)+", s)")
	}
	out = append(out, "\treturn s", "}", "")
	return strings.Join(out, "\n")
}

func emitGoMCPStub(ast ProgramAst, sourceName, pkgName string) string {
	pkgName = sanitizeGoPkgName(pkgName)
	P := stubGoPrefix(ast, sourceName)
	modName := stubModuleName(ast, sourceName)
	hasFlows := len(ast.Flows) > 0
	toolsJSON, _ := json.Marshal(buildStubMCPToolDefs(ast))

	imports := []string{`"bufio"`, `"bytes"`, `"encoding/json"`, `"io"`, `"os"`, `"strings"`}
	if hasFlows || stubInputsUseVec(ast) {
		imports = append(imports, `"fmt"`)
	}
	if hasFlows {
		imports = append(imports, `"crypto/hmac"`, `"crypto/rand"`, `"crypto/sha256"`, `"encoding/base64"`, `"encoding/hex"`, `"sync"`)
	}
	sort.Strings(imports)

	out := []string{
		"// Code generated by alang --emit-mcp-stub. DO NOT EDIT.",
		"// Source: " + sanitizeCommentText(sourceName) + " (module " + modName + ")",
		"package " + pkgName,
		"",
		"import (",
	}
	for _, imp := range imports {
		out = append(out, "\t"+imp)
	}
	out = append(out, ")", "")

	decPfx := "alang" + P + "MCPDecode"
	for _, r := range ast.Rules {
		out = append(out, emitGoStrictDecodeFunc(decPfx+pascal(r.Name), pascal(r.Name)+"Input", r.Resolved)...)
		out = append(out, "")
	}
	for _, m := range ast.Memories {
		out = append(out, emitGoStrictDecodeFunc(decPfx+pascal(m.Name), pascal(m.Name)+"Input", m.Resolved)...)
		out = append(out, "")
	}
	for _, tr := range ast.Transforms {
		out = append(out, emitGoStrictDecodeFunc(decPfx+pascal(tr.Name), pascal(tr.Name)+"Input", tr.ResolvedInputs)...)
		out = append(out, "")
	}
	if hasFlows {
		out = append(out, emitGoFlowPrincipalHelpers(P, "MCP", ast)...)
		out = append(out, "")
		for _, fl := range ast.Flows {
			out = append(out, emitGoFlowDecodeRuleInputsFunc(decPfx+"FlowRules"+pascal(fl.Name), decPfx, ast, fl)...)
			out = append(out, "")
		}
	} else {
		out = append(out,
			"type "+P+"MCPPrincipalVerifier func(gate, requiredPrincipal string, body map[string]json.RawMessage, headers map[string]string) bool",
			"",
		)
	}

	out = append(out,
		"const alang"+P+"MCPToolsJSON = "+jsonQ(string(toolsJSON)),
		"",
		"func "+P+"MCPTools() []map[string]any {",
		"\tvar tools []map[string]any",
		"\t_ = json.Unmarshal([]byte(alang"+P+"MCPToolsJSON), &tools)",
		"\treturn tools",
		"}",
		"",
		"type "+P+"MCPDispatcher struct {",
		"\tverifier             "+P+"MCPPrincipalVerifier",
		"\tctxSecret            []byte",
		"\tallowInsecureDevMode bool",
	)
	if hasFlows {
		out = append(out, "\tmu       sync.RWMutex", "\tseq      int64")
		for _, fl := range ast.Flows {
			out = append(out, "\tsess"+pascal(fl.Name)+" map[string]"+pascal(fl.Name)+"Context")
		}
	}
	out = append(out, "}", "",
		"func New"+P+"MCPDispatcher(verifier "+P+"MCPPrincipalVerifier) *"+P+"MCPDispatcher {",
		"\treturn &"+P+"MCPDispatcher{",
		"\t\tverifier: verifier,",
	)
	if hasFlows {
		out = append(out, "\t\tctxSecret: alang"+P+"MCPDefaultCtxSecret(),")
	}
	for _, fl := range ast.Flows {
		out = append(out, "\t\tsess"+pascal(fl.Name)+": map[string]"+pascal(fl.Name)+"Context{},")
	}
	out = append(out,
		"\t}",
		"}",
		"",
		"func (d *"+P+"MCPDispatcher) WithCtxSecret(secret string) *"+P+"MCPDispatcher {",
	)
	if hasFlows {
		out = append(out, "\td.mu.Lock()", "\tdefer d.mu.Unlock()")
	}
	out = append(out,
		"\tif secret != \"\" { d.ctxSecret = []byte(secret) }",
		"\treturn d",
		"}",
		"",
		"func (d *"+P+"MCPDispatcher) WithAllowInsecureDevMode(allow bool) *"+P+"MCPDispatcher {",
	)
	if hasFlows {
		out = append(out, "\td.mu.Lock()", "\tdefer d.mu.Unlock()")
	}
	out = append(out,
		"\td.allowInsecureDevMode = allow",
		"\treturn d",
		"}",
		"",
		"func (d *"+P+"MCPDispatcher) CallTool(name string, rawArgs json.RawMessage) (map[string]any, bool) {",
		"\ttrimmed := bytes.TrimSpace(rawArgs)",
		"\tif len(trimmed) == 0 { trimmed = []byte(\"{}\") }",
		"\tswitch name {",
	)
	for _, r := range ast.Rules {
		RP := pascal(r.Name)
		out = append(out,
			"\tcase "+jsonQ("check_"+r.Name)+":",
			"\t\tin, errs := "+decPfx+RP+"(trimmed)",
			"\t\tif len(errs) > 0 { return map[string]any{\"ok\": false, \"errors\": errs}, false }",
			"\t\tres := Check"+RP+"(in)",
			"\t\tif !res.Ok { return map[string]any{\"ok\": false, \"errors\": res.Errors}, false }",
			"\t\treturn map[string]any{\"ok\": true}, false",
		)
	}
	for _, m := range ast.Memories {
		MP := pascal(m.Name)
		out = append(out,
			"\tcase "+jsonQ("check_"+m.Name)+":",
			"\t\tin, errs := "+decPfx+MP+"(trimmed)",
			"\t\tif len(errs) > 0 { return map[string]any{\"ok\": false, \"errors\": errs}, false }",
			"\t\tres := Check"+MP+"(in)",
			"\t\tif !res.Ok { return map[string]any{\"ok\": false, \"errors\": res.Errors}, false }",
			"\t\treturn map[string]any{\"ok\": true}, false",
		)
	}
	for _, tr := range ast.Transforms {
		TP := pascal(tr.Name)
		out = append(out,
			"\tcase "+jsonQ("transform_"+tr.Name)+":",
			"\t\tin, errs := "+decPfx+TP+"(trimmed)",
			"\t\tif len(errs) > 0 { return map[string]any{\"ok\": false, \"errors\": errs}, false }",
			"\t\tres := Transform"+TP+"(in)",
			"\t\tif !res.Ok { return map[string]any{\"ok\": false, \"errors\": res.Errors}, false }",
			"\t\treturn map[string]any{\"ok\": true, \"value\": res.Value}, false",
		)
	}
	for _, fl := range ast.Flows {
		FP := pascal(fl.Name)
		out = append(out,
			"\tcase "+jsonQ("step_"+fl.Name)+":",
			"\t\tvar rawMap map[string]json.RawMessage",
			"\t\tif err := json.Unmarshal(trimmed, &rawMap); err != nil || rawMap == nil {",
			"\t\t\treturn map[string]any{\"ok\": false, \"error\": \"invalid_json\"}, false",
			"\t\t}",
			"\t\tif rawCtx, hasCtx := rawMap[\"ctx\"]; hasCtx && string(bytes.TrimSpace(rawCtx)) != \"null\" {",
			"\t\t\treturn map[string]any{\"ok\": false, \"error\": \"unsigned_ctx_forbidden\"}, false",
			"\t\t}",
			"\t\tvar req struct {",
			"\t\t\tSessionID  string                     `json:\"session_id\"`",
			"\t\t\tAction     string                     `json:\"action\"`",
			"\t\t\tRuleInputs map[string]json.RawMessage `json:\"rule_inputs\"`",
			"\t\t}",
			"\t\tif err := json.Unmarshal(trimmed, &req); err != nil {",
			"\t\t\treturn map[string]any{\"ok\": false, \"error\": \"invalid_json\"}, false",
			"\t\t}",
			"\t\td.mu.RLock()",
			"\t\tsecret := d.ctxSecret",
			"\t\tallowDev := d.allowInsecureDevMode",
			"\t\td.mu.RUnlock()",
			"\t\tact := strings.TrimSpace(req.Action)",
			"\t\tsid := strings.TrimSpace(req.SessionID)",
			"\t\tif act == \"\" || act == \"__create__\" {",
			"\t\t\tctx := Create"+FP+"()",
			"\t\t\td.mu.Lock()",
			"\t\t\tif sid == \"\" { d.seq++; sid = fmt.Sprintf(\"sess_%d\", d.seq) }",
			"\t\t\td.sess"+FP+"[sid] = ctx",
			"\t\t\td.mu.Unlock()",
			"\t\t\treturn map[string]any{\"ok\": true, \"session_id\": sid, \"ctx\": ctx, \"ctx_token\": alang"+P+"MCPSignCtxToken(secret, "+jsonQ(fl.Name)+", ctx), \"effects\": []string{}}, false",
			"\t\t}",
			"\t\tvar ctx "+FP+"Context",
			"\t\tstateless := false",
			"\t\tif rawTok, hasTok := rawMap[\"ctx_token\"]; hasTok && string(bytes.TrimSpace(rawTok)) != \"null\" {",
			"\t\t\tvar tokStr string",
			"\t\t\tif json.Unmarshal(rawTok, &tokStr) != nil || !alang"+P+"MCPVerifyCtxToken(secret, "+jsonQ(fl.Name)+", tokStr, &ctx) {",
			"\t\t\t\treturn map[string]any{\"ok\": false, \"error\": \"invalid_ctx_token\"}, false",
			"\t\t\t}",
			"\t\t\tif ctx.LoopCounts == nil { ctx.LoopCounts = map[string]int{} }",
			"\t\t\tstateless = true",
			"\t\t} else if sid != \"\" {",
			"\t\t\td.mu.RLock()",
			"\t\t\tfoundCtx, exists := d.sess"+FP+"[sid]",
			"\t\t\td.mu.RUnlock()",
			"\t\t\tif !exists { return map[string]any{\"ok\": false, \"error\": \"session_not_found\"}, false }",
			"\t\t\tctx = foundCtx",
			"\t\t} else {",
			"\t\t\tctx = Create"+FP+"()",
			"\t\t\td.mu.Lock()",
			"\t\t\td.seq++",
			"\t\t\tsid = fmt.Sprintf(\"sess_%d\", d.seq)",
			"\t\t\td.mu.Unlock()",
			"\t\t}",
			"\t\tif pErr := alang"+P+"MCPCheckPrincipal("+jsonQ(fl.Name)+", ctx.State, act, rawMap, nil, d.verifier, allowDev); pErr != \"\" {",
			"\t\t\treturn map[string]any{\"ok\": false, \"error\": pErr}, false",
			"\t\t}",
			"\t\trInputs, rErrCode, rErrs := "+decPfx+"FlowRules"+FP+"(req.RuleInputs)",
			"\t\tif rErrCode != \"\" {",
			"\t\t\treturn map[string]any{\"ok\": false, \"error\": rErrCode, \"rule_errors\": rErrs}, false",
			"\t\t}",
			"\t\tstepRes := Step"+FP+"WithPrincipal(ctx, act, rInputs, \"agent\", func(string, string) bool { return true })",
			"\t\tif !stepRes.Ok {",
			"\t\t\toutMap := map[string]any{\"ok\": false, \"error\": stepRes.Error}",
			"\t\t\tif len(stepRes.RuleErrors) > 0 { outMap[\"rule_errors\"] = stepRes.RuleErrors }",
			"\t\t\treturn outMap, false",
			"\t\t}",
			"\t\tif !stateless && sid != \"\" {",
			"\t\t\td.mu.Lock()",
			"\t\t\td.sess"+FP+"[sid] = stepRes.Ctx",
			"\t\t\td.mu.Unlock()",
			"\t\t}",
			"\t\teffs := stepRes.Effects",
			"\t\tif effs == nil { effs = []string{} }",
			"\t\toutMap := map[string]any{\"ok\": true, \"ctx\": stepRes.Ctx, \"ctx_token\": alang"+P+"MCPSignCtxToken(secret, "+jsonQ(fl.Name)+", stepRes.Ctx), \"effects\": effs}",
			"\t\tif !stateless && sid != \"\" { outMap[\"session_id\"] = sid }",
			"\t\treturn outMap, false",
		)
	}
	out = append(out,
		"\tdefault:",
		"\t\treturn map[string]any{\"ok\": false, \"error\": \"unknown_tool:\" + name}, true",
		"\t}",
		"}",
		"",
		"func (d *"+P+"MCPDispatcher) HandleJSONRPC(rawReq []byte) ([]byte, error) {",
		"\tvar req struct {",
		"\t\tJSONRPC string          `json:\"jsonrpc\"`",
		"\t\tID      any             `json:\"id\"`",
		"\t\tMethod  string          `json:\"method\"`",
		"\t\tParams  json.RawMessage `json:\"params\"`",
		"\t}",
		"\tif err := json.Unmarshal(rawReq, &req); err != nil {",
		"\t\treturn json.Marshal(map[string]any{\"jsonrpc\": \"2.0\", \"id\": nil, \"error\": map[string]any{\"code\": -32700, \"message\": err.Error()}})",
		"\t}",
		"\tswitch req.Method {",
		"\tcase \"notifications/initialized\":",
		"\t\treturn nil, nil",
		"\tcase \"initialize\":",
		"\t\treturn json.Marshal(map[string]any{",
		"\t\t\t\"jsonrpc\": \"2.0\", \"id\": req.ID,",
		"\t\t\t\"result\": map[string]any{",
		"\t\t\t\t\"protocolVersion\": \"2024-11-05\",",
		"\t\t\t\t\"capabilities\":    map[string]any{\"tools\": map[string]any{}},",
		"\t\t\t\t\"serverInfo\":      map[string]any{\"name\": "+jsonQ("alang-"+modName)+", \"version\": \"2.6.0\"},",
		"\t\t\t},",
		"\t\t})",
		"\tcase \"ping\":",
		"\t\treturn json.Marshal(map[string]any{\"jsonrpc\": \"2.0\", \"id\": req.ID, \"result\": map[string]any{}})",
		"\tcase \"tools/list\":",
		"\t\treturn json.Marshal(map[string]any{\"jsonrpc\": \"2.0\", \"id\": req.ID, \"result\": map[string]any{\"tools\": "+P+"MCPTools()}})",
		"\tcase \"tools/call\":",
		"\t\tvar p struct {",
		"\t\t\tName      string          `json:\"name\"`",
		"\t\t\tArguments json.RawMessage `json:\"arguments\"`",
		"\t\t}",
		"\t\t_ = json.Unmarshal(req.Params, &p)",
		"\t\tres, isErr := d.CallTool(p.Name, p.Arguments)",
		"\t\ttxt, _ := json.Marshal(res)",
		"\t\treturn json.Marshal(map[string]any{",
		"\t\t\t\"jsonrpc\": \"2.0\", \"id\": req.ID,",
		"\t\t\t\"result\": map[string]any{",
		"\t\t\t\t\"content\": []map[string]any{{\"type\": \"text\", \"text\": string(txt)}},",
		"\t\t\t\t\"isError\": isErr,",
		"\t\t\t},",
		"\t\t})",
		"\tdefault:",
		"\t\tif req.ID == nil { return nil, nil }",
		"\t\treturn json.Marshal(map[string]any{\"jsonrpc\": \"2.0\", \"id\": req.ID, \"error\": map[string]any{\"code\": -32601, \"message\": \"Method not found: \" + req.Method}})",
		"\t}",
		"}",
		"",
		"func (d *"+P+"MCPDispatcher) ServeStdio(in io.Reader, out io.Writer) error {",
		"\tif in == nil { in = os.Stdin }",
		"\tif out == nil { out = os.Stdout }",
		"\tsc := bufio.NewScanner(in)",
		"\tsc.Buffer(make([]byte, 0, 64*1024), 8*1024*1024)",
		"\tfor sc.Scan() {",
		"\t\tline := strings.TrimSpace(sc.Text())",
		"\t\tif line == \"\" { continue }",
		"\t\tresp, err := d.HandleJSONRPC([]byte(line))",
		"\t\tif err != nil { return err }",
		"\t\tif len(resp) > 0 {",
		"\t\t\tif _, wErr := out.Write(append(resp, '\\n')); wErr != nil { return wErr }",
		"\t\t}",
		"\t}",
		"\treturn sc.Err()",
		"}",
		"",
		"func Call"+P+"MCPTool(name string, rawArgs json.RawMessage) (map[string]any, bool) {",
		"\treturn New"+P+"MCPDispatcher(nil).CallTool(name, rawArgs)",
		"}",
		"",
		"func Serve"+P+"MCPStdio(in io.Reader, out io.Writer) error {",
		"\treturn New"+P+"MCPDispatcher(nil).ServeStdio(in, out)",
		"}",
		"",
	)
	return strings.Join(out, "\n")
}

func goStrSliceNonNil(items []string) string {
	if len(items) == 0 {
		return "[]string{}"
	}
	return goStrSlice(items)
}
