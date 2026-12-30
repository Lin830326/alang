#!/usr/bin/env node
// Transparent stdio MCP telemetry proxy: wraps `alang mcp` and logs each tools/call
// (tool name, request/response size, latency, error status, and repeated guide lookups)
// while forwarding all messages unmodified (invisible to the model).
// Usage: node mcp-telemetry-proxy.mjs --pairing neon+hydrgon --out logs/mcp_neon_hydrgon.jsonl [--alang alang]
import { spawn } from 'node:child_process';
import { appendFileSync, mkdirSync } from 'node:fs';
import { dirname, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

function argVal(flag, fallback) {
  const i = process.argv.indexOf(flag);
  return i >= 0 && process.argv[i + 1] ? process.argv[i + 1] : fallback;
}

export function startProxy({ pairing, outPath, alangBin = 'alang', stdin = process.stdin, stdout = process.stdout }) {
  const out = resolve(outPath);
  mkdirSync(dirname(out), { recursive: true });
  const child = spawn(alangBin, ['mcp'], { stdio: ['pipe', 'pipe', 'inherit'], windowsHide: true });
  const pending = new Map(); // id -> { tool, op, reqBytes, start }
  let guideCalls = 0;
  let seq = 0;

  const write = (rec) => appendFileSync(out, JSON.stringify({ ts: new Date().toISOString(), pairing, ...rec }) + '\n', 'utf8');

  function onClientLine(line) {
    child.stdin.write(line + '\n');
    let msg;
    try {
      msg = JSON.parse(line);
    } catch {
      return;
    }
    if (msg.method === 'tools/call' && msg.id !== undefined) {
      const tool = msg.params?.name ?? '';
      const args = msg.params?.arguments ?? {};
      if (tool === 'alang_guide') guideCalls += 1;
      pending.set(msg.id, {
        tool,
        op: typeof args.op === 'string' ? args.op : undefined,
        argKeys: Object.keys(args),
        reqBytes: Buffer.byteLength(line, 'utf8'),
        start: performance.now(),
        guideCallsSoFar: guideCalls,
      });
    }
  }

  function onServerLine(line) {
    stdout.write(line + '\n');
    let msg;
    try {
      msg = JSON.parse(line);
    } catch {
      return;
    }
    if (msg.id === undefined || !pending.has(msg.id)) return;
    const p = pending.get(msg.id);
    pending.delete(msg.id);
    const text = msg.result?.content?.map((c) => c.text ?? '').join('\n') ?? '';
    const isError = Boolean(msg.error) || Boolean(msg.result?.isError);
    seq += 1;
    write({
      seq,
      tool: p.tool,
      op: p.op,
      argKeys: p.argKeys,
      reqBytes: p.reqBytes,
      resBytes: Buffer.byteLength(line, 'utf8'),
      latencyMs: Math.round((performance.now() - p.start) * 100) / 100,
      isError,
      errorSnippet: isError ? (msg.error?.message ?? text).slice(0, 240) : undefined,
      repeatedGuideLookups: p.tool === 'alang_guide' ? p.guideCallsSoFar : undefined,
    });
  }

  function lineSplitter(onLine) {
    let buf = '';
    return (chunk) => {
      buf += chunk.toString('utf8');
      let idx;
      while ((idx = buf.indexOf('\n')) >= 0) {
        const line = buf.slice(0, idx).replace(/\r$/, '');
        buf = buf.slice(idx + 1);
        if (line.trim() !== '') onLine(line);
      }
    };
  }

  stdin.on('data', lineSplitter(onClientLine));
  child.stdout.on('data', lineSplitter(onServerLine));
  stdin.on('end', () => child.stdin.end());
  const done = new Promise((res) => child.on('exit', (code) => res(code ?? 0)));
  return { child, done, close: () => child.stdin.end() };
}

const isMain = process.argv[1] && resolve(process.argv[1]) === resolve(fileURLToPath(import.meta.url));
if (isMain) {
  const pairing = argVal('--pairing', 'unknown');
  const outPath = argVal('--out', `logs/mcp_${pairing.replace(/[^a-z0-9]+/gi, '_')}.jsonl`);
  const alangBin = argVal('--alang', 'alang');
  const { done } = startProxy({ pairing, outPath, alangBin });
  process.on('SIGINT', () => process.exit(0));
  done.then((code) => process.exit(code));
}
