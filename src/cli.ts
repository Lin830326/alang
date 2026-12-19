/**
 * alang CLI（支援單檔與整個資料夾批次檢查／編譯，輸出一律為結構化 JSON）：
 *   Legacy 純 TS 子集：check / build (--target ts|py) / explain / smt / mermaid / version
 *   v2.3.1 自動委派純 Go 核心引擎（dist/alang.exe | dist/alang | PATH alang）：
 *     ir / run / memory / a2a / bus / grammar / complete / cert / cas / serve / lsp / mcp、
 *     --target wasm|skill|alir|albc|go|rust、.alir/.albc 檔案或含 v1/v2 原語的 .alang 規格
 */

import { spawnSync } from 'node:child_process';
import { existsSync, mkdirSync, readdirSync, readFileSync, statSync, writeFileSync } from 'node:fs';
import { basename, dirname, join, relative, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { emitMermaid } from './emitter_ts.ts';
import { emitExplain } from './explain.ts';
import { compile } from './pipeline.ts';
import type { TargetLang } from './pipeline.ts';
import { generateSmtLib2 } from './verifier_rule.ts';

const VERSION = '2.3.1';

const DELEGATE_SUBCMDS = new Set([
  'ir',
  'run',
  'memory',
  'a2a',
  'bus',
  'grammar',
  'complete',
  'cert',
  'cas',
  'serve',
  'lsp',
  'mcp',
  'guide',
  'example',
  'examples',
  'lens',
  'help',
]);

const DELEGATE_TARGETS = new Set(['wasm', 'skill', 'alir', 'albc', 'go', 'rust']);

const V1_V2_MARKERS = [
  '(import ',
  '(memory ',
  '(protocol ',
  '(record ',
  '(vec ',
  'opinion',
  'forall_vec',
  'exists_vec',
  'scale_mul',
  'vec_map_sum',
  'vec_sum',
  'vec_lit',
  '(skill ',
  'promote_quorum',
  'promote_verified',
  '(ensures ',
  '(world ',
];

function usage(): never {
  console.error(
    '用法：\n' +
      '  alang check    <file_or_dir> [--z3] [--strict]\n' +
      '  alang build    <file_or_dir> (--out <file> | --out-dir <dir>) [--target ts|py|go|rust|wasm|skill|alir|albc] [--z3] [--strict] [--emit-tests <file> | --emit-tests-dir <dir>] [--emit-http-stub <file> | --emit-http-stub-dir <dir>] [--emit-mcp-stub <file> | --emit-mcp-stub-dir <dir>]\n' +
      '  alang explain  <file> [--z3] [--strict] [--out <file.md>]\n' +
      '  alang smt      <file>\n' +
      '  alang mermaid  <file>\n' +
      '  alang ir       <file> [--to alir|alang|albc] [--out <file>] [--stats]\n' +
      '  alang run      <file> --unit <name> [--input <json>] [--action <act>] [--ctx <json>] [--rule-inputs <json>] [--token <cap_json>]\n' +
      '  alang memory   <evolve|merge|query|synthesize> ...\n' +
      '  alang a2a      <partial-eval|solve|keygen|sign-token> ...\n' +
      '  alang grammar  [--format gbnf|lark|json_schema] [--spec <file>] [--out <file>]\n' +
      '  alang complete --prefix <alir_text_or_@file>\n' +
      '  alang cert     <issue|verify> <spec_file> [--out <cert.json>] [--cert <cert.json>] [--priv <hex>]\n' +
      '  alang cas      <commit|audit|verify-proof> --store <dir> [--file <spec>] [--human-authorized] [--author <name>] [--index <n>] [--proof <json>]\n' +
      '  alang serve    [--addr <127.0.0.1:8080>] [--store <dir>]\n' +
      '  alang lsp\n' +
      '  alang mcp\n' +
      '  alang version',
  );
  process.exit(2);
}

function argVal(args: string[], flag: string): string | undefined {
  const prefix = flag + '=';
  for (let i = 0; i < args.length; i++) {
    const a = args[i] as string;
    if (a === flag) {
      const val = args[i + 1];
      if (!val || val.startsWith('--')) usage();
      return val;
    }
    if (a.startsWith(prefix)) {
      return a.slice(prefix.length);
    }
  }
  return undefined;
}

function findGoAlangBinary(): string {
  const thisDir = dirname(fileURLToPath(import.meta.url));
  const repoRoot = dirname(thisDir);
  const binNames = process.platform === 'win32' ? ['alang.exe', 'alang'] : ['alang', 'alang.exe'];
  const candidates: string[] = [];
  for (const name of binNames) {
    candidates.push(join(repoRoot, 'dist', name));
    candidates.push(join(process.cwd(), 'dist', name));
  }
  for (const cand of candidates) {
    if (existsSync(cand)) return cand;
  }
  return process.platform === 'win32' ? 'alang.exe' : 'alang';
}

function delegateToGoBinary(cliArgs: string[]): never {
  const bin = findGoAlangBinary();
  const res = spawnSync(bin, cliArgs, {
    stdio: 'inherit',
    windowsHide: true,
  });
  if (res.error) {
    console.error(
      JSON.stringify(
        {
          ok: false,
          error: 'go_binary_not_found',
          binary: bin,
          message: `無法啟動純 Go 編譯器 (${bin})：${res.error.message}。請先執行：cd go && go build -o ../dist/alang.exe ./cmd/alang`,
        },
        null,
        2,
      ),
    );
    process.exit(2);
  }
  process.exit(res.status ?? 1);
}

function fileNeedsGoEngine(filePath: string): boolean {
  const low = filePath.toLowerCase();
  if (low.endsWith('.alir') || low.endsWith('.albc')) return true;
  if (!low.endsWith('.alang') && !low.endsWith('.al')) return false;
  try {
    const content = readFileSync(filePath, 'utf8');
    if (content.trimStart().startsWith('ALIR ')) return true;
    return V1_V2_MARKERS.some((marker) => content.includes(marker));
  } catch {
    return false;
  }
}

function pathNeedsGoEngine(targetPath: string): boolean {
  try {
    const st = statSync(targetPath);
    if (!st.isDirectory()) return fileNeedsGoEngine(targetPath);
    const stack = [targetPath];
    while (stack.length > 0) {
      const dir = stack.pop() as string;
      for (const entry of readdirSync(dir, { withFileTypes: true })) {
        const full = join(dir, entry.name);
        if (entry.isDirectory()) {
          stack.push(full);
        } else if (entry.isFile() && /\.(alang|alir|albc)$/i.test(entry.name)) {
          if (fileNeedsGoEngine(full)) return true;
        }
      }
    }
  } catch {
    return false;
  }
  return false;
}

function collectAlFiles(targetPath: string): { isDir: boolean; files: string[] } {
  const st = statSync(targetPath);
  if (!st.isDirectory()) return { isDir: false, files: [targetPath] };
  const files: string[] = [];
  const walk = (dir: string): void => {
    for (const entry of readdirSync(dir, { withFileTypes: true })) {
      const full = join(dir, entry.name);
      if (entry.isDirectory()) walk(full);
      else if (entry.isFile() && /\.alang$/i.test(entry.name)) files.push(full);
    }
  };
  walk(targetPath);
  files.sort((a, b) => a.localeCompare(b));
  return { isDir: true, files };
}

function relImport(fromFile: string, toFile: string): string {
  const rel = relative(dirname(resolve(fromFile)), resolve(toFile)).replaceAll('\\', '/');
  return rel.startsWith('.') ? rel : './' + rel;
}

const args = process.argv.slice(2);
const cmd = args[0];
if (cmd === 'version' || cmd === '--version' || cmd === '-v') {
  console.log('alang ' + VERSION);
  process.exit(0);
}
if (!cmd) usage();

// 1. 若為 v2 子命令或請求 --help/-h，直接委派純 Go 引擎（完整 passthrough stdin/stdout/stderr 與 exit code）
if (DELEGATE_SUBCMDS.has(cmd) || args.includes('--help') || args.includes('-h')) {
  delegateToGoBinary(args);
}

const targetPath = args[1];
if (!targetPath) usage();

const targetArg = argVal(args, '--target') ?? 'ts';
const needsGoFlags = args.some(
  (a) =>
    a === '--emit-http-stub' ||
    a.startsWith('--emit-http-stub=') ||
    a === '--emit-http-stub-dir' ||
    a.startsWith('--emit-http-stub-dir=') ||
    a === '--emit-mcp-stub' ||
    a.startsWith('--emit-mcp-stub=') ||
    a === '--emit-mcp-stub-dir' ||
    a.startsWith('--emit-mcp-stub-dir=') ||
    a === '--go-pkg' ||
    a.startsWith('--go-pkg='),
);
// 2. 若目標為 wasm / skill / alir / albc / go，含 stub/go-pkg 旗標，或檔案含 .alir/.albc/v1/v2 語法，自動委派純 Go 引擎
if (DELEGATE_TARGETS.has(targetArg) || needsGoFlags || pathNeedsGoEngine(targetPath)) {
  delegateToGoBinary(args);
}

const z3 = args.includes('--z3');
const strict = args.includes('--strict');
if (targetArg !== 'ts' && targetArg !== 'py') usage();
const target: TargetLang = targetArg;

let collected: { isDir: boolean; files: string[] };
try {
  collected = collectAlFiles(targetPath);
} catch (err) {
  console.log(JSON.stringify({ ok: false, error: 'cannot_read_path', path: targetPath, message: String((err as Error).message) }, null, 2));
  process.exit(2);
}

if (collected.isDir && collected.files.length === 0) {
  console.log(JSON.stringify({ ok: false, error: 'no_al_files', dir: targetPath }, null, 2));
  process.exit(2);
}

function singleReport(file: string, result: ReturnType<typeof compile>, extra: Record<string, unknown> = {}): Record<string, unknown> {
  const body: Record<string, unknown> = {
    ok: result.ok,
    file: file.replaceAll('\\', '/'),
    elapsed_ms: result.elapsed_ms,
    summary: result.summary,
    diagnostics: result.diagnostics,
    ...extra,
  };
  if (z3 && result.ok && result.proofs.length > 0) body.proofs = result.proofs;
  return body;
}

switch (cmd) {
  case 'check': {
    if (!collected.isDir) {
      const file = collected.files[0] as string;
      const result = compile(readFileSync(file, 'utf8'), { z3, strict, sourceName: basename(file) });
      console.log(JSON.stringify(singleReport(file, result), null, 2));
      if (!result.ok) process.exitCode = 1;
      break;
    }
    const results = collected.files.map((file) => {
      const result = compile(readFileSync(file, 'utf8'), { z3, strict, sourceName: basename(file) });
      return singleReport(file, result);
    });
    const allOk = results.every((r) => r.ok === true);
    const totalMs = Math.round(results.reduce((s, r) => s + Number(r.elapsed_ms), 0) * 100) / 100;
    const sum = (k: 'rules' | 'transforms' | 'flows' | 'errors' | 'warnings'): number =>
      results.reduce((s, r) => s + Number((r.summary as Record<string, number>)[k]), 0);
    console.log(
      JSON.stringify(
        {
          ok: allOk,
          dir: targetPath.replaceAll('\\', '/'),
          strict,
          files_checked: results.length,
          total_elapsed_ms: totalMs,
          summary: { rules: sum('rules'), transforms: sum('transforms'), flows: sum('flows'), errors: sum('errors'), warnings: sum('warnings'), z3: z3 ? 'ok' : 'off' },
          results,
        },
        null,
        2,
      ),
    );
    if (!allOk) process.exitCode = 1;
    break;
  }

  case 'build': {
    const outFile = argVal(args, '--out');
    const outDir = argVal(args, '--out-dir');
    const emitTestsFile = argVal(args, '--emit-tests');
    const emitTestsDir = argVal(args, '--emit-tests-dir');

    if ((emitTestsFile || emitTestsDir) && target !== 'ts') {
      console.log(JSON.stringify({ ok: false, error: 'emit_tests_ts_only', message: '--emit-tests 目前只支援 --target ts' }, null, 2));
      process.exit(2);
    }

    if (!collected.isDir) {
      const file = collected.files[0] as string;
      if (!outFile && !outDir) usage();
      const ext = target === 'py' ? '.py' : '.ts';
      const dest = outFile ?? join(outDir as string, basename(file).replace(/\.(alang|al)$/, ext));
      const destTest = emitTestsFile ?? (emitTestsDir ? join(emitTestsDir, basename(file).replace(/\.(alang|al)$/, '.test.ts')) : undefined);
      const result = compile(readFileSync(file, 'utf8'), {
        z3,
        strict,
        emit: true,
        target,
        emitTests: Boolean(destTest),
        ...(destTest ? { testImportPath: relImport(destTest, dest) } : {}),
        sourceName: basename(file),
      });
      if (result.ok && result.code !== null) {
        mkdirSync(dirname(dest), { recursive: true });
        writeFileSync(dest, result.code, 'utf8');
        if (destTest && result.testsTs !== null) {
          mkdirSync(dirname(destTest), { recursive: true });
          writeFileSync(destTest, result.testsTs, 'utf8');
        }
        console.log(JSON.stringify(singleReport(file, result, { target, out: dest.replaceAll('\\', '/'), ...(destTest ? { out_tests: destTest.replaceAll('\\', '/') } : {}) }), null, 2));
      } else {
        console.log(JSON.stringify(singleReport(file, result, { target, out: null }), null, 2));
        process.exitCode = 1;
      }
      break;
    }

    if (!outDir) usage();
    const ext = target === 'py' ? '.py' : '.ts';
    const results = collected.files.map((file) => {
      const relPath = relative(targetPath, file);
      const dest = join(outDir, relPath.replace(/\.(alang|al)$/, ext));
      const destTest = emitTestsDir ? join(emitTestsDir, relPath.replace(/\.(alang|al)$/, '.test.ts')) : undefined;
      const result = compile(readFileSync(file, 'utf8'), {
        z3,
        strict,
        emit: true,
        target,
        emitTests: Boolean(destTest),
        ...(destTest ? { testImportPath: relImport(destTest, dest) } : {}),
        sourceName: basename(file),
      });
      if (result.ok && result.code !== null) {
        mkdirSync(dirname(dest), { recursive: true });
        writeFileSync(dest, result.code, 'utf8');
        if (destTest && result.testsTs !== null) {
          mkdirSync(dirname(destTest), { recursive: true });
          writeFileSync(destTest, result.testsTs, 'utf8');
        }
        return singleReport(file, result, { target, out: dest.replaceAll('\\', '/'), ...(destTest ? { out_tests: destTest.replaceAll('\\', '/') } : {}) });
      }
      return singleReport(file, result, { target, out: null });
    });
    const allOk = results.every((r) => r.ok === true);
    const totalMs = Math.round(results.reduce((s, r) => s + Number(r.elapsed_ms), 0) * 100) / 100;
    console.log(JSON.stringify({ ok: allOk, dir: targetPath.replaceAll('\\', '/'), target, strict, files_built: results.length, total_elapsed_ms: totalMs, results }, null, 2));
    if (!allOk) process.exitCode = 1;
    break;
  }

  case 'smt': {
    if (collected.isDir) usage();
    const file = collected.files[0] as string;
    const result = compile(readFileSync(file, 'utf8'), { sourceName: basename(file) });
    if (!result.ok) {
      console.log(JSON.stringify(singleReport(file, result), null, 2));
      process.exitCode = 1;
    } else {
      for (const rule of result.ast.rules) console.log(generateSmtLib2(rule));
      for (const tr of result.ast.transforms) console.log(generateSmtLib2(tr));
    }
    break;
  }

  case 'mermaid': {
    if (collected.isDir) usage();
    const file = collected.files[0] as string;
    const result = compile(readFileSync(file, 'utf8'), { sourceName: basename(file) });
    if (!result.ok) {
      console.log(JSON.stringify(singleReport(file, result), null, 2));
      process.exitCode = 1;
    } else {
      console.log(emitMermaid(result.ast));
    }
    break;
  }

  case 'explain': {
    if (collected.isDir) usage();
    const file = collected.files[0] as string;
    const outFile = argVal(args, '--out');
    const result = compile(readFileSync(file, 'utf8'), { z3, strict, sourceName: basename(file) });
    if (!result.ok) {
      console.log(JSON.stringify(singleReport(file, result), null, 2));
      process.exitCode = 1;
      break;
    }
    const md = emitExplain(result, basename(file));
    if (outFile) {
      mkdirSync(dirname(outFile), { recursive: true });
      writeFileSync(outFile, md, 'utf8');
      console.log(
        JSON.stringify(
          {
            ok: true,
            file: file.replaceAll('\\', '/'),
            out: outFile.replaceAll('\\', '/'),
            summary: result.summary,
            elapsed_ms: result.elapsed_ms,
          },
          null,
          2,
        ),
      );
    } else {
      process.stdout.write(md);
    }
    break;
  }

  default:
    usage();
}
