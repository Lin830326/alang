/**
 * alang CLI（支援單檔與整個資料夾批次檢查／編譯，輸出一律為結構化 JSON）：
 *   alang check  <file_or_dir> [--z3] [--strict]
 *   alang build  <file_or_dir> (--out <file> | --out-dir <dir>) [--target ts|py] [--z3] [--strict] [--emit-tests <file> | --emit-tests-dir <dir>]
 *   alang smt    <file.alang>
 *   alang mermaid <file.alang>
 */

import { mkdirSync, readdirSync, readFileSync, statSync, writeFileSync } from 'node:fs';
import { basename, dirname, join, relative, resolve } from 'node:path';
import { emitMermaid } from './emitter_ts.ts';
import { emitExplain } from './explain.ts';
import { compile } from './pipeline.ts';
import type { TargetLang } from './pipeline.ts';
import { generateSmtLib2 } from './verifier_rule.ts';

const VERSION = '0.6.0';

function usage(): never {
  console.error(
    '用法：\n' +
      '  alang check   <file_or_dir> [--z3] [--strict]\n' +
      '  alang build   <file_or_dir> (--out <file> | --out-dir <dir>) [--target ts|py] [--z3] [--strict] [--emit-tests <file> | --emit-tests-dir <dir>]\n' +
      '  alang explain <file.alang> [--z3] [--strict] [--out <file.md>]\n' +
      '  alang smt     <file.alang>\n' +
      '  alang mermaid <file.alang>\n' +
      '  alang version',
  );
  process.exit(2);
}

function argVal(args: string[], flag: string): string | undefined {
  const i = args.indexOf(flag);
  if (i < 0) return undefined;
  const val = args[i + 1];
  if (!val || val.startsWith('--')) usage();
  return val;
}

function collectAlFiles(targetPath: string): { isDir: boolean; files: string[] } {
  const st = statSync(targetPath);
  if (!st.isDirectory()) return { isDir: false, files: [targetPath] };
  const files: string[] = [];
  const walk = (dir: string): void => {
    for (const entry of readdirSync(dir, { withFileTypes: true })) {
      const full = join(dir, entry.name);
      if (entry.isDirectory()) walk(full);
      else if (entry.isFile() && /\.(alang|al)$/.test(entry.name)) files.push(full);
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
const targetPath = args[1];
if (!cmd || !targetPath) usage();

const z3 = args.includes('--z3');
const strict = args.includes('--strict');
const targetArg = argVal(args, '--target') ?? 'ts';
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
