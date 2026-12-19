#!/usr/bin/env node
/**
 * alang CLI 入口（v2.4.0 — 純 Go 核心引擎嚴格委派）：
 *   - 僅解析套件內建 <repoRoot>/dist/alang(.exe) 或受信任 PATH（顯式排除 CWD，阻斷 SURF-4 CWD 劫持）。
 *   - 全面委派純 Go 編譯器與執行期（淘汰舊版 TS CLI 退回路徑，消除語法裂腦 F16）。
 */

import { spawnSync } from 'node:child_process';
import { existsSync, statSync } from 'node:fs';
import { delimiter, dirname, isAbsolute, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

function isRegularFile(p: string): boolean {
  try {
    return existsSync(p) && statSync(p).isFile();
  } catch {
    return false;
  }
}

function sameDir(a: string, b: string): boolean {
  const ra = resolve(a);
  const rb = resolve(b);
  return process.platform === 'win32' ? ra.toLowerCase() === rb.toLowerCase() : ra === rb;
}

/**
 * 嚴格定位純 Go `alang` 執行檔（SURF-4）：
 *   1. 優先採用套件自身目錄 `<repoRoot>/dist/alang(.exe)`（絕不探測 `process.cwd()/dist`）；
 *   2. 次選掃描 `PATH` 中的絕對目錄，明確跳過空項、`.` 與 `process.cwd()`（避免 Windows CreateProcess 優先執行目前目錄惡意二進位）。
 */
function findGoAlangBinary(): string | null {
  const thisDir = dirname(fileURLToPath(import.meta.url));
  const repoRoot = dirname(thisDir);
  const binNames = process.platform === 'win32' ? ['alang.exe', 'alang'] : ['alang', 'alang.exe'];

  // 1. 套件內建 <repoRoot>/dist/alang(.exe)
  for (const name of binNames) {
    const bundled = join(repoRoot, 'dist', name);
    if (isRegularFile(bundled)) return bundled;
  }

  // 2. 受信任 PATH（僅接受絕對路徑且明確排除目前工作目錄，防止相對 PATH / CWD 劫持）
  const cwd = process.cwd();
  const rawPath = process.env.PATH ?? process.env.Path ?? '';
  for (const entry of rawPath.split(delimiter)) {
    const dir = entry.trim().replace(/^"(.*)"$/, '$1');
    if (!dir || !isAbsolute(dir)) continue;
    if (sameDir(dir, cwd)) continue;
    for (const name of binNames) {
      const cand = join(dir, name);
      if (isRegularFile(cand)) return cand;
    }
  }
  return null;
}

function delegateToGoBinary(cliArgs: string[]): never {
  const bin = findGoAlangBinary();
  if (!bin) {
    console.error(
      JSON.stringify(
        {
          ok: false,
          error: 'go_binary_not_found',
          message:
            '找不到純 Go 核心編譯器（<repoRoot>/dist/alang(.exe) 或 PATH）。請先執行：cd go && go build -o ../dist/alang.exe ./cmd/alang',
        },
        null,
        2,
      ),
    );
    process.exit(2);
  }
  const res = spawnSync(bin, cliArgs, {
    stdio: 'inherit',
    windowsHide: true,
  });
  if (res.error) {
    console.error(
      JSON.stringify(
        {
          ok: false,
          error: 'go_binary_exec_failed',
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

delegateToGoBinary(process.argv.slice(2));
