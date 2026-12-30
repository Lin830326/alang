#!/usr/bin/env node
/**
 * alang CLI entry point (v2.6.0 -- strict delegation to the pure-Go core engine):
 *   - Resolves only the bundled <repoRoot>/dist/alang(.exe) or trusted PATH entries
 *     (explicitly excluding CWD to prevent SURF-4 CWD hijacking).
 *   - Delegates everything to the pure-Go compiler and runtime (removes legacy TS CLI fallback to eliminate syntax split-brain F16).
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
 * Strictly locates the pure-Go `alang` executable (SURF-4):
 *   1. Prefers the package's own `<repoRoot>/dist/alang(.exe)` (never probes `process.cwd()/dist`);
 *   2. Falls back to scanning absolute directories in `PATH`, explicitly skipping empty entries, `.`, and `process.cwd()`
 *      (prevents Windows CreateProcess from executing a malicious binary in the current directory).
 */
function findGoAlangBinary(): string | null {
  const thisDir = dirname(fileURLToPath(import.meta.url));
  const repoRoot = dirname(thisDir);
  const binNames = process.platform === 'win32' ? ['alang.exe', 'alang'] : ['alang', 'alang.exe'];

  // 1. Bundled <repoRoot>/dist/alang(.exe)
  for (const name of binNames) {
    const bundled = join(repoRoot, 'dist', name);
    if (isRegularFile(bundled)) return bundled;
  }

  // 2. Trusted PATH (only absolute paths, explicitly excluding CWD to prevent relative PATH / CWD hijacking)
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
            'Pure-Go core compiler not found (<repoRoot>/dist/alang(.exe) or PATH). Run: cd go && go build -o ../dist/alang.exe ./cmd/alang',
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
          message: `Failed to launch pure-Go compiler (${bin}): ${res.error.message}. Run: cd go && go build -o ../dist/alang.exe ./cmd/alang`,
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
