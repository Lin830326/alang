#!/usr/bin/env node
/**
 * 檢核提交作者、提交者與 Commit / PR 尾註（Co-Authored-By 等），
 * 防止 Claude / Anthropic 署名進入 Git 歷史與 GitHub Contributors 清單。
 * 僅攔截作者／提交者身分與署名 trailer，不誤殺正文中提及工具名稱的正常說明。
 */

import { execFileSync } from 'node:child_process';
import { resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

const FORBIDDEN_IDENTITY_RE =
  /^\s*claude(?:$|[\s._\-[])|claude\[bot\]|claude-code|@anthropic\.com|\banthropic\b/i;

const FORBIDDEN_TRAILER_RE =
  /^\s*(?:co-authored-by|authored-by|signed-off-by|committed-by)\s*:\s*(?:claude(?:$|[\s<._\-[])|.*(?:claude\[bot\]|claude-code|@anthropic\.com|\banthropic\b))/i;

const ZERO_SHA_RE = /^0+$/;

/**
 * 驗證單筆 commit 的作者／提交者欄位與訊息尾註，回傳違規清單。
 */
export function inspectCommitRecord({ sha, authorName, authorEmail, committerName, committerEmail, message }) {
  const violations = [];
  const checks = [
    ['author name', authorName],
    ['author email', authorEmail],
    ['committer name', committerName],
    ['committer email', committerEmail],
  ];
  for (const [label, value] of checks) {
    if (value && FORBIDDEN_IDENTITY_RE.test(value)) {
      violations.push(`${sha.slice(0, 12)} (${label}): ${value}`);
    }
  }
  for (const line of String(message ?? '').split(/\r?\n/)) {
    if (FORBIDDEN_TRAILER_RE.test(line)) {
      violations.push(`${sha.slice(0, 12)} (trailer): ${line.trim()}`);
    }
  }
  return violations;
}

/**
 * 驗證 PR 說明內文是否夾帶禁止的署名 trailer（避免 Squash Merge 時被帶入 commit 訊息）。
 */
export function inspectPullRequestBody(body) {
  const violations = [];
  for (const line of String(body ?? '').split(/\r?\n/)) {
    if (FORBIDDEN_TRAILER_RE.test(line)) {
      violations.push(`PR description (trailer): ${line.trim()}`);
    }
  }
  return violations;
}

function runGitLog(rangeArgs) {
  const args = ['log', '--format=%H%x1f%an%x1f%ae%x1f%cn%x1f%ce%x1f%B%x1e', ...rangeArgs];
  const raw = execFileSync('git', args, { encoding: 'utf8', maxBuffer: 64 * 1024 * 1024 });
  const commits = [];
  for (const chunk of raw.split('\x1e')) {
    const trimmed = chunk.replace(/^\r?\n+/, '');
    if (!trimmed) continue;
    const parts = trimmed.split('\x1f');
    if (parts.length < 6) continue;
    commits.push({
      sha: parts[0].trim(),
      authorName: parts[1],
      authorEmail: parts[2],
      committerName: parts[3],
      committerEmail: parts[4],
      message: parts.slice(5).join('\x1f'),
    });
  }
  return commits;
}

function commitExists(sha) {
  if (!sha || ZERO_SHA_RE.test(sha)) return false;
  try {
    execFileSync('git', ['cat-file', '-e', `${sha}^{commit}`], { stdio: 'ignore' });
    return true;
  } catch {
    return false;
  }
}

function resolveRangeArgs(cliArgs, env) {
  if (cliArgs.length > 0) {
    return cliArgs;
  }
  const eventName = env.EVENT_NAME || '';
  if (eventName === 'pull_request') {
    if (commitExists(env.PR_BASE) && commitExists(env.PR_HEAD)) {
      return [`${env.PR_BASE}..${env.PR_HEAD}`];
    }
    if (commitExists('HEAD^1') && commitExists('HEAD^2')) {
      return ['HEAD^1..HEAD^2'];
    }
  }
  if (eventName === 'push') {
    const head = commitExists(env.GITHUB_SHA) ? env.GITHUB_SHA : 'HEAD';
    if (commitExists(env.PUSH_BEFORE)) {
      return [`${env.PUSH_BEFORE}..${head}`];
    }
    return ['-n', '1', head];
  }
  return ['-n', '1', 'HEAD'];
}

function main() {
  const cliArgs = process.argv.slice(2);
  const rangeArgs = resolveRangeArgs(cliArgs, process.env);
  const commits = runGitLog(rangeArgs);
  const violations = [];

  for (const commit of commits) {
    violations.push(...inspectCommitRecord(commit));
  }
  if ((process.env.EVENT_NAME || '') === 'pull_request' || process.env.PR_BODY) {
    violations.push(...inspectPullRequestBody(process.env.PR_BODY));
  }

  if (violations.length > 0) {
    console.error('ERROR: Disallowed Claude/Anthropic commit or trailer attribution detected:\n');
    for (const v of violations) {
      console.error(`  - ${v}`);
    }
    console.error(
      '\nHow to fix:\n' +
        '  1. Remove any `Co-Authored-By: Claude ... <noreply@anthropic.com>` trailer from your commit(s) and PR description\n' +
        '     (e.g. `git commit --amend` or `git rebase -i`).\n' +
        '  2. Disable automatic AI co-author trailers in your local tool settings before pushing.\n',
    );
    process.exit(1);
  }

  console.log(`OK: checked ${commits.length} commit(s); no Claude/Anthropic author or trailer attribution found.`);
}

const isMain = process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url);
if (isMain) {
  main();
}
