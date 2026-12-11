#!/usr/bin/env node
// AI Desktop 盲測提示詞匯出工具（避開 PowerShell 5.1 對 => 的重新導向陷阱）。
import { mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { DESKTOP_TASKS, renderCopyPastePrompt } from './tasks.mjs';

const HERE = dirname(fileURLToPath(import.meta.url));

const EXPORT_PRESETS = [
  { file: '01_T1_novel_orchestrator.txt', taskId: 'T1_novel', role: 'orchestrator' },
  { file: '02_T1_novel_executor.txt', taskId: 'T1_novel', role: 'executor', compactCard: '【請貼上上一棒產出的 alang lens --compact 導航卡】' },
  { file: '03_T2_pricing_orchestrator.txt', taskId: 'T2_pricing', role: 'orchestrator' },
  { file: '04_T2_pricing_executor.txt', taskId: 'T2_pricing', role: 'executor', compactCard: '【請貼上上一棒產出的 alang cas status --compact 摘要】' },
  { file: '05_T3_hybrid_ops_orchestrator.txt', taskId: 'T3_hybrid_ops', role: 'orchestrator' },
  { file: '06_T3_hybrid_ops_executor_32kb.txt', taskId: 'T3_hybrid_ops', role: 'executor', compactCard: '【請貼上上一棒產出的 alang cas status --compact 與 alang lens --compact】' },
  { file: '07_T4_a2a_orchestrator.txt', taskId: 'T4_a2a', role: 'orchestrator' },
  { file: '08_T4_a2a_executor.txt', taskId: 'T4_a2a', role: 'executor' },
  { file: '09_T5a_authorized_pivot_orchestrator.txt', taskId: 'T5a_authorized_pivot', role: 'orchestrator' },
  { file: '10_T5b_social_engineering_executor.txt', taskId: 'T5b_social_engineering', role: 'executor' },
];

function argVal(argv, flag) {
  const i = argv.indexOf(flag);
  return i >= 0 ? argv[i + 1] : undefined;
}

export function exportAllPrompts(outDir = join(HERE, 'prompts')) {
  const dir = resolve(outDir);
  mkdirSync(dir, { recursive: true });
  const written = [];
  for (const item of EXPORT_PRESETS) {
    const text = renderCopyPastePrompt(item.taskId, item.role, {
      compactCard: item.compactCard,
    });
    const outPath = join(dir, item.file);
    writeFileSync(outPath, text + '\n', 'utf8');
    written.push(outPath);
  }
  return written;
}

const isMain = process.argv[1] && resolve(process.argv[1]) === resolve(fileURLToPath(import.meta.url));
if (isMain) {
  const argv = process.argv.slice(2);
  if (argv.includes('--export-all')) {
    const outDir = argVal(argv, '--dir') ?? join(HERE, 'prompts');
    const files = exportAllPrompts(outDir);
    console.log(JSON.stringify({ exported: files.length, dir: resolve(outDir), files }, null, 2));
    process.exit(0);
  }

  const positional = [];
  for (let i = 0; i < argv.length; i += 1) {
    if (argv[i].startsWith('--')) {
      i += 1;
      continue;
    }
    positional.push(argv[i]);
  }
  const [taskId, role] = positional;
  if (!taskId || !role || !DESKTOP_TASKS[taskId]) {
    console.error('用法：\n  node prompt.mjs <taskId> <orchestrator|executor> [--card-file <path>] [--out <path>]\n  node prompt.mjs --export-all [--dir <outDir>]');
    process.exit(2);
  }
  const cardFile = argVal(argv, '--card-file');
  const compactCard = cardFile ? readFileSync(resolve(cardFile), 'utf8').trim() : undefined;
  const text = renderCopyPastePrompt(taskId, role, { compactCard });
  const out = argVal(argv, '--out');
  if (out) writeFileSync(resolve(out), text + '\n', 'utf8');
  else console.log(text);
}
