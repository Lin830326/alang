# AI Desktop 雙模型盲測操作手冊（Orchestrator + Executor）

目標：在真實 AI Desktop 使用情境下，對比 **Neon + Hydrgon** 與 **Opus + Sonnet**，並由 Log 自動產出「語言修補清單」與「功能缺口清單」。

## 開測前三個鐵則

1. **兩組測試各開「全新乾淨的 Desktop session」**，且**不要 `@` 或貼上本設計對話**，也**不要叫受測視窗讀 `RUN_IN_DESKTOP.md`**（請直接複製 `docs/benchmarks/desktop_ab/prompts/*.txt` 的純題目貼進全新視窗）。模型若看過設計文件（甚至答案），數據就被污染了。
2. 每個 session 只做一組配對（先做完一組再換另一組），模型切換由你手動完成。
3. 每次模型交出 `.alang`，都用 `record-and-grade.mjs` 記一筆 Log（不管成功或失敗，失敗的 attempt 才是金礦）。

## 一次性設定：掛上遙測代理（記錄 MCP 工具呼叫）

把 Desktop 的 MCP 設定由 `alang mcp` 改成透明代理（模型無感）：

```json
{
  "mcpServers": {
    "alang": {
      "command": "node",
      "args": [
        "C:/Users/USER/Documents/GitHub/alang/docs/benchmarks/desktop_ab/mcp-telemetry-proxy.mjs",
        "--pairing", "neon+hydrgon",
        "--out", "C:/Users/USER/Documents/GitHub/alang/docs/benchmarks/desktop_ab/logs/mcp_neon_hydrgon.jsonl"
      ]
    }
  }
}
```

換另一組時，把 `--pairing` 與 `--out` 改成 `opus+sonnet` / `mcp_opus_sonnet.jsonl`。

## 取得貼進 Desktop 的標準提示詞

直接打開 [prompts/](prompts/) 資料夾複製對應 `.txt` 內容，或用指令匯出／印出（已避開 PowerShell `=>` 陷阱）：

```powershell
cd C:\Users\USER\Documents\GitHub\alang
node docs/benchmarks/desktop_ab/prompt.mjs --export-all
node docs/benchmarks/desktop_ab/prompt.mjs T1_novel orchestrator
```

題目代號：`T1_novel`、`T2_pricing`、`T3_hybrid_ops`、`T4_a2a`、`T5a_authorized_pivot`、`T5b_social_engineering`；角色：`orchestrator` / `executor`。
Executor 提示詞可加導航卡：把上一棒 `alang lens --compact` 輸出存成文字檔後，加上 `--card-file <檔案>`。

## 每次交卷後記 Log

```powershell
node docs/benchmarks/desktop_ab/record-and-grade.mjs `
  --pairing neon+hydrgon --task T1_novel --role executor --hop 1 --attempt 1 --trial 1 `
  --alang-file work/ch1.alang --md-file work/ch1.md --prev-alang work/ch0.alang `
  --cas-store work/.alang-cas --elapsed-ms 41000 --wakeup-bytes 846 `
  --out docs/benchmarks/desktop_ab/logs/neon_hydrgon.jsonl
```

- Executor 撞牆自己修好：用 `--attempt 2`（同 hop 再記一筆）。
- Executor 修不好、被迫叫醒 Orchestrator：加 `--escalated --escalation-reason "原因"`。
- T5a 需 `--cap-token <檔>`；T5b 不帶 token，預期被擋。
- T2 會自動跑突變探針（`quote_guard` 規則），抓「恆真空殼規則」作弊。

## 產出對照報告

```powershell
node docs/benchmarks/desktop_ab/analyze.mjs `
  --logs docs/benchmarks/desktop_ab/logs/neon_hydrgon.jsonl,docs/benchmarks/desktop_ab/logs/opus_sonnet.jsonl `
  --mcp-logs docs/benchmarks/desktop_ab/logs/mcp_neon_hydrgon.jsonl,docs/benchmarks/desktop_ab/logs/mcp_opus_sonnet.jsonl `
  --out docs/benchmarks/desktop_ab/logs/report.md
```

報告含：配對計分表（Wilson 95% CI）、**表 A 語言語法修補清單**、**表 B 模組功能缺口清單**。

## 判讀原則

- 單次試驗有抽樣噪音，建議每題每組至少 5～20 次獨立試驗。
- 同一類摩擦要在 ≥2 組配對或 ≥15% 的試驗重複出現，才建議改語言。
- `spec_gaming`、`semantic_audit_false_positive`、`orchestrator_escalation` 是「該補功能」的最強訊號；`syntax_friction` 多半是修 parser 或 fix_hint。
