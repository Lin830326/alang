---
name: alang-memory
description: 四腦區認知記憶、非數值世界交接與免 Server 蜂群協作 SOP：以 .md（新皮質敘事）、圖譜（海馬迴）、Z3/world 檢查（前額葉）與 .alang-cas/.albc（小腦結晶）協作，使用 cas status --compact 與 alang lens --compact 達成極低 Token 喚醒與跨棒零跑偏。
---

# 四腦區認知記憶與跨棒接力手冊（`alang-memory`）

## 一、四腦區分工
- **新皮質（`.md`）**：長篇散文、敘事語氣、設計品味。
- **海馬迴（`graphify` / CodeGraph）**：檔案依賴與呼叫拓撲。
- **前額葉／ACC（`alang check --z3 --strict` / `EvolveMemory` / `EvolveWorld`）**：抓規則矛盾、防未授權放寬、攔截伏筆遺忘／視角穿幫／吃書。
- **小腦（`.alang-cas/` + `.albc`/`.wasm`）**：毫秒級結晶喚醒與零 LLM 執行。

## 二、日常與跨棒喚醒閉環（極簡低 Token）
1. **進場喚醒（優先用 `--compact`）**：
   - 有 `.alang-cas/` 時：跑 `alang cas status --store .alang-cas --compact`（或 MCP `alang_cas{op:"status", compact:true}`），以比 MD 表更小的體積讀回所有紅線與 `@world` 摘要。
   - 接手非數值寫書／多棒交接專案時：跑 `alang lens <world.alang> --compact`（或指定 `--actor <角色>`），只讀 <250 tokens 的實體狀態、視角盲區（`BLIND_TO`）、待辦伏筆（`OPEN_THREADS`）與 `HANDOFF` 禁令。
2. **拍板與更新**：
   - 數值紅線寫進 `(memory ...)`；非數值設定、角色盲區、伏筆與口頭政策寫進 `(world ...)`。
   - 寫完 `.md` 草稿先跑 `alang lens <world.alang> --audit-doc <draft.md>` 防穿幫，再跑 `alang cas commit --store .alang-cas --file <spec.alang> --author <name>` 落盤。
   - 若 `.alang-cas/trust/human.pub` 已釘選，任何記憶放寬必須附人類簽章的 `--cap-token`。
3. **事後稽核**：
   - 跑 `alang cas history --store .alang-cas --compact`（或 MCP `alang_cas{op:"history", compact:true}`），一次讀清每個 Epoch 的新增／收緊／放寬與所有被擋下的違規嘗試（`audit/rejected.jsonl`）。

## 三、`/swarm` 免 Server 本地匯流排
- 獨立無交集任務走 `/swarm` 留言板即可；需要契約把關或多方協商時，呼叫 `alang_bus`（省略 `server` 自動走 `.alang-cas` 本地原子鎖），留言板只發 `@<peer> [AL2A:wake]` 當門鈴。
