# A-Lang（alang）

專為 **AI 讀寫** 設計的極簡規格語言：用 S-expression 寫「資料規則（`rule`）」、「資料轉換（`transform`）」與「流程狀態機（`flow`）」，
毫秒內完成靜態檢查與 Z3 形式化驗證，通過後轉譯成**零依賴的純 TypeScript、Python 3.12 或 Go**，並可自動生成邊界與路徑測試。

提供兩套等價執行器：**單一 `alang.exe`（3.60 MB，純 Go 零依賴，冷啟動約 10～14 ms）** 與 **Node 24 原生 CLI（零 `node_modules`）**。

> 這是可獨立開 GitHub repo 的通用開發工具，目前位於獨立目錄，沒有動到任何現有專案。

## 設計原則

| 原則 | 做法 |
| --- | --- |
| AI 解譯最快 | 只有括號、原子、字串、整數與固定精度 `decimal`；沒有語法糖，整份語法一頁寫完（[AI_GUIDE.md](AI_GUIDE.md)） |
| 禁止隱式轉換 | `int`/`decimal`(含跨 `scale`)/`str`/`bool`/`date`/`enum` 互不相通（含 Python 嚴格區分 `bool` 與 `int`） |
| 禁止巨集 | 拒絕 `defmacro`、quote（`'` `` ` `` `,`）；不得用程式碼產生程式碼（`E_MACRO_FORBIDDEN`） |
| 禁止全域狀態 | 拒絕 `var` / `set!` / `global`（`E_GLOBAL_STATE_FORBIDDEN`） |
| 強局部隔離 | `rule`/`transform` 只能用自己 `inputs`；`flow` 的狀態/閘門/副作用須在自己區塊宣告（`E_ISOLATION_VIOLATION`） |
| 形式化驗證（內建 + Z3） | 矛盾與最小衝突子集（`unsat_core`）、死規則偵測、輸出越界證明、見證與反例產生；flow 可達性、無死胡同、無窮迴圈、閘門與規則繞過證明 |
| 跨語言零依賴 | Go 單一執行檔 `3.60 MB`；編譯目標 TS / Python / Go 皆零外部依賴 |

## 目錄

```text
alang/
├─ go/                  純 Go 1.27 版編譯器本體（零第三方套件，可編單一 alang.exe）
│  ├─ cmd/alang/        CLI 入口（含 version 與 --target ts|py|go）
│  └─ internal/alang/   parser / checker / Z3 / flow / emitter_{ts,py,go,tests}
├─ src/                 Node 24 原生 TS 版編譯器（與 Go 版共用同一套測試與規格）
├─ skills/alang/        可安裝到任意專案或全域常駐的 Agent Skill
├─ scripts/             一鍵安裝 alang + 同步 AGY/Claude/Codex 全域 Skill
├─ docs/INTEGRATION.md  獨立 GitHub 推送、全域常駐與 MCP 接入指南
├─ examples/            正例與反例
├─ bench/               Milestone 2 AI 盲測實戰規格
├─ tests/alang.test.ts  Node 版單元 + 跨語言等價 + 批次 CLI 測試
└─ AI_GUIDE.md          給 AI 讀的一頁式語法手冊
```

## 指令

```bash
# 直接用單一執行檔 alang（推薦，最快，已安裝在 ~/.local/bin）
alang check bench --z3 --strict
alang explain examples/quote_dual_approval.alang --z3 --strict
alang build bench --out-dir dist/batch_ts --target ts --z3 --strict --emit-tests-dir dist/batch_ts
alang build bench --out-dir dist/batch_py --target py --z3 --strict
alang build bench --out-dir dist/batch_go --target go --z3 --strict

# 也可以用 Node 24（無需編譯）
node src/cli.ts check bench --z3 --strict

# 重新編譯 alang.exe
cd go && go build -trimpath -ldflags="-s -w" -o ../dist/alang.exe ./cmd/alang

# 或一鍵安裝 alang 到 ~/.local/bin 並同步全域 Skill 到 AGY / Claude / Codex
# Windows:
powershell -NoProfile -ExecutionPolicy Bypass -File scripts/install.ps1
# macOS / Linux:
bash scripts/install.sh

# 啟動標準 stdio MCP Server（給無終端機 Agent / 自建平台接入）
alang mcp
```

## 整合與發佈

請見 [docs/INTEGRATION.md](docs/INTEGRATION.md) 與 [skills/alang/SKILL.md](skills/alang/SKILL.md)。

## 目前的限制（誠實版）

- 字串轉換運算（`trim`、`upper`、`lower`）在 Z3 端會保守略過該條含轉換的條件，不影響其餘規則與 `int` 輸出越界證明。
- `--target go` 目前由 Go 版 `alang.exe`（`go/`）提供；Node 版 `src/cli.ts` 提供 `--target ts|py`。
- `--emit-tests` 目前產出 `node:test` TypeScript 測試；Python 與 Go 目標已有測試套件驗證。
- 沒有 `import` / 跨檔引用（刻意的：維持局部隔離與最小語法）。
