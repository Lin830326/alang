# 跨專案整合指南（A-Lang Ω v2.2.0）

這套工具完全不綁定特定業務領域，只要三步就能讓 `akashic-works`、`akashic-aps` 或任何新專案共用同一套 `.alang` 規格語言、四腦區結晶記憶（`.alang-cas`）與免 Server 多代理匯流排（`alang bus`）。

---

## 第一步：安裝 CLI、雙技能與 13 支 MCP 工具（一鍵完成）

在 `alang` 專案根目錄執行跨平台安裝腳本，自動編譯純 Go 單一執行檔放進 `~/.local/bin`，同步 **`alang` 與 `alang-memory` 雙技能** 至 Antigravity / Claude Code / Codex，並自動寫入 `~/.gemini/config/mcp_config.json`：

- **Windows（PowerShell 5.1+）**：
  ```powershell
  powershell -NoProfile -ExecutionPolicy Bypass -File scripts/install.ps1
  ```
- **macOS / Linux**：
  ```bash
  bash scripts/install.sh
  ```

同步後所有專案都能直接觸發：
- Antigravity：`~/.gemini/config/skills/alang/SKILL.md` 與 `~/.gemini/config/skills/alang-memory/SKILL.md`
- Claude Code：`~/.claude/skills/alang/SKILL.md` 與 `~/.claude/skills/alang-memory/SKILL.md`
- Codex：`~/.codex/skills/alang/SKILL.md` 與 `~/.codex/skills/alang-memory/SKILL.md`

---

## 第二步：在業務專案接入（CLI / MCP 任選）

### 方式 A：直接用單一執行檔 `alang` 編譯多語言與 WebAssembly

把業務規則、計價公式、長期不變量與簽核狀態機放進目標專案的 `specs/*.alang`：

```bash
# 1. 喚醒或檢查結晶記憶帳本
alang cas status --store .alang-cas

# 2. 嚴格 Z3 驗證
alang check specs --z3 --strict

# 3. 編譯為目標語言（零外部執行期依賴）
alang build specs --out-dir src/specs_generated      --target ts    --z3 --strict --emit-tests-dir src/specs_generated
alang build specs --out-dir app/specs_generated      --target py    --z3 --strict
alang build specs --out-dir internal/specs_generated --target go    --z3 --strict
alang build specs/pricing.alang --out dist/pricing.wasm --target wasm --z3 --strict
alang build specs/pricing.alang --out-dir dist/skills   --target skill --z3 --strict
```

要知道一份規格有哪些規則、各要填哪些欄位，用 `alang inspect --json`，不必自己解析規格。`.alang`、`.alir` 和 `.albc` 都能讀：

```bash
alang example rule --out policy.alang
alang inspect --json policy.alang
```

```json
{
  "ok": true,
  "file": "policy.alang",
  "units": [
    {
      "kind": "rule",
      "name": "discount_limit",
      "inputs": [
        {"name": "discount_pct", "kind": "int", "min": 0, "max": 100},
        {"name": "vip", "kind": "bool"}
      ],
      "conditions": [
        {"code": "E_NON_VIP_CAP", "note": "一般客戶折扣不可超過 25%"},
        {"code": "E_HARD_CAP"}
      ]
    }
  ]
}
```

- `inputs` 的欄位都要填。`conditions` 是不成立時會回報的錯誤碼，`note` 是規格裡的說明，沒有寫就沒有這一項。
- 單元的 `kind` 是 `rule`、`memory`、`transform`、`flow`、`protocol` 或 `world`。`transform` 另外有 `outputs`；後三種沒有輸入欄位，只列名稱。
- 檔案不能用時回 `"ok": false`，結束代碼不是 0。`inspect` 只列出內容，不證明規則；證明用 `alang check --z3 --strict`。

| 欄位的 `kind` | 要填的值 | 另外列出 |
| :--- | :--- | :--- |
| `int` | 整數 | 最小 `min`、最大 `max` |
| `decimal` | 數字，也可以寫成文字，例如 `"0.30"` | `min`、`max`、最多幾位小數 `scale` |
| `str` | 文字 | 字數 `min`、`max` |
| `bool` | `true` 或 `false` | |
| `date` | 文字，例如 `"2026-01-31"` | |
| `enum` | `values` 其中一個 | 可以用的文字 `values` |
| `record` | 物件 | 裡面的欄位 `fields` |
| `vec` | 清單 | 項數 `min`、`max`，每一項的型別 `items` |
| `opinion` | `{"b":…,"d":…,"u":…,"a":…}`，都是 0 到 1000000 的整數，前三個加起來是 1000000 | |

### 方式 B：透過 `alang mcp`（內建 13 支工具）接入 AI 平台

同一個 `alang` 單一執行檔內建零依賴 stdio JSON-RPC 2.0 MCP Server，暴露全部 **13 支工具**：
`alang_guide`、`alang_check`、`alang_build`、`alang_explain`、`alang_ir`、`alang_run`、`alang_memory`、`alang_a2a`、`alang_grammar`、`alang_complete`、`alang_cert`、`alang_cas`、`alang_bus`。

- **Antigravity / Claude Desktop / Claude Code 通用 JSON 設定**：
  ```json
  {
    "mcpServers": {
      "alang": {
        "command": "alang",
        "args": ["mcp"]
      }
    }
  }
  ```
- **Codex（`~/.codex/config.toml`）**：
  ```toml
  [mcp_servers.alang]
  command = "alang"
  args = ["mcp"]
  ```

> **實務小提醒**：透過全域 MCP Server 呼叫 `alang_cas` 或 `alang_bus` 時，因為背景 MCP 程序的工作目錄不一定在目標專案根目錄，建議傳入專案的絕對路徑 `store_dir`（例如 `"/path/to/project/.alang-cas"`），即可精準喚醒對應專案的結晶記憶。

若只需要單一專案透過 `AGENTS.md` 啟用，也可在目標專案加上：
```markdown
## 業務規則、結晶記憶與審批流程（A-Lang Ω）
- 進場先以 `alang cas status --store .alang-cas` 喚醒專案不變量。
- 修改 `specs/*.alang` 後必須執行 `alang check specs --z3 --strict` 直到 `ok: true`。
- `src/specs_generated/` 由 `alang build` 自動產生，禁止人工或 AI 手改。
```

---

## 第三步：加進目標專案的 CI（防 AI 偷改生成檔或繞過閘門）

在業務專案的 GitHub Actions CI 加上檢查：

```yaml
- name: Install Z3
  run: sudo apt-get update && sudo apt-get install -y z3
- name: Verify specs & ensure generated code is up-to-date
  run: |
    alang build specs --out-dir src/specs_generated --target ts --z3 --strict
    git diff --exit-code src/specs_generated
```

只要有人（或 AI）手改了產出檔、破壞記憶單調性或沒過 Z3 驗證，CI 會在 1 秒內直接擋下。
