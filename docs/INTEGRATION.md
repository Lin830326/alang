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

## 第二步：在業務專案接入（CLI / MCP / 常駐行程任選）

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
        {"code": "E_NON_VIP_CAP", "note": "Standard customers cannot exceed a 25% discount"},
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

改了規則以後，用 `alang diff` 看有沒有哪條變鬆。它比較新舊兩版的每個 `rule` 和 `memory`，變鬆的地方各附一筆新版收下、舊版拒絕的輸入。需要 Z3。下面是把 `policy.alang` 的折扣上限從 25 改成 30，和上次提交的版本比較：

```bash
git worktree add --detach ../old HEAD
alang diff ../old/policy.alang policy.alang
git worktree remove ../old
```

```text
looser rule discount_limit
  E_NON_VIP_CAP (Standard customers cannot exceed a 25% discount)
    accepted by new, rejected by old: {"discount_pct":26,"vip":false}

Total 1 units: looser 1
```

舊版要整個資料夾一起取出來。只取出一個檔案時，它引用的檔案會用到現在的版本，那裡面變鬆的規則就不會列出來。

結束代碼 0 是沒有變鬆；1 是有單元變鬆、被刪除，或看不出來；2 是沒有比較，例如檔案有錯或找不到 Z3。給程式用時加 `--json`：

```json
{
  "ok": false,
  "old": "../old/policy.alang",
  "new": "policy.alang",
  "units": [
    {
      "kind": "rule",
      "name": "discount_limit",
      "status": "looser",
      "looser": [
        {
          "code": "E_NON_VIP_CAP",
          "note": "Standard customers cannot exceed a 25% discount",
          "example": {"discount_pct": 26, "vip": false}
        }
      ]
    }
  ]
}
```

| `status` | 意思 |
| :--- | :--- |
| `looser` | 變鬆：至少有一筆輸入，新版收下、舊版拒絕 |
| `removed` | 新版沒有這個單元。舊版每條條件會拒絕的輸入列在 `looser` |
| `unknown` | 看不出有沒有變鬆，原因在 `message` |
| `tighter` | 沒有變鬆，而且多擋了一些輸入 |
| `not_looser` | 沒有變鬆，看不出有沒有多擋 |
| `added` | 舊版沒有這個單元 |
| `same` | 兩版收下的輸入完全相同 |

- 只要有一個單元是前三種，`ok` 就是 `false`。
- 每個單元的不同之處列在 `looser`、`tighter` 和 `unknown`。每一項是一條條件（`code` 和 `note`），或一個欄位：`field` 例如 `lines[].qty`，`reason` 和下面 `alang eval` 的相同，另外 `missing` 是例子沒有填這個欄位。
- 比較的是收不收同一筆輸入，不是寫法。條件換個寫法，或改成欄位的範圍，都是 `same`。欄位改名是舊的不用再填、新的一定要填，兩邊各列一項。
- 例子都用 alang 的直譯器跑過兩版。Z3 沒有答案，或例子跑出來不符合時，列在 `unknown`，不會當成沒有變。
- `transform`、`flow`、`protocol` 和 `world` 只看內容有沒有改，改了就是 `unknown`。
- `alang memory evolve` 決定一個單元能不能換成新版，只附一筆例子。小數位數變多，或拿掉條件沒有用到的欄位，它不算放寬；`alang diff` 會列出來。
- 沒有比較時回 `{"ok": false, "error": …, "message": …}`。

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

### 方式 C：在自己的程式裡檢查規則（`alang eval --stdio`）

Node、Python、.NET 等程式要在執行時檢查規則，可以開一個 `alang eval`，一直留著用。它只讀指定資料夾裡編譯好的 `.albc`，不使用 Z3 和網路。先把規格編譯好：

```bash
alang example rule --out policy.alang
alang check policy.alang --z3 --strict
alang ir policy.alang --to albc --out rules/policy.albc
alang eval --stdio --allow-root rules
```

啟動之後，每行送一個 JSON 要求，它依送出的順序各回一行；關閉 stdin 就結束。

```text
→ {"v":1,"id":"1","op":"eval","input":{"path":"policy.albc","unit":"discount_limit","input":{"discount_pct":20,"vip":false}}}
← {"v":1,"id":"1","ok":true,"result":{}}
→ {"v":1,"id":"2","op":"eval","input":{"path":"policy.albc","unit":"discount_limit","input":{"discount_pct":30,"vip":false}}}
← {"v":1,"id":"2","ok":false,"error":{"code":"E_RULE","message":"discount_limit failed 1 condition(s)","retry":"no","details":{"issues":[{"code":"E_NON_VIP_CAP","note":"Standard customers cannot exceed a 25% discount"}]}}}
→ {"v":1,"id":"3","op":"eval","input":{"path":"policy.albc","unit":"discount_limit","input":{"discount_pct":"30%","vip":false}}}
← {"v":1,"id":"3","ok":false,"error":{"code":"E_INPUT_TYPE","message":"input has 1 field(s) violating discount_limit declaration","retry":"no","details":{"issues":[{"path":["discount_pct"],"reason":"not_integer"}]}}}
```

要求的欄位都要填：`v` 是 1，`id` 是 1 到 128 個字的文字，`op` 是 `eval`；`path` 是資料夾裡的相對路徑，`unit` 是 `rule` 或 `memory` 的名稱，最裡面的 `input` 是要檢查的資料。

**只有 `"ok":true` 是通過。** 其他回覆、逾時、行程結束，都要當成沒有通過。

| `error.code` | 意思 | `details` |
| :--- | :--- | :--- |
| `E_RULE` | 規則不成立 | `issues`：條件的 `code` 和規格裡的說明 `note`。算不出結果時（例如整數溢位），原因在 `cause` |
| `E_INPUT_TYPE` | 資料不符合宣告，規則沒有執行 | `issues`：位置 `path`（例如 `["lines",1,"qty"]`）和 `reason` |
| `E_NOT_FOUND` | 沒有這個檔案，或檔案裡沒有這個 `unit` | 沒有這個 `unit` 時，`units` 是可以用的名稱 |
| `E_FILE` | 檔案不能用：不是 `.albc`、已損壞，或規格沒有通過檢查 | |
| `E_INPUT`、`E_UNSUPPORTED`、`E_LIMIT` | 要求寫錯、不認得的 `op`、一行超過 4 MiB | |
| `E_INTERNAL` | alang 本身出錯 | |

- `retry` 是 `no` 時，同樣的要求再送一次也沒用；是 `human` 時，要有人修檔案或 alang。
- `details` 最多列 100 項，其餘的數量在 `omitted`。
- `reason` 有 `not_integer`、`not_number`、`out_of_range`、`bad_precision`（小數位數太多）、`not_string`、`bad_length`（清單的長度不對時，不再檢查裡面的項目）、`not_boolean`、`not_in_enum`、`bad_date`、`not_record`、`not_vec`、`not_opinion`、`bad_opinion`。沒有填的欄位會得到它那個型別的原因，例如 `not_integer`。
- 檔案第一次用到時讀取，之後不再重讀。換了規則要重新啟動。
- 數字照寫的內容判斷，不會先轉成浮點數。兩位小數的欄位收到 `0.30000000000000004` 是 `bad_precision`，請先四捨五入，或用文字 `"0.30"` 傳。

Python 的接法如下，其他語言相同。逾時會結束行程，之後要建立新的 `Rules`：

```python
import json, subprocess, threading

class Rules:
    def __init__(self, folder, alang="alang"):
        self.lock = threading.Lock()
        self.process = subprocess.Popen([alang, "eval", "--stdio", "--allow-root", folder],
                                        stdin=subprocess.PIPE, stdout=subprocess.PIPE)

    def check(self, path, unit, values, timeout=10):
        """通過時傳回空的清單，否則傳回問題。沒有得到明確的答案就丟出例外，不會當成通過。"""
        request = {"v": 1, "id": "1", "op": "eval", "input": {"path": path, "unit": unit, "input": values}}
        with self.lock:
            timer = threading.Timer(timeout, self.process.kill)
            timer.start()
            try:
                self.process.stdin.write(json.dumps(request).encode() + b"\n")
                self.process.stdin.flush()
                reply = json.loads(self.process.stdout.readline())
            finally:
                timer.cancel()
        if reply["ok"] is True:
            return []
        if reply["error"]["code"] in ("E_RULE", "E_INPUT_TYPE"):
            return reply["error"]["details"]["issues"]
        raise RuntimeError(reply["error"]["message"])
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
