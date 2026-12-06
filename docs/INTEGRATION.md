# 跨專案整合指南（將 A-Lang 推上獨立 GitHub 並接入任意專案）

這份工具完全不綁定特定業務領域，只要三步就能讓 `akashic-works`、`akashic-aps` 或任何新專案共用同一套 `.alang` 規格語言。

---

## 第一步：建立並推送獨立的 GitHub Repo

```bash
# 在 alang 根目錄執行（本機已先幫你初始化好 git）
git add .
git commit -m "feat: alang v0.3.0 (rule/transform/flow + Z3 + TS/Python)"

# 在 GitHub 建好空的 repo 後推送（例如 your-org/alang）
git remote add origin https://github.com/<你的帳號或組織>/alang.git
git branch -M main
git push -u origin main
```

---

## 第二步：在業務專案接入（兩種方式任選）

### 方式 A：直接用單一執行檔 `alang.exe`（最快）或掛載原始碼
- 本機編好的 `alang.exe` 只有 **3.60 MB**、免裝 Node 即可在任何資料夾直接執行（也可在目標專案用 `node tools/alang/src/cli.ts`）。
- 把業務規格統一放進目標專案的 `specs/*.alang`。
- 一鍵驗證與編譯：
  - **TypeScript 專案**：
    ```bash
    alang build specs --out-dir src/specs_generated --target ts --z3 --strict --emit-tests-dir src/specs_generated
    ```
  - **Python 專案**：
    ```bash
    alang build specs --out-dir app/specs_generated --target py --z3 --strict
    ```
  - **Go 專案**：
    ```bash
    alang build specs --out-dir internal/specs_generated --target go --z3 --strict
    ```

### 方式 B：一鍵常駐到本機所有 AI 工具（Antigravity / Claude Code / Codex）

執行 repo 內建的安裝腳本，自動編譯 `alang` 放進 `~/.local/bin`，並同步 [skills/alang/SKILL.md](../skills/alang/SKILL.md) 到本機偵測到的全域目錄：

- **Windows（PowerShell 5.1+）**：
  ```powershell
  powershell -NoProfile -ExecutionPolicy Bypass -File scripts/install.ps1
  ```
- **macOS / Linux**：
  ```bash
  bash scripts/install.sh
  ```

同步後所有專案都能直接觸發 A-Lang（含觸發邊界規範）：
- Antigravity：`~/.gemini/config/skills/alang/SKILL.md`
- Claude Code：`~/.claude/skills/alang/SKILL.md`
- Codex：`~/.codex/skills/alang/SKILL.md`

### 方式 C：透過 `alang mcp` 接入（給無終端機 Agent 或 MiniMax／自建平台）

同一個 `alang` 單一執行檔內建零依賴 stdio MCP Server（提供 `alang_guide`、`alang_check`、`alang_build`、`alang_explain`）：

- **Claude Desktop / Claude Code / Antigravity / 通用 JSON 設定**：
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

若只需要單一專案透過 `AGENTS.md` 啟用，也可在目標專案加上：
```markdown
## 業務規則、資料轉換與審批流程（A-Lang）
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
    node tools/alang/src/cli.ts build specs --out-dir src/specs_generated --target ts --z3 --strict
    git diff --exit-code src/specs_generated
```

只要有人（或 AI）手改了產出檔卻沒過 Z3 驗證，CI 會在 1 秒內直接擋下。
