<#
.SYNOPSIS
  Install alang binary, add it to User PATH, and sync global A-Lang SKILL.md
  to installed AI coding tools (Antigravity / Claude Code / Codex).
#>
param(
  [string]$BinDir = (Join-Path $env:USERPROFILE ".local\bin"),
  [string[]]$Targets = @(),
  [switch]$SkipBuild
)

$ErrorActionPreference = "Stop"

$RepoRoot = (Resolve-Path (Join-Path $PSScriptRoot "..")).Path
$SkillList = @(
  @{ Name = "alang";        Src = (Join-Path $RepoRoot "skills\alang\SKILL.md") },
  @{ Name = "alang-memory"; Src = (Join-Path $RepoRoot "skills\alang-memory\SKILL.md") }
)
$GoDir = Join-Path $RepoRoot "go"
$ExePath = Join-Path $BinDir "alang.exe"

foreach ($sk in $SkillList) {
  if (-not (Test-Path $sk.Src)) {
    Write-Error "SKILL.md not found at: $($sk.Src)"
    exit 1
  }
}

New-Item -ItemType Directory -Force -Path $BinDir | Out-Null

# 1. Build alang.exe from go/ if requested and Go toolchain is available
if (-not $SkipBuild) {
  $GoCmd = $null
  $foundGo = Get-Command go -ErrorAction SilentlyContinue
  if ($foundGo) {
    $GoCmd = $foundGo.Source
  } else {
    foreach ($candidate in @(
      (Join-Path $env:USERPROFILE ".local\go\bin\go.exe"),
      "C:\Program Files\Go\bin\go.exe"
    )) {
      if (Test-Path $candidate) {
        $GoCmd = $candidate
        break
      }
    }
  }

  if (-not $GoCmd) {
    Write-Warning "Go toolchain not found; skipping binary build. Use prebuilt binary or install Go 1.27+."
  } elseif (Test-Path (Join-Path $GoDir "cmd\alang\main.go")) {
    Write-Host "Building alang.exe -> $ExePath ..."
    Push-Location $GoDir
    try {
      & $GoCmd build -trimpath -ldflags="-s -w" -o $ExePath ./cmd/alang
      if ($LASTEXITCODE -ne 0) {
        throw "go build failed with exit code $LASTEXITCODE"
      }
    } finally {
      Pop-Location
    }
  }
}

# 2. Ensure BinDir is on User PATH (idempotent)
$NormBin = $BinDir.TrimEnd('\')
$UserPath = [Environment]::GetEnvironmentVariable("Path", "User")
if (-not $UserPath) { $UserPath = "" }
$Parts = @($UserPath -split ";" | Where-Object { $_ -and $_.Trim() -ne "" })
$HasBin = $false
foreach ($p in $Parts) {
  if ($p.TrimEnd('\').ToLowerInvariant() -eq $NormBin.ToLowerInvariant()) {
    $HasBin = $true
    break
  }
}
if (-not $HasBin) {
  $NewPath = if ($Parts.Count -gt 0) { ($Parts + $BinDir) -join ";" } else { $BinDir }
  [Environment]::SetEnvironmentVariable("Path", $NewPath, "User")
  Write-Host "Added $BinDir to User PATH (restart terminal if already open)."
}
if (-not (($env:Path -split ";") | Where-Object { $_.TrimEnd('\').ToLowerInvariant() -eq $NormBin.ToLowerInvariant() })) {
  $env:Path = "$BinDir;$env:Path"
}

# 3. Sync global skills (alang + alang-memory) to Antigravity / Claude Code / Codex
$ToolConfigs = @{
  "agy"    = @{ Detect = (Join-Path $env:USERPROFILE ".gemini"); SkillRoot = (Join-Path $env:USERPROFILE ".gemini\config\skills") }
  "claude" = @{ Detect = (Join-Path $env:USERPROFILE ".claude"); SkillRoot = (Join-Path $env:USERPROFILE ".claude\skills") }
  "codex"  = @{ Detect = (Join-Path $env:USERPROFILE ".codex");  SkillRoot = (Join-Path $env:USERPROFILE ".codex\skills") }
}

$Explicit = $Targets.Count -gt 0
if (-not $Explicit) {
  $Targets = @("agy", "claude", "codex")
}

$Synced = @()
$HasAgy = $false
foreach ($t in $Targets) {
  $key = $t.ToLowerInvariant()
  if (-not $ToolConfigs.ContainsKey($key)) {
    Write-Warning "Unknown target '$t' (supported: agy, claude, codex)"
    continue
  }
  $cfg = $ToolConfigs[$key]
  if ($Explicit -or (Test-Path $cfg.Detect)) {
    if ($key -eq "agy") { $HasAgy = $true }
    foreach ($sk in $SkillList) {
      $destDir = Join-Path $cfg.SkillRoot $sk.Name
      New-Item -ItemType Directory -Force -Path $destDir | Out-Null
      $Dest = Join-Path $destDir "SKILL.md"
      Copy-Item -Path $sk.Src -Destination $Dest -Force
      $Synced += $Dest
    }
  }
}

# 3b. Idempotently register global Antigravity MCP server (UTF-8 without BOM)
$McpRegistered = $null
if ($HasAgy -and (Test-Path $ExePath)) {
  $McpPath = Join-Path $env:USERPROFILE ".gemini\config\mcp_config.json"
  New-Item -ItemType Directory -Force -Path (Split-Path -Parent $McpPath) | Out-Null
  $RootObj = [ordered]@{ mcpServers = [ordered]@{} }
  if (Test-Path $McpPath) {
    $rawMcp = [System.IO.File]::ReadAllText($McpPath, [System.Text.Encoding]::UTF8)
    if (-not [string]::IsNullOrWhiteSpace($rawMcp)) {
      $parsed = $rawMcp | ConvertFrom-Json
      $RootObj = [ordered]@{}
      foreach ($prop in $parsed.PSObject.Properties) {
        $RootObj[$prop.Name] = $prop.Value
      }
      $serversMap = [ordered]@{}
      if ($RootObj.Contains("mcpServers") -and $null -ne $RootObj["mcpServers"]) {
        foreach ($sp in $RootObj["mcpServers"].PSObject.Properties) {
          $serversMap[$sp.Name] = $sp.Value
        }
      }
      $RootObj["mcpServers"] = $serversMap
    }
  }
  $RootObj["mcpServers"]["alang"] = [ordered]@{
    command = $ExePath
    args    = @("mcp")
  }
  $jsonText = ($RootObj | ConvertTo-Json -Depth 10) + "`n"
  $utf8NoBom = New-Object System.Text.UTF8Encoding($false)
  [System.IO.File]::WriteAllText($McpPath, $jsonText, $utf8NoBom)
  $McpRegistered = $McpPath
}

# 4. Summary
Write-Host ""
Write-Host "=== A-Lang install summary ==="
if (Test-Path $ExePath) {
  $ver = & $ExePath version
  Write-Host "Binary  : $ExePath ($ver)"
} else {
  Write-Host "Binary  : NOT INSTALLED ($ExePath)"
}

$z3Cmd = Get-Command z3 -ErrorAction SilentlyContinue
if ($z3Cmd) {
  Write-Host "Z3      : $($z3Cmd.Source)"
} else {
  Write-Host "Z3      : not found in PATH (--z3 optional; install Z3 for full SMT proofs)"
}

Write-Host "Skills  :"
if ($Synced.Count -eq 0) {
  Write-Host "  (none synced; pass -Targets agy,claude,codex to force creation)"
} else {
  foreach ($s in $Synced) {
    Write-Host "  - $s"
  }
}

Write-Host ""
if ($McpRegistered) {
  Write-Host "MCP     : $McpRegistered (registered `"alang`" -> $ExePath mcp)"
} else {
  Write-Host "MCP config (command: `"alang`", args: [`"mcp`"]):"
  Write-Host "  JSON (Claude/AGY/Generic): { `"mcpServers`": { `"alang`": { `"command`": `"alang`", `"args`": [`"mcp`"] } } }"
}
Write-Host "  TOML (Codex ~/.codex/config.toml): [mcp_servers.alang]`n    command = `"alang`"`n    args = [`"mcp`"]"
