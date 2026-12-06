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
$SkillSrc = Join-Path $RepoRoot "skills\alang\SKILL.md"
$GoDir = Join-Path $RepoRoot "go"
$ExePath = Join-Path $BinDir "alang.exe"

if (-not (Test-Path $SkillSrc)) {
  Write-Error "SKILL.md not found at: $SkillSrc"
  exit 1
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

# 3. Sync global SKILL.md to Antigravity / Claude Code / Codex
$ToolConfigs = @{
  "agy"    = @{ Detect = (Join-Path $env:USERPROFILE ".gemini"); SkillDir = (Join-Path $env:USERPROFILE ".gemini\config\skills\alang") }
  "claude" = @{ Detect = (Join-Path $env:USERPROFILE ".claude"); SkillDir = (Join-Path $env:USERPROFILE ".claude\skills\alang") }
  "codex"  = @{ Detect = (Join-Path $env:USERPROFILE ".codex");  SkillDir = (Join-Path $env:USERPROFILE ".codex\skills\alang") }
}

$Explicit = $Targets.Count -gt 0
if (-not $Explicit) {
  $Targets = @("agy", "claude", "codex")
}

$Synced = @()
foreach ($t in $Targets) {
  $key = $t.ToLowerInvariant()
  if (-not $ToolConfigs.ContainsKey($key)) {
    Write-Warning "Unknown target '$t' (supported: agy, claude, codex)"
    continue
  }
  $cfg = $ToolConfigs[$key]
  if ($Explicit -or (Test-Path $cfg.Detect)) {
    New-Item -ItemType Directory -Force -Path $cfg.SkillDir | Out-Null
    $Dest = Join-Path $cfg.SkillDir "SKILL.md"
    Copy-Item -Path $SkillSrc -Destination $Dest -Force
    $Synced += $Dest
  }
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
Write-Host "MCP config (command: `"alang`", args: [`"mcp`"]):"
Write-Host "  JSON (Claude/AGY/Generic): { `"mcpServers`": { `"alang`": { `"command`": `"alang`", `"args`": [`"mcp`"] } } }"
Write-Host "  TOML (Codex ~/.codex/config.toml): [mcp_servers.alang]`n    command = `"alang`"`n    args = [`"mcp`"]"
