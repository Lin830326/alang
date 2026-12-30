$ErrorActionPreference = 'Stop'

$Repo = 'Lin830326/alang'
$Asset = 'alang-windows-amd64.exe'
$BinDir = if ($env:ALANG_BIN_DIR) { $env:ALANG_BIN_DIR } else { Join-Path $env:USERPROFILE '.local\bin' }
$BaseUrl = "https://github.com/$Repo/releases/latest/download"

$TmpDir = Join-Path ([System.IO.Path]::GetTempPath()) ("alang-install-" + [System.Guid]::NewGuid().ToString('N'))
New-Item -ItemType Directory -Force -Path $TmpDir | Out-Null

try {
    $BinTmp = Join-Path $TmpDir $Asset
    $SumsTmp = Join-Path $TmpDir 'SHA256SUMS.txt'

    Write-Host "Downloading $Asset from $Repo (latest release)..."
    Invoke-WebRequest -UseBasicParsing -Uri "$BaseUrl/$Asset" -OutFile $BinTmp
    Invoke-WebRequest -UseBasicParsing -Uri "$BaseUrl/SHA256SUMS.txt" -OutFile $SumsTmp

    $Expected = $null
    foreach ($line in Get-Content $SumsTmp) {
        if ($line -match '^([0-9a-fA-F]{64})\s+\*?(.+)$' -and $Matches[2].Trim() -eq $Asset) {
            $Expected = $Matches[1].ToLowerInvariant()
            break
        }
    }
    if (-not $Expected) {
        throw "Asset $Asset not found in SHA256SUMS.txt"
    }

    $Actual = (Get-FileHash -Algorithm SHA256 -Path $BinTmp).Hash.ToLowerInvariant()
    if ($Actual -ne $Expected) {
        throw "SHA-256 mismatch for $Asset (expected $Expected, got $Actual)"
    }

    New-Item -ItemType Directory -Force -Path $BinDir | Out-Null
    $Dest = Join-Path $BinDir 'alang.exe'
    Move-Item -Force $BinTmp $Dest

    $UserPath = [Environment]::GetEnvironmentVariable('Path', 'User')
    if (-not $UserPath) { $UserPath = '' }
    $Parts = $UserPath.Split(';', [System.StringSplitOptions]::RemoveEmptyEntries)
    if ($Parts -notcontains $BinDir) {
        [Environment]::SetEnvironmentVariable('Path', ($UserPath.TrimEnd(';') + ';' + $BinDir).TrimStart(';'), 'User')
        Write-Host "Added $BinDir to your User PATH (open a new terminal to use 'alang')."
    }

    Write-Host "Installed alang to $Dest (SHA-256 verified)."
    Write-Host "Next: alang version  |  Connect MCP: claude mcp add alang -- alang mcp"
} finally {
    Remove-Item -Recurse -Force -ErrorAction SilentlyContinue $TmpDir
}
