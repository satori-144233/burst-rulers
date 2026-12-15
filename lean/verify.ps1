param([string]$Lean="lean")
$ErrorActionPreference='Stop'
Set-Location $PSScriptRoot
$version=& $Lean --version
if ($LASTEXITCODE -ne 0) {throw "lean --version failed"}
New-Item -ItemType Directory -Force .tools | Out-Null
$oldPath=$env:LEAN_PATH
try {
  $env:LEAN_PATH=(Resolve-Path .tools).Path
  $out=@($version)
  foreach($src in 'Stability','Excess','Burst','Witness'){
    $hash=(Get-FileHash -Algorithm SHA256 "$src.lean").Hash
    $lines=& $Lean -o ".tools/$src.olean" "$src.lean"
    if ($LASTEXITCODE -ne 0) {throw ($lines -join [Environment]::NewLine)}
    if ($lines -match "sorryAx|warning:|error:") {throw "unexpected compiler diagnostic"}
    if (($lines | Measure-Object).Count -lt 3){throw "missing dependency audit"}
    $out+=@("$src.lean SHA256 $hash",$lines,"lean exit 0")
  }
  $out | Set-Content verification.log -Encoding utf8
  Get-Content verification.log
} finally {
  $env:LEAN_PATH=$oldPath
}

