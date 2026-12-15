param([string]$Lean="lean")
$ErrorActionPreference="Stop"
$exe=(Get-Command $Lean -CommandType Application).Source
$old=$env:LEAN_PATH
$dir=Join-Path ([IO.Path]::GetTempPath()) ("burst-"+[guid]::NewGuid())
New-Item -ItemType Directory -Path $dir | Out-Null
$modules='Burst','Stability','Window','Rank','Lower','Counting','Layout','Local','Suff','Support','Bridge','Main','Sorted','Witness','Excess'
$log=@(& $exe --version)
if ($LASTEXITCODE -ne 0 -or $log[0] -notmatch 'version 4\.8\.0') {throw "Expected Lean 4.8.0"}
$found=@(Get-ChildItem -LiteralPath $PSScriptRoot -Filter '*.lean' | ForEach-Object { $_.BaseName })
if (Compare-Object $modules $found) {throw "Unexpected module set"}
Push-Location $dir
try {
  $env:LEAN_PATH=$dir
  $checks=0
  foreach ($m in $modules) {
    Copy-Item -LiteralPath (Join-Path $PSScriptRoot "$m.lean") -Destination $dir
    if (Select-String -Path "$m.lean" -Pattern '^\s*(axiom|opaque|unsafe)\b|\b(sorry|admit)\b') { throw "Unchecked declaration in $m" }
    $hash=(Get-FileHash "$m.lean" -Algorithm SHA256).Hash
    $log+="$m.lean SHA256 $hash"
    $out=@(& $exe -o "$m.olean" "$m.lean")
    if ($LASTEXITCODE -ne 0) {throw ($out -join [Environment]::NewLine)}
    foreach ($line in $out) {
      if ($line -notmatch "^'.+' (does not depend on any axioms|depends on axioms: \[(Classical\.choice|propext|Quot\.sound)(, (Classical\.choice|propext|Quot\.sound))*\])$") {throw $line}
      $checks++
    }
    $log+=$out
    Write-Output "$m OK"
  }
  if ($checks -ne 55) {throw "Unexpected audit count $checks"}
  $log+="PASS 15 modules, $checks axiom reports"
  $log | Set-Content (Join-Path $PSScriptRoot 'verification.log') -Encoding utf8
  Write-Output $log[-1]
} finally {
  Pop-Location
  $env:LEAN_PATH=$old
  foreach ($m in $modules) {
    foreach ($ext in 'lean','olean') {
      $file=Join-Path $dir "$m.$ext"
      if (Test-Path -LiteralPath $file) {Remove-Item -LiteralPath $file}
    }
  }
  if (!(Get-ChildItem -LiteralPath $dir -Force)) {Remove-Item -LiteralPath $dir}
}
