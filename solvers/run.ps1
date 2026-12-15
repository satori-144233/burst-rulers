param([int]$K=2,[int]$Start=6,[int]$End=40)
$ErrorActionPreference='Stop'
Set-Location $PSScriptRoot
if (-not ('BurstSearch' -as [type])) {Add-Type -Path ./Search.cs -CompilerOptions /optimize}
foreach ($L in $Start..$End){
 $path="../certificates/k$K-L$L.csv"
 [BurstSearch]::new().Solve($L,$K,$ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($path))
}
