param([int]$K=0,[int]$L=0)
$ErrorActionPreference="Stop"
Set-Location $PSScriptRoot
if(-not ('AuditSearch' -as [type])){Add-Type -Path ./Audit.cs -CompilerOptions /optimize}
foreach($file in Get-ChildItem '../certificates/k*.csv'){
 $row=Import-Csv $file.FullName | Select-Object -Last 1
 if(($K -ne 0 -and $row.k -ne $K) -or ($L -ne 0 -and $row.L -ne $L)){continue}
 $a=[AuditSearch]::new()
 $lower=$a.Count($row.L,$row.k,([int]$row.m-1))
 $upper=$a.Count($row.L,$row.k,$row.m)
 if(($lower -ne 0) -or ($upper -ne [long]$row.solutions)){throw "Mismatch $row got $lower $upper"}
 "$($row.L),$($row.k),$($row.m),$lower,$upper,$($a.N)"
}
