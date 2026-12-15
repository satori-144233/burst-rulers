$ErrorActionPreference='Stop'
Set-Location $PSScriptRoot
foreach ($k in 1..16) {
 $end=if($k -eq 1){40}elseif($k -eq 2){50}elseif($k -eq 3){43}elseif($k -eq 16){60}else{[Math]::Max(38,3*$k+16)}
 ./run.ps1 $k (3*$k) $end
}
$log='../data/audit.csv'
'L,k,m,preceding_count,optimum_count,nodes_at_m' | Set-Content $log
./audit.ps1 | Add-Content $log
python verify.py | Tee-Object -FilePath '../data/verification.txt'
if ($LASTEXITCODE -ne 0){throw 'Verification failed'}
