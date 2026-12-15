"""Replay in isolation. Run from a checkout or extracted ZIP."""
import csv, hashlib, os, re, shutil, subprocess, sys, tempfile
from pathlib import Path
if not __debug__ or os.environ.get('PYTHONOPTIMIZE'):
    raise SystemExit("Verification requires enabled Python assertions")
base=Path(__file__).resolve().parents[1]
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def run(name,work):
    subprocess.run([sys.executable,'-B',name],cwd=work,check=True)
log=(base/'lean/verification.log').read_text(encoding='utf-8-sig')
assert 'PASS 15 modules, 55 axiom reports' in log and log.count(' SHA256 ')==15 and len(list((base/'lean').glob('*.lean')))==15 and 'sorryAx' not in log
for f in (base/'lean').glob('*.lean'):
    assert f.name+' SHA256 '+digest(f).upper() in log
    assert not re.search(r'\b(?:sorry|admit|axiom)\b',f.read_text(encoding='utf8'))
rows=list(csv.DictReader((base/'data/optima.csv').open(encoding='utf-8-sig')))
assert len(rows)==357
for t in rows:
    f=base/'certificates'/("k{k}-L{L}.csv".format(**t))
    assert digest(f)==t['run_sha256'],f
assert len(list((base/'certificates').glob('*.csv')))==357
with tempfile.TemporaryDirectory() as temp:
    tmp=Path(temp)
    for d in ('data','theory','certificates','solvers','checks','independent','paper'):
        shutil.copytree(base/d,tmp/d)
    for f in ('solvers/verify.py','checks/prefix.py','solvers/compare_profiles.py','theory/triangles.py','theory/grid.py'):
        run(f,tmp)
    if '--full' in sys.argv:
        for f in ('theory/profiles.py','checks/test_local.py'):
            run(f,tmp)
        run('verify_local.py',tmp/'independent')
    for f in ['data/'+x+'.csv' for x in ('audit','counts','offset','optima')]+['theory/stable.csv']:
        assert (base/f).read_bytes()==(tmp/f).read_bytes(),f
print('PASS: 357 stored witnesses, reconstructed tables and Lean source digests')

