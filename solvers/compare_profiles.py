"""Optional cross-check against the separate stable-profile computation."""
import csv,math,json
from pathlib import Path
P=Path(__file__).resolve().parents[1]
def rows(path):
 with open(P/path,encoding='utf-8-sig') as f:return list(csv.DictReader(f))
profiles={int(r['h']):(int(r['s'])+1,json.loads(r['coefficients'])) for r in rows('theory/stable.csv')}
n=0
for r in rows('data/optima.csv'):
 k=int(r['k']);h=int(r['excess'])
 if 1<=h<=16 and k+1>=h:
  v,c=profiles[h]
  assert sum(math.comb(k-h+1,i)*t for i,t in enumerate(c))==int(r['count']),r
  assert v==int(r['minimum_minus_3k']),r
  n+=1
print(n,'agreements with profiles at k>=h-1')
