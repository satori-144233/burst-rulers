"""Replay all upper certificates and challenge both solvers by small direct enumeration."""
import csv,json,hashlib,itertools
from pathlib import Path
base=Path(__file__).resolve().parents[1]
data=base/'data'
cert=base/'certificates'
def check(a,k):
 for i in range(1,len(a)-k):
  b=a[:i]+a[i+k:]
  if len({y-x for x,y in itertools.combinations(b,2)}) != a[-1]:return False
 return True
def dump(file,header,rows):
 with open(data/file,'w',newline='',encoding='utf8') as f:
  w=csv.writer(f); w.writerow(header); w.writerows(rows)
def table(file):
 with open(file,encoding='utf8') as f:return list(csv.DictReader(f))
aud={(int(t['k']),int(t['L'])):t for t in table(data/'audit.csv')}
rows=[]
direct=0
for path in cert.glob('k*-L*.csv'):
 lines=table(path)
 line=lines[-1]
 n,k,m,c=map(int,(line['L'],line['k'],line['m'],line['solutions']))
 assert path.name==f'k{k}-L{n}.csv'
 assert [int(r['m']) for r in lines]==list(range(2*k+2,m+1))
 assert all(r['solutions']=='0' for r in lines[:-1])
 a=tuple(map(int,line['witness'].split()))
 assert a==tuple(sorted(set(a))) and len(a)==m and a[0]==0 and a[-1]==n and check(a,k)
 t=aud[k,n]
 assert t['preceding_count']=='0' and int(t['optimum_count'])==c>0 and int(t['m'])==m
 if n<=15:
  hist=[sum(check((0,)+u+(n,),k) for u in itertools.combinations(range(1,n),j-2)) for j in range(k+2,m+1)]
  assert sum(hist[:-1])==0 and hist[-1]==c
  direct+=1
 rows.append((k,n,n-3*k,m,m-3*k,c,line['witness'],sum(int(r['nodes']) for r in lines),hashlib.sha256(path.read_bytes()).hexdigest()))
rows.sort()
limits={1:40,2:50,3:43,16:60}
expected={(k,L) for k in range(1,17) for L in range(3*k,limits.get(k,max(38,3*k+16))+1)}
assert len(rows)==len(aud)==len(expected) and set(aud)==expected
dump('audit.csv',list(next(iter(aud.values())).keys()),[list(aud[key].values()) for key in sorted(aud)])
dump('optima.csv','k,L,excess,minimum,minimum_minus_3k,count,witness,search_nodes,run_sha256'.split(','),rows)
for field,file in ((4,'offset.csv'),(5,'counts.csv')):
 by={(r[0],r[2]):r[field] for r in rows}
 dump(file,['k']+list(range(17)),[[k]+[by.get((k,h),"") for h in range(17)] for k in range(1,17)])
print(len(rows),'dual searches including',direct,'direct checks')
for k in range(1,17):
 t=[r for r in rows if r[0]==k]
 print(k,t[0][1],t[-1][1],len(t),[r[5] for r in t[:17]])
