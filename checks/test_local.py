from pathlib import Path
from itertools import combinations
from random import Random
import sys,csv,ast
sys.path.insert(0,'theory')
from profiles import match, count
rng=Random(320241)
def actual(a,k):
 n=a[-1]
 full=(1<<(n+1))-1
 mask=sum(1<<x for x in a)
 for i in range(1,len(a)-k):
  x=mask-sum(1<<v for v in a[i:i+k])
  reach=x
  for y in a:
   if (x>>y)&1:reach|=x>>y
  if reach!=full:return False
 return True
def profile(k,h,holes):
 n=3*k+h;s=h-len(holes)
 def side(H):
  X={x-k for x in H if k<x<k+h}
  v=[0]+[i for i in range(1,h) if i not in X]+[h]*h
  runs=[]
  for i in X:
   j=i
   while j in X:j-=1
   runs.append((i,i-j))
  return v,runs,X
 a,b=side(holes),side({n-x for x in holes})
 for p in [a[0],b[0]]:
  if any(2*p[s+q-1]<h+q-1 for q in range(1,h-2*s+1)):return False
 return match(h,s,a,b)
def check(k,h,H):
 n=3*k+h
 a=[x for x in range(n+1) if x not in H]
 result=actual(a,k)
 assert result==profile(k,h,H),(k,h,H,result)
 return result
checks=passed=0
for h in range(1,8):
 for k in [h,h+1,h+2]:
  for z in range(h+1):
   for H in combinations(range(k+1,2*k+h),z):
    passed+=check(k,h,set(H));checks+=1
print('exhaustive',checks,passed,flush=True)
for j in range(25000):
 h=rng.randrange(1,33);k=rng.randrange(h,h+40)
 H=set(rng.sample(range(k+1,2*k+h),rng.randrange(h+1)))
 passed+=check(k,h,H);checks+=1
print('total',checks,passed)
for r in csv.DictReader(open('theory/stable.csv')):
 h,s,c,e=map(ast.literal_eval,r.values())
 for k in [h,2*h+1,100]:
  a,b=e
  if len(c)-1>k-h+1:continue
  H={k+i for i in a}|{2*k+h-i for i in b}|set(range(k+h,k+h+len(c)-1))
  assert len(H)==h-s and check(k,h,H)
 print(h,s,c)

