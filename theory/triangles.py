from math import isqrt
import csv
from pathlib import Path
def layout(k,h):
 assert 2<=h<=k
 H=h//2; t=(isqrt(8*H-7)-1)//2
 n=3*k+h
 gaps=set(range(1,H))-{i*(i+1)//2 for i in range(1,t+1)}
 holes={k+x for x in gaps}|{n-k-x for x in gaps}
 if h%2:holes.add(k+h)
 A=[x for x in range(n+1) if x not in holes]
 assert len(A)==3*k+1+2*t+2
 return A
def verify(a,k):
 n=a[-1];bits=sum(1<<x for x in a)
 full=(1<<(n+1))-1
 for i in range(1,len(a)-k):
  x=bits-sum(1<<v for v in a[i:i+k])
  r=x
  for y in a:
   if x>>y&1:r|=x>>y
   if r==full:break
  assert r==full,(i,k,n)
if __name__=='__main__':
 c=0
 for h in range(2,101):
  for k in [h,h+1,2*h,2*h+1]:
   verify(layout(k,h),k);c+=1
 print('direct window checks:',c)
 for row in csv.DictReader(open(Path(__file__).with_name('stable.csv'))):
  h,s=int(row['h']),int(row['s'])
  if h>=2:assert (s+2)**2>=8*((h-2)//3)+16 and (s-1)**2<=8*(h//2)-7
 print('bounds checked against table')

