from itertools import combinations
from math import comb
import csv
def subsets(n,r):
 for c in combinations(range(1,n+1),r):
  yield frozenset(c)
def choices(h,s,r):
 for holes in subsets(h-1,r):
  p=[0]+[i for i in range(1,h) if i not in holes]+[h]*h
  if all(2*p[s+q-1]>=h+q-1 for q in range(1,h-2*s+1)):
   runs=[];l=0
   for i in range(1,h):
    l=l+1 if i in holes else 0
    if l:runs.append((i,l))
   yield p,runs,holes
def match(h,s,a,b):
 x,u,A=a;y,v,B=b
 if any(x[l]>i for i,l in v) or any(y[l]>i for i,l in u):return False
 for j in range(s):
  r=s-1-j
  m=max(x[j],y[r])
  if x[j]+y[r]+m<h-1:return False
  if 2*m<h-1:
   sums={i+t for i in x[:j+1] for t in y[:r+1]}
   if any(i not in sums for i in range(m+1,h-m)):return False
 return True
def find(h):
 for s in range(h+1):
  z=h-s; coeff=[0]*(z+1);examples={}
  groups=[list(choices(h,s,r)) for r in range(min(z,h-1)+1)]
  for i,L in enumerate(groups):
   for j in range(min(i,z-i)+1):
    for a in L:
     for b in groups[j]:
      if match(h,s,a,b):
       d=z-i-j;coeff[d]+=1+(i!=j)
       examples[d]=(sorted(a[2]),sorted(b[2]))
  if any(coeff):
   while not coeff[-1]:coeff.pop()
   return [h,s,coeff,examples[len(coeff)-1]]
def count(k,row):
 h,s,c,e=row
 return sum(v*comb(k-h+1,i) for i,v in enumerate(c))
if __name__=='__main__':
 with open('theory/stable.csv','w',newline='') as f:
  w=csv.writer(f);w.writerow(['h','s','coefficients','max_degree_example'])
  for h in range(1,17):
   row=find(h);print(row,flush=True);w.writerow(row);f.flush()


