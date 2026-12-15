"""Recount profiles by assigning both bits at each offset. No interchange quotient."""
import csv,json,math
from pathlib import Path
def recount(h,s):
    counts=[0]*(h-s+1)
    def step(i,x,y,left):
        if left<0:return
        for p in x,y:
            if len(p)>=s+1:
                j=len(p)-1
                if 2*p[-1]<h+j-s:return
        if i-1-x[-1]>=len(y) or i-1-y[-1]>=len(x):return
        if len(x)>=s and len(y)>=s:
            for j in range(s):
                a,b=x[:j+1],y[:s-j]
                m=max(a[-1],b[-1])
                if m+m<h-1:
                    if a[-1]+b[-1]+m<h-1:return
                    sums={u+v for u in a for v in b}
                    if any(t not in sums for t in range(m+1,h-m)):return
        if i==h:
            assert len(x)>=s and len(y)>=s
            counts[left]+=1
            return
        step(i+1,x+[i],y+[i],left)
        if left:
            step(i+1,x+[i],y,left-1)
            step(i+1,x,y+[i],left-1)
            if left>=2:step(i+1,x,y,left-2)
    step(1,[0],[0],h-s)
    while counts and counts[-1]==0:counts.pop()
    return counts
base=Path(__file__).resolve().parents[1]
data={(int(t['k']),int(t['excess'])):t for t in csv.DictReader(open(base/'data/optima.csv',encoding='utf-8-sig'))}
for row in csv.DictReader(open(base/'theory/stable.csv')):
    h,s=int(row['h']),int(row['s'])
    for t in range(s):assert not recount(h,t),(h,t)
    c=recount(h,s)
    assert c==json.loads(row['coefficients']) and c[0]>0,(row,c)
    for k in range(1,h):assert int(data[k,h]['minimum'])==3*k+s+1
    print(h,s,c,flush=True)

