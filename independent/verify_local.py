from itertools import combinations
from math import comb
import json,hashlib
from pathlib import Path

def by_deletion(L,k,H):
    S=[x for x in range(L+1) if x not in H]
    for i in range(1,len(S)-k):
        T=S[:i]+S[i+k:]
        if len({y-x for x,y in combinations(T,2)})!=L:
            return False
    return True

def tests(h,s,A,B):
    def offsets(U):
        return [0]+[v for v in range(1,h) if v not in U]+[h]*h
    a,b=offsets(A),offsets(B)
    for f,g in [(a,b),(b,a)]:
        for v in range(1,h):
            run=v-max(x for x in g if x<=v)
            if run>sum(0<x<=v for x in f):return False
        for q in range(1,h-2*s+1):
            if 2*g[s+q-1]<h+q-1:return False
    for j in range(s):
        r=s-j-1
        m=max(a[j],b[r])
        if set(range(m+1,h-m))-{x+y for x in a[:j+1] for y in b[:r+1]}:return False
    return True
tot=0;data=[]
for h in range(1,8):
 for s in range(h+1):
    z=h-s
    C=[0]*(z+1)
    for d in range(z+1):
        for H in combinations(range(1,2*h-1),z-d):
            C[d]+=tests(h,s,{x for x in H if x<h},{x-h+1 for x in H if x>=h})
    for k in sorted({h,h+1,2*h-1,2*h}):
        L=3*k+h
        ctr=0
        for H in combinations(range(k+1,L-k),z):
            res=by_deletion(L,k,H)
            actual=tests(h,s,{x-k for x in H if x-k<h},{L-k-x for x in H if L-k-x<h})
            assert actual==res,(L,k,H)
            ctr+=res;tot+=1
        assert ctr==sum(c*comb(k-h+1,i) for i,c in enumerate(C))
        data.append((h,s,k,ctr,C))
    print(h,s,tot,flush=True)
Path('local-results.json').write_text(json.dumps(dict(draft_sha256=hashlib.sha256(Path('../paper/local.tex').read_bytes()).hexdigest(),tested=tot,h_s_k_count_coeffs=data),indent=1))
