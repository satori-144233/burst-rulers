from math import isqrt
def grid(n,k,b):
 c=(n-k)//2
 E=max(2*k,2*b+k)
 if E>c:return list(range(n+1))
 left=set(range(E+1))|set(range(0,c+1,b))|{c}
 return sorted(left|{n-x for x in left}|set(range(c,n-c+1)))
def check(n,k,b):
 A=grid(n,k,b)
 assert len(A)<=2*max(2*k,2*b+k)+k+4+n//b
 full=(1<<(n+1))-1; bits=sum(1<<x for x in A)
 for i in range(1,len(A)-k):
  w=bits-sum(1<<x for x in A[i:i+k]);z=w
  for x in A:
   if w>>x&1:z|=w>>x
   if z==full:break
  assert z==full,(n,k,b,i)
if __name__=='__main__':
 cases=0
 for k in range(1,13):
  for b in range(1,13):
   for n in range(3*k,3*k+100):
    check(n,k,b);cases+=1
 print('direct checks',cases)
 for n in [1000,10000,100000]:
  b=(isqrt(n-1)//2)+1
  print(n,7,b,len(grid(n,7,b)))

