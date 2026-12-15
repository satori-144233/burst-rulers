using System;
using System.Numerics;
using System.IO;
using System.Linq;
public sealed class BurstSearch {
    int n,k,m; long nodes,leaves,solutions;
    ulong sample;
    ulong[] erase=new ulong[64];
    int[] rank=new int[64];
    ulong all;
    static int Pop(ulong a)=>BitOperations.PopCount(a);
    static int First(ulong a)=>BitOperations.TrailingZeroCount(a);
    bool Check(ulong a,int d){
        ulong bad=all;
        for(ulong q=a&(a>>d); q!=0; q&=q-1){
            int i=First(q);
            bad&=erase[rank[i]] | erase[rank[i+d]];
            if(bad==0)return true;
        }
        return false;
    }
    void Visit(int j,int lo,int hi,ulong a,ulong reverse,ulong once,ulong twice,bool sym){
        ++nodes;
        int todo=m-lo-hi,free=n+1-2*j;
        int deficit=2*n-1-Pop(once)-Pop(twice);
        if(deficit>todo*(2*m-todo-1)/2)return;
        if(j>1 && !Check(a,n-j+1))return;
        if(todo==0){
            ++leaves;
            for(int d=n-j;d>0;--d)if(!Check(a,d))return;
            if(solutions==0)sample=a;
            solutions+=sym?1:2;
            return;
        }
        if(free>todo+1) Visit(j+1,lo,hi,a,reverse,once,twice,sym);
        int b=n-j;
        ulong l=1UL<<j, r=1UL<<b;
        if(free>todo || free==1){
            rank[j]=lo;
            Push(j+1,lo+1,hi,a,reverse,once,twice,sym&&j==b,j,l,r);
            if(!sym && j!=b){
                rank[b]=m-hi-1;
                Push(j+1,lo,hi+1,a,reverse,once,twice,false,b,r,l);
            }
        }
        if(todo>=2){
            rank[j]=lo;rank[b]=m-hi-1;
            ulong u=(a>>j)|(reverse>>b), common=(a>>j)&(reverse>>b);
            Push(j+1,lo+1,hi+1,a|l,reverse|r,once|u,twice|(once&u)|common,sym,b,r,l);
        }
    }
    void Push(int j,int lo,int hi,ulong a,ulong rev,ulong once,ulong twice,bool sym,int x,ulong bit,ulong rb){
        ulong u=a>>x,v=rev>>(n-x);
        Visit(j,lo,hi,a|bit,rev|rb,once|u|v,twice|(once&(u|v))|(u&v),sym);
    }
    public void Solve(int N,int K,string path){
        n=N;k=K;
        if(n<3*k || k<1 || n>=63)throw new Exception("outside domain");
        using(var f=new StreamWriter(path,false)){
            f.WriteLine("L,k,m,nodes,leaves,solutions,witness");
            for(m=2*k+2;m<=n+1;++m){
                all=(1UL<<(m-1-k))-1;
                Array.Clear(erase,0,64);
                for(int i=0;i<m-1-k;i++)for(int t=1;t<=k;t++)erase[i+t]|=1UL<<i;
                ulong a=0,once=0,twice=0;
                for(int i=0;i<=n;i++)if(i<=k||i>=n-k){
                    rank[i]=i<=k?i:m-1-n+i;
                    ulong u=0;
                    for(int p=0;p<i;p++)if((a&(1UL<<p))!=0)u|=1UL<<(i-p);
                    twice|=once&u;once|=u;a|=1UL<<i;
                }
                nodes=leaves=solutions=0;sample=0;
                Visit(k+1,k+1,k+1,a,a,once,twice,true);
                string ruler=string.Join(" ",Enumerable.Range(0,n+1).Where(i=>(sample&(1UL<<i))!=0));
                string line=$"{n},{k},{m},{nodes},{leaves},{solutions},{ruler}";
                f.WriteLine(line); f.Flush();
                if(solutions>0){Console.WriteLine(line);break;}
            }
        }
    }
}
