using System;
using System.IO;
using System.Numerics;
public class AuditSearch {
    int L,k,m;
    public long N,C;
    bool Complete(ulong a){
        ulong gaps=a;
        for(ulong b=a;b!=0;b&=b-1)gaps|=a>>BitOperations.TrailingZeroCount(b);
        return gaps+1==1UL<<(L+1);
    }
    bool Survives(ulong a){
        ulong suffix=a-1,prefix=1;
        for(int j=0;j<k;j++)suffix&=suffix-1;
        for(;;){
            if(!Complete(prefix|suffix))return false;
            if(suffix==(1UL<<L))return true;
            suffix&=suffix-1;
            ulong left=a^prefix;
            prefix|=left & (0UL-left);
        }
    }
    // Check high differences under every possible deletion using just the bits
    // of the occupied outer prefixes. Middle positions cannot contribute.
    bool Outer(ulong a,int distance,int left,int right){
        ulong q=a & (a>>distance);
        if(!BitOperations.IsPow2(q) && q!=0){
            // When rank gap exceeds k, only the two outer lists need checking.
            if(m-left-right>=k-1){
                ulong s=q;
                // Each side must have at least one witness with a protected
                // endpoint or two that cannot be covered in k consecutive ranks.
                if((s&1)==0){
                    int x=BitOperations.TrailingZeroCount(s),y=BitOperations.Log2(s);
                    if(BitOperations.PopCount((a>>x)&((1UL<<(y-x))-1))<k)return false;
                }
                s=q<<distance;
                if((s>>L)==0){
                    int x=BitOperations.TrailingZeroCount(s),y=BitOperations.Log2(s);
                    if(BitOperations.PopCount((a>>x)&((1UL<<(y-x))-1))<k)return false;
                }
            }
            return true;
        }
        return false;
    }
    void Explore(ulong a,int p,int left,int right){
        ++N;
        int missing=m-left-right;
        if(missing==0){if(Survives(a))C++;return;}
        int width=L+1-2*p;
        if(width==missing){
            if(Survives(a|(((1UL<<missing)-1)<<p)))C++;
            return;
        }
        int d=L-p;
        for(int action=0;action<4;action++){
            int l=action>>1,r=action&1;
            if(l+r>missing || missing-l-r>width-2)continue;
            ulong b=a|((ulong)l<<p)|((ulong)r<<d);
            if(Outer(b,d,left+l,right+r))Explore(b,p+1,left+l,right+r);
        }
    }
    public long Count(int n,int t,int size){
        L=n;k=t;m=size;N=0;C=0;
        if(m>=2*k+2){
            ulong mask=(1UL<<(k+1))-1;
            Explore(mask|(mask<<(L-k)),k+1,k+1,k+1);
        }
        return C;
    }
}
