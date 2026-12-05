"""Successive universal central elementary 2-extensions by consistent pc collection.
A weight-c commutator has square in weight c+1 since degree one has exponent 2.
"""
from rs import wiring,inputs,rowadd,quotient
from functools import lru_cache
from itertools import combinations_with_replacement
import sys
def bits(x):
    while x:
        v=x&-x;yield v.bit_length()-1;x^=v
def lift(weights,corr,defs,rel,c):
    n=len(weights); cells=[]; tails={}; span={}
    for j in range(n):
        for i in range(j+1):
            wt=weights[j]+(1 if i==j else weights[i])
            if (j,i) not in defs and wt<=c:
                tails[j,i]=1<<len(cells);cells.append((j,i))
    @lru_cache(maxsize=240000)
    def letter(a,i):
        j=a.bit_length()-1
        if j<i:return (a|1<<i,0)
        b=a^(1<<j); key=(j,i); delta=corr.get(key,0); z=tails.get(key,0)
        if j==i: return b|delta,z
        b,d=letter(b,i);z^=d;b,d=letter(b,j);z^=d
        if delta: b,d=multiply(b,delta);z^=d
        return b,z
    def multiply(a,b):
        z=0
        for i in bits(b):a,q=letter(a,i);z^=q
        return a,z
    def rhs(j,i):
        s=corr.get((j,i),0)
        if i!=j:s|=(1<<i)|(1<<j)
        return s,tails.get((j,i),0)
    for i,j,k in combinations_with_replacement(range(n),3):
        left,z=rhs(k,j);a,u=letter(left,i)
        right,v=rhs(j,i);b,w=multiply(1<<k,right)
        assert a==b
        rowadd(z^u^v^w,span)
    for word in rel:
        a=z=0
        for i in word:
            a,u=letter(a,i-1);z^=u
        assert not a;rowadd(z,span)
    conv,dim=quotient(span,len(cells));newcorr=dict(corr); newdefs=set(defs)
    for k,key in enumerate(cells):
        if k not in span:newdefs.add(key)
        if conv[k]:newcorr[key]=newcorr.get(key,0)^(conv[k]<<n)
    letter.cache_clear()
    return weights+[c]*dim,newcorr,newdefs,dim
def series(name,maxclass):
    lines=inputs()[name]; rel=wiring(lines)[2];w=[1]*len(lines);corr={};defs=set();print(name,'class 1',len(w),flush=True)
    for c in range(2,maxclass+1):
        w,corr,defs,dim=lift(w,corr,defs,rel,c);print(name,'class',c,'increment',dim,'log2order',len(w),flush=True)
        if not dim:break
if __name__=='__main__':series(sys.argv[1],int(sys.argv[2]))
