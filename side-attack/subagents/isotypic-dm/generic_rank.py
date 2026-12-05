"""Finite-field L-polynomial for the (1-u^2) twist; coefficient counts are exact."""
from itertools import product
from math import isqrt
import numpy as np

def counts(p,k,modulus):
    q=p**k; pw=p**np.arange(k); ix=np.arange(q)
    digits=ix[:,None]//pw%p
    sq=np.zeros((q,2*k-1),dtype=np.int64)
    for i in range(k):
        for j in range(k): sq[:,i+j]+=digits[:,i]*digits[:,j]
    for j in range(2*k-2,k-1,-1):
        sq[:,j-k:j]-=(sq[:,j]%p)[:,None]*np.array(modulus)
    squares=set((sq[:,:k]%p@pw).tolist()); assert len(squares)==(q+1)//2
    leg=np.array([0 if x==0 else (1 if x in squares else -1) for x in ix])
    one=digits[1]; plus=(digits+one)%p@pw; minus=(digits-one)%p@pw
    xx=leg[plus]*leg[minus]; tt=leg[(-digits+one)%p@pw]*leg[plus]
    total=0
    for t,b in zip(digits,tt):
        if b: total-=int(b)*int(xx@leg[(digits-one-t)%p@pw])
    return total

def run(p,polys):
    sums=[counts(p,k,v) for k,v in enumerate(polys,1)]; L=[1]
    for k in range(1,5):
        z=sum(s*L[k-i] for i,s in enumerate(sums[:k],1)); assert z%k==0; L.append(z//k)
    x=list(L); mult=0
    while sum(a*p**(len(x)-1-i) for i,a in enumerate(x))==0:
        mult+=1; q=[x[0]]
        for a in x[1:-1]: q.append(a+p*q[-1])
        x=q
    print(p,sums,L,'analytic rank',mult)

if __name__=='__main__':
    run(5,[[0],[2,0],[1,1,0],[2,0,0,0]])
    run(7,[[0],[1,0],[2,0,0],[1,1,0,0]])
