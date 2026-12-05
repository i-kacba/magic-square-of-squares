"""Function-field 2-descent on the (1-u^2)-twist.
Masks encode (-1,2,u-1,u+1,u,u+2), in this order.
"""
from fractions import Fraction as Q
from itertools import product
from math import prod,isqrt

def at(mask,t):
    factors=(-1,2,t-1,t+1,t,t+2); picked=[x for i,x in enumerate(factors) if mask>>i&1]
    return int(0 in picked),prod(x for x in picked if x)

def square(z):
    z=Q(z);return z>=0 and isqrt(z.numerator)**2==z.numerator and isqrt(z.denominator)**2==z.denominator

one=(0,0,0); neg=1; two=2; Dfac=4|8
d01=two|Dfac; d02=32|Dfac; d12=16|Dfac
tors=[one,(d01^d02,d01,d02),(d01^neg,(d01^neg)^d12,d12),(d02^neg,d12^neg,d02^d12)]
section=(neg|4,neg|8,Dfac)

def same_local(a,b,t):
    return all(v==0 and square(k) for v,k in (at(x^y,t) for x,y in zip(a,b)))

def real_ok(c,t):
    d=1-t*t;r=(0,2*d,(2+t)*d); signs=[at(x,t)[1]>0 for x in c]
    return all(signs) or signs==[x==min(r) for x in r]

def candidates():
    out=[(a,b,a^b) for a,b in product(range(64),repeat=2) if not a&16 and not b&32 and not (a^b)&2]
    print('support',len(out))
    for t in (-1,1):
        out=[c for c in out if any(same_local(c,T,t) for T in tors)]
        print('I0*',t,len(out))
    out=[c for c in out if all(real_ok(c,Q(t,2)) for t in (-5,-3,-1,1,3))];print('real',len(out))
    return out

if __name__=='__main__':
    out=candidates(); expected=set(tors)|{tuple(x^y for x,y in zip(T,section)) for T in tors}
    print('residual',sorted(set(out)-expected));print('missing',sorted(expected-set(out)))
