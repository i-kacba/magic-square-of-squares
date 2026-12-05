"""Exact small norm shells and the controls for the strengthened content question."""
from collections import defaultdict
from itertools import product
from math import gcd, isqrt

# Coefficients in Q(sqrt(17)) are doubled for integer arithmetic.
def raw_norm_shell(w):
    cap=isqrt(4*w)
    terms=[(a,b) for a,b in product(range(-cap,cap+1),repeat=2)
           if (a-b)%2==0 and a*a+17*b*b<=4*w]
    dp={(0,0):1}
    for k in range(1,5):
        next_dp=defaultdict(int)
        for (total, mixed),count in dp.items():
            for a,b in terms:
                square_sum=total+a*a+17*b*b
                if square_sum<=4*w:
                    next_dp[square_sum,mixed+a*b]+=count
        dp=next_dp
        if k>=2:yield dp.get((4*w,0),0)

for w,expected in [(5,(8,24,48)),(11,(0,24,288)),(23,(0,0,960)),(27,(0,80,1088))]:
    actual=tuple(raw_norm_shell(w)); assert actual==expected
    print('K integral ordered signed 2/3/4-square counts for',w,actual)

# e' = 5 sqrt(17)(4+sqrt(17)), both displayed coordinates divided by 2.
assert 7**2+17+11**2+9*17==4*85 and 2*7+2*11*3==4*20
assert 4**2-17==-1
assert 18**2-321==3
assert 5==1**2+2**2 and {abs(1-4-4),abs(1-4+4)}=={1,7}

def pairs(e):
    return [(e*e-x*x, gcd(e,x),x,isqrt(2*e*e-x*x)) for x in range(1,e)
            if isqrt(2*e*e-x*x)**2==2*e*e-x*x]

assert next(e for e in range(1,66) if len(pairs(e))>=4)==65
print('first four-direction center',65,pairs(65))
e=697
h,k=sorted([d for d,g,x,z in pairs(e) if g in (17,41)],reverse=True)
a,b=(h+k)//2,(h-k)//2
c=[e*e+i for i in (a,-a,b,-b)]
assert all(pow(n,(p-1)//2,p)==1 for n in c for p in (17,41))
assert [isqrt(n)**2==n for n in c]==[False,False,False,True]
print('center 697 edges',[(x,z,g) for d,g,x,z in pairs(e) if g in (17,41)],'corners',c)

# At 3 all invertible quaternion residues have Hopf product 1.
def mul(q,t):
    a,b,c,d=q; w,x,y,z=t
    return a*w-b*x-c*y-d*z,a*x+b*w+c*z-d*y,a*y-b*z+c*w+d*x,a*z+b*y-c*x+d*w

units=0
for a,b,c,d in product(range(3),repeat=4):
    if (a*a+b*b+c*c+d*d)%3:
        r,x,y,z=mul(mul((a,b,c,d),(0,1,1,1)),(a,-b,-c,-d))
        assert r==0 and x*y*z%3==1
        units+=1
assert units==48
print('all',units,'invertible quaternion residues in characteristic 3 verified')

from census import inferred_checks
assert all(inferred_checks(5,24,24))  # complete repeated-value magic board

# In doubled coordinates, multiplication is kept in Z[sqrt(17)] here.
def fm(x,y):
    a,b=x;c,d=y
    return a*c+17*b*d,a*d+b*c

def add(x,y,t=1):return tuple(a+t*b for a,b in zip(x,y))

def legs(p,q):
    return add(fm(p,p),fm(q,q),-1),tuple(2*a for a in fm(p,q))

assert legs((5,1),(3,1)) == ((16,4),(64,16))
assert legs((13,3),(1,1)) == ((304,76),(128,32))
assert ((-5)+4*7,-4*(-5)+7)==(23,27)
print('unit-rescaled Gaussian parameters for DEF and CEG, and ABC rotation verified')
