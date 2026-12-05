"""Canonical height enclosures on Y^2=X(X-A)(X-B), A,B positive integers.

Analytic endpoint bounds are rigorous. Decimal display uses floating point.
Run directly to see Bremner's four singleton/sibling controls.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, isqrt, log
import numpy as np

def point_sum(P,R,A,B):
    if P is None: return R
    if R is None: return P
    x,y=P; z,w=R
    if x==z and y==-w: return None
    s=(3*x*x-2*(A+B)*x+A*B)/(2*y) if x==z else (w-y)/(z-x)
    h=s*s+A+B-x-z
    return h,s*(x-h)-y

def height(P,A,B,k=5,binary=False):
    if P is None: return (0,0)
    n,d=P[0].as_integer_ratio()
    for _ in range(k):
        n,d=(n*n-A*B*d*d)**2,4*n*d*(n-A*d)*(n-B*d)
        if not d: return (0,0)
        g=gcd(n,d); n//=g; d//=g
    assert n>=max(A,B)*d and d>0
    R=256*(A*B*(A-B))**4; D=max(A,B)
    if binary:
        # Rational, outward enclosures in units of log(2), using 2^{b-1} <= n < 2^b.
        c=R.bit_length()+2*(D.bit_length()-abs(A-B).bit_length()+1)
        l=n.bit_length();return (Q(3*(l-1)-c,6*4**k),Q(l,2*4**k))
    hi=log(n)/(2*4**k)
    return hi-(log(R)+2*log(D/abs(A-B)))/(6*4**k),hi

def bremner(t,s,k=5,binary=False):
    m=425**2; A=2*m; B=A+t
    pts=[]; xs=[]
    for x in (0,t,s,-s,t+s,t-s):
        z=x+m; yy=z*(z-A)*(z-B)
        if yy>=0 and isqrt(yy)**2==yy: pts.append((Q(z),Q(isqrt(yy)))); xs.append(x)
    bounds=[height(P,A,B,k,binary) for P in pts]
    lo=np.diag([a for a,_ in bounds]); hi=np.diag([b for _,b in bounds]);
    for i,j in combinations(range(len(pts)),2):
        S=point_sum(pts[i],pts[j],A,B); D=point_sum(pts[i],(pts[j][0],-pts[j][1]),A,B)
        a,b=height(S,A,B,k,binary); c,d=height(D,A,B,k,binary)
        lo[i,j]=lo[j,i]=(a-d)/4; hi[i,j]=hi[j,i]=(b-c)/4
    # A positive Gershgorin lower bound certifies positive definiteness.
    margin=min(lo[i,i]-sum(max(abs(lo[i,j]),abs(hi[i,j])) for j in range(len(pts)) if i!=j) for i in range(len(pts)))
    return xs, bounds, (lo+hi)/2, margin

if __name__=='__main__':
    a=373**2-425**2; b=565**2-425**2
    for t,s in ((a,b),(-a,b),(b,a),(-b,a)):
        print('t',t,'x, height intervals, midpoint Gram, diagonal dominance margin')
        for val in bremner(t,s): print(val)
        exact=bremner(t,s,binary=True)[-1]; assert exact>0; print('exact margin in units of log(2):',exact)
