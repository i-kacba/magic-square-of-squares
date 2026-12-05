"""Replay the local certificates for the selected Fisher–Yan numerator.

The integer vectors in the log are certificate inputs. This replay performs
only rational arithmetic, valuation tests and a rigorous real interval check.
The Hensel and Hilbert-symbol interpretations are in EdgeJ01FisherYan.md.
"""

from sympy import Matrix, Rational as R, ilcm
from fractions import Fraction
from itertools import combinations
from math import isqrt
from pathlib import Path
import json

def vunit(v,p):
    n,d=Fraction(v).as_integer_ratio()
    if not n: return None
    e=0
    while n%p==0: e+=1; n//=p
    while d%p==0: e-=1; d//=p
    return e,Fraction(n,d)

def modrat(q,p):
    q=Fraction(q)
    return q.numerator*pow(q.denominator,-1,p)%p

def skew(u):
    a,b,c,d,e,f=u
    return Matrix([[0,a,b,d],[-a,0,c,-e],[-b,-c,0,f],[-d,e,-f,0]])

def star(M):
    a,b,c,d,e,f=[M[i,j] for i,j in [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]]
    return Matrix([[0,-f,e,-d],[f,0,-c,b],[-e,c,0,-a],[d,-b,a,0]])

def lam(x):
    a,b,c,d=x
    return Matrix([[0,0,d,0,c,b],[0,-d,0,c,0,-a],[d,0,0,-b,-a,0],[-c,b,-a,0,0,0]])

log=Path("logs/EdgeJ01FisherYanPencils.log").read_text().splitlines()
_,_,_,mm,hh=json.loads(next(line for line in log if line.startswith("PENCIL [70")).split(" ",1)[1])
M=Matrix(mm).applyfunc(R); H=Matrix(hh).applyfunc(R)
log=Path("logs/EdgeJ01FisherYanGamma.log").read_text().splitlines()
j,mn,coeff,_=json.loads(next(line for line in log if line.startswith("GAMMA ")).split(" ",1)[1])

def F(x):return x if isinstance(x,Fraction) else Fraction(str(x))
Tmap=M.inv()*Matrix([
    [0,1,0,0,0,0],
    [-1,0,0,0,0,0],
    [0,0,-1,R(105,10),0,0],
    [0,0,R(1,10),-1,0,0],
    [0,0,0,0,-1,20],
    [0,0,0,0,R(4,77),-1]])
denU=ilcm(*[t.q for t in Tmap])
denH=ilcm(*[t.q for t in H])
denX=denU**2*denH
denG=denX**2
denB=denX**4*denH**2

def fp(p,x):
    return int(vunit(x,p)[0]) if x else 10000

def eq_and_jac(a):
    x,h,y,z,m,n=a
    return [3*h*h+200*x*x-50*(y*y+6*y*z+105*z*z),
        40*h*h+2695*x*x-847*m*m-326095*n*n,
        5*(y*y+70*y*z+105*z*z)-847*m*n], Matrix([
            [400*x,6*h,-50*(2*y+6*z),-50*(6*y+210*z),0,0],
            [5390*x,80*h,0,0,-1694*m,-652190*n],
            [0,0,5*(2*y+70*z),5*(70*y+210*z),-847*n,-847*m]])
def three_quadric_precision(a,p):
    e,J=eq_and_jac(a)
    pm=min((fp(p,J[:,list(I)].det()),I) for I in combinations(range(6),3))
    v=min(fp(p,x) for x in e)
    return pm[0],v,pm[1]


def replay(p,V,cols,d,N,ri,i,j,minor_data,gamma_data,den_vals,bit):
    V=[R(x) for x in V]
    assert all(x.q==1 for x in V)
    e,J=eq_and_jac(V)
    assert fp(p,J[:,cols].det())==d and 2*d<N
    assert min(fp(p,x) for x in e)>=N
    U=Tmap*Matrix(V)
    X=(skew(U)*skew(H*U))[ri,:].T
    B=lam(X)*H*lam(X).T
    t=B[i,i]*B[j,j]-B[i,j]*B[j,i]
    G=sum(c*X[i]*X[j] for c,(i,j) in zip(coeff,mn))
    assert t and G
    assert list(map(lambda x:fp(p,x),[denX,denB,denG]))==den_vals
    margin=3 if p==2 else 1
    modulus=p if p!=2 else 8
    with_t=vunit(t,p)
    with_g=vunit(G,p)
    assert [with_t[0], modrat(with_t[1],modulus)]==minor_data
    assert [with_g[0], modrat(with_g[1],modulus)]==gamma_data
    precision=N-d
    assert min(fp(p,v) for v in X)<precision-den_vals[0]
    assert with_t[0]+margin<=precision-den_vals[1]
    assert with_g[0]+margin<=precision-den_vals[2]
    h,u=vunit(-t/9,p)
    residue=modrat(u,modulus)
    assert h%2==0
    assert (residue==1 if p==2 else pow(residue,(p-1)//2,p)==1)
    assert (int(gamma_data[1]!=1) if p==3 else gamma_data[0]%2)==bit
    print(p,"d",d,"precision",N,"minor",minor_data,"gamma",gamma_data,"symbol",bit)
    return bit

rows=[json.loads(line[6:]) for line in Path("logs/EdgeJ01FisherYanLocal.log").read_text().splitlines()
      if line.startswith("LOCAL ")]
assert [c[0] for c in rows]==[2,3,5,11,17]
finite_sum=sum(replay(*row) for row in rows)
class Interval:
    def __init__(self,l,u=None):
        self.l=F(l)
        self.u=F(u) if u is not None else self.l
    def __neg__(self):return Interval(-self.u,-self.l)
    def __add__(self,x):
        if not isinstance(x,Interval):x=Interval(x)
        return Interval(self.l+x.l,self.u+x.u)
    __radd__=__add__
    def __sub__(self,x): return self+-iv(x)
    def __rsub__(self,x): return iv(x)+-self
    def __mul__(self,x):
        x=iv(x)
        q=[self.l*x.l,self.l*x.u,self.u*x.l,self.u*x.u]
        return Interval(min(q),max(q))
    __rmul__=__mul__
    def __truediv__(self,x):
        x=iv(x)
        if x.l<=0<=x.u:raise ValueError("divides zero")
        return self*Interval(1/x.u,1/x.l)
    def sign(self):return -1 if self.u<0 else 1 if self.l>0 else 0
    def sqrt(self):
        D=10**100
        assert self.l>0
        l=isqrt(self.l.numerator*D*D//self.l.denominator)
        u=isqrt(self.u.numerator*D*D//self.u.denominator)+1
        return Interval(Fraction(l,D),Fraction(u,D))
def iv(x):return x if isinstance(x,Interval) else Interval(x)
def mm(X,Y):return [[sum(x*y for x,y in zip(row,col)) for col in zip(*Y)] for row in X]
def skv(U):
    a,b,c,d,e,f=U
    return [[0,a,b,d],[-a,0,c,-e],[-b,-c,0,f],[-d,e,-f,0]]
def lv(X):
    a,b,c,d=X
    return [[0,0,d,0,c,b],[0,-d,0,c,0,-a],[d,0,0,-b,-a,0],[-c,b,-a,0,0,0]]
def mat_l(M):
    return [[F(v) for v in M[i,:]] for i in range(M.rows)]
def real_place():
    sa=iv(105).sqrt()
    sb=iv(385).sqrt()
    aa=iv(462)*sa
    bb=iv(240)*sb
    up=(aa-4620)/((35+sa)/2).sqrt()
    um=(-aa-4620)/((35-sa)/2).sqrt()
    vp=(bb-4620)/iv(22).sqrt()
    vm=(-bb-4620)/iv(22).sqrt()
    for ch in [1,-1]:
        V=[iv(4620)/iv(70).sqrt(),iv(ch*4620),(up+um)/2,(up-um)/(2*sa),
           (vp+vm)/2,(vp-vm)/(2*sb)]
        u=[sum(q*v for q,v in zip(row,V)) for row in mat_l(Tmap)]
        hu=[sum(q*v for q,v in zip(row,u)) for row in mat_l(H)]
        for idx,x in enumerate(mm(skv(u),skv(hu))):
            if not any(w.sign() for w in x):continue
            L=lv(x)
            B=mm(mm(L,mat_l(H)),list(zip(*L)))
            ga=sum(c*x[i]*x[j] for c,(i,j) in zip(coeff,mn))
            if not ga.sign():continue
            for i,j in combinations(range(4),2):
                t=B[i][i]*B[j][j]-B[i][j]*B[j][i]
                if t.sign()!=-1:continue
                print("REAL",json.dumps([ch,idx,i,j,str(t.l//1),str(-((-t.u)//1)),str(ga.l//1),str(-((-ga.u)//1)),int(ga.sign()==-1)]))
                return int(ga.sign()==-1)
u=real_place()
assert u is not None
assert (finite_sum+u)%2==1
print("Cassels–Tate entry:",(finite_sum+u)%2)
