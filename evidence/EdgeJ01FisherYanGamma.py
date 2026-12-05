"""Exact Fisher–Yan numerator replay from the oriented pencil certificate.

Run from the evidence directory. Every quartic factorization, signed
specialization and trace is checked over Q(sqrt(105),sqrt(385)).
"""

from sympy import Matrix, Rational as R, zeros, ilcm, diag, symbols, expand, Poly, QQ, sqrt
from itertools import combinations
from functools import reduce
from math import gcd
from pathlib import Path
import json

theta=diag(0,-1,Matrix([[20,210],[2,20]]),Matrix([[R(77,3),R(1540,3)],[R(4,3),R(77,3)]]))
D=diag(1,1,theta[2:4,2:4]**2,theta[4:6,4:6]**2)
G0=Matrix([[int(i+j==5) for j in range(6)] for i in range(6)])
cases=[(70,R(35,2),R(1,2),22,3080),(21,R(483,2),R(-47,2),1,84),(30,R(15,2),R(1,2),22,-660)]

def skew(u):
    a,b,c,d,e,f=u
    return Matrix([[0,a,b,d],[-a,0,c,-e],[-b,-c,0,f],[-d,e,-f,0]])

def lam(x):
    a,b,c,d=x
    return Matrix([[0,0,d,0,c,b],[0,-d,0,c,0,-a],[d,0,0,-b,-a,0],[-c,b,-a,0,0,0]])

def vec(v): return [str(x) for x in v]

log=Path("logs/EdgeJ01FisherYanPencils.log").read_text().splitlines()
rows=[json.loads(line.split(' ',1)[1]) for line in log if line.startswith("PENCIL ")]
assert len(rows)==3
anchor=json.loads(next(line for line in log if line.startswith("ANCHOR ")).split(' ',1)[1])
Xeta=Matrix(list(map(R,anchor[2])))
mats=[(c,n,Matrix(g).applyfunc(R),Matrix(t).applyfunc(R),Matrix(h).applyfunc(R)) for c,n,g,t,h in rows]

Fco=[0,4620,23100,36549,17247,-813,9]
X=symbols('x1:5')
def star_model(Q,B):
    ij=[(0,1,1),(0,2,1),(1,2,1),(0,3,1),(1,3,-1),(2,3,1)]
    return expand(sum(a*b*Q[r,s]*(B[i,k]*B[j,l]-B[i,l]*B[j,k])
        for r,(i,j,a) in enumerate(ij) for s,(k,l,b) in enumerate(ij)))

def covariants(H):
    T=G0*H
    L=lam(X)
    B=L*H*L.T
    Es={}
    for i in [1,3]:
        M=(L*G0*T**i*L.T)[:3,:3]
        p=Poly(expand(M.det()),*X,domain=QQ)
        assert all(m[3]>=2 for m in p.monoms())
        Es[i]=Poly.from_dict({(a,b,c,d-2):v for (a,b,c,d),v in p.terms()},X).as_expr()
    q={}
    for j in [0,1,2]:
        q[j]=sum((R(Fco[i],9)*G0*T**(i-j-1) for i in range(j+1,7)),zeros(6,6))
    f0=Es[1]/18
    fs=[f0,star_model(q[2],B)-2*Fco[4]*f0,-star_model(q[1],B)+Fco[3]*f0,
        star_model(q[0],B),9*Es[3]-star_model(Fco[2]*q[2]-Fco[3]*q[1]+Fco[4]*q[0],B)
            -(Fco[1]*Fco[5]-4*Fco[2]*Fco[4]+2*Fco[3]**2)*f0]
    return [dict(Poly(p,*X,domain=QQ).terms()) for p in fs]

K=QQ.algebraic_field(sqrt(105),sqrt(385))
zero,one=K.zero,K.one
def Kq(x):
    return K.convert(R(x))
s,t=map(K.from_sympy,[sqrt(105),sqrt(385)])
th=[zero,-one,Kq(20)+2*s,Kq(20)-2*s,(Kq(77)+4*t)/Kq(3),(Kq(77)-4*t)/Kq(3)]
parts=[(0,)+tail for tail in combinations(range(1,6),2)]
def vprod(v):
    return reduce(lambda a,b:a*b,v,one)
def convolve(A,B):
    C={}
    for e,a in A.items():
        for f,b in B.items():
            w=tuple(x+y for x,y in zip(e,f))
            C[w]=C.get(w,zero)+a*b
    return {e:c for e,c in C.items() if c!=zero}
def mkpow(*args):
    v=[0]*4
    for i in args:v[i]+=1
    return tuple(v)
mons2=list(combinations(range(4),2)); mons2=[(i,i) for i in range(4)]+mons2

def makeQ(fs,weight):
    E={}
    for O,w in zip(fs,weight):
        for m,c in O.items():E[m]=E.get(m,zero)+Kq(c)*w
    F={e:c for e,c in E.items() if c!=zero}
    i=next(i for i in range(4) if mkpow(i,i,i,i) in F)
    a=F[mkpow(i,i,i,i)]
    def val(*args):return F.get(mkpow(*args),zero)/a
    C={mkpow(i,i):one}
    for j in range(4):
        if j==i:continue
        C[mkpow(i,j)]=val(i,i,i,j)/Kq(2)
        C[mkpow(j,j)]=(val(i,i,j,j)-C[mkpow(i,j)]**2)/Kq(2)
    for j,k in combinations(range(4),2):
        if i in (j,k):continue
        C[mkpow(j,k)]=val(i,i,j,k)/Kq(2)-C[mkpow(i,j)]*C[mkpow(i,k)]
    assert {e:v*a for e,v in convolve(C,C).items()}==F
    return a,C

def Xi(vec,c,a,b,d):
    v,E0,y,z,m,n=map(Kq,vec)
    return [v**2,c*E0**2,(a+b*s)*(y+z*s)**2,(a-b*s)*(y-z*s)**2,d*(m+n*t)**2,d*(m-n*t)**2]
def embed(vec):
    v,E0,y,z,m,n=map(Kq,vec)
    return [v,E0,y+z*s,y-z*s,m+n*t,m-n*t]
def qeval(Q,x):
    return sum((c*vprod(Kq(z)**k for z,k in zip(x,e)) for e,c in Q.items()),zero)
def invdiag(Q,j):
    M=[[Q[mkpow(a,b)]/Kq(2 if a!=b else 1) for b in range(4)]+[Kq(int(a==j))] for a in range(4)]
    for k in range(4):
        r=next(r for r in range(k,4) if M[r][k]!=zero)
        M[k],M[r]=M[r],M[k]
        v=M[k][k]; M[k]=[m/v for m in M[k]]
        for r in range(4):
            if r==k:continue
            v=M[r][k]
            M[r]=[a-v*b for a,b in zip(M[r],M[k])]
    return M[j][4]/Kq(4)

spec=[]
for (c,n,_,M,H),(_,a,b,d,_) in zip(mats,cases):
    fs=covariants(H)
    S=H*G0*H
    for rr in range(1,20):
        u=Matrix([rr+3*j+j*j for j in range(6)])
        coord=embed(D*M*u)
        vals=Xi(D*M*u,Kq(c),Kq(a),Kq(b),Kq(d))
        mm=Kq(n)*vprod(coord)
        v=skew(H*u)*skew(u)*skew(S*u)
        aij=v+v.T
        if all(vv!=zero for vv in vals) and all((vprod(vals[i] for i in J)+mm)!=zero for J in parts):
            break
    else:
        raise ValueError('no specialization')
    assert vprod(vals)==mm**2
    spec.append((coord,vals,mm,aij,fs))
    print("COVARIANTS",c,"terms",[len(r) for r in fs],"specialization",vec(u),flush=True)
xi3=[one,Kq(30),(Kq(15)+s)/2,(Kq(15)-s)/2,Kq(22),Kq(22)]
nu0=[one,Kq(7),(Kq(49)-5*s)/2,(Kq(49)+5*s)/2,one,one]
nu=[xi3[i]*nu0[i]*vprod(spec[j][0][i] for j in range(3)) for i in range(6)]
assert all(vprod(spec[j][1][i] for j in range(3))==nu[i]**2 for i in range(6))
assert vprod(spec[j][2] for j in range(3))==vprod(nu)
out=[dict((mkpow(i,j),zero) for i,j in mons2) for _ in range(4)]
for J in parts:
    C=[i for i in range(6) if i not in J]
    r2=-sum((th[i] for i in J),zero)
    s2=-sum((th[i] for i in C),zero)
    r1=sum((th[i]*th[j] for i,j in combinations(J,2)),zero)
    s1=sum((th[i]*th[j] for i,j in combinations(C,2)),zero)
    r0=-vprod(th[i] for i in J)
    s0=-vprod(th[i] for i in C)
    L1=9*(r0*s2+r2*s0);L2=9*(r0+s0);L3=9*(r1+s1)
    weights=[L2**2-L1*L3,L1,L2,L3,one]
    atoms=[]
    for _,xi,m,aij,fs in spec:
        al,Q=makeQ(fs,weights)
        w1=vprod(xi[i] for i in J)
        w2=vprod(xi[i] for i in C)
        ww=w1+w2+2*m
        chi=sum((Q[mkpow(i,j)]*Kq(aij[i,j]) for i,j in mons2),zero)
        assert chi!=zero and -9*ww==al*chi**2,('chi',J,ww,al,chi)
        atoms.append((al,Q,w1,m,ww,chi))
    mu0=vprod(nu[i] for i in J)*vprod(1+m/w1 for _,_,w1,m,_,_ in atoms)
    assert mu0**2==vprod(z[4] for z in atoms)
    mu=mu0*atoms[2][5]/(atoms[2][4]*atoms[0][5]*atoms[1][5])
    assert atoms[0][0]*atoms[1][0]/atoms[2][0]==-9*mu**2
    a=mu*qeval(atoms[1][1],Xeta)
    for j in range(4):
        b=a*invdiag(atoms[2][1],j)
        for e,v in atoms[0][1].items():out[j][e]+=b*v
    print('PARTITION',list(J),'all square and orientation identities pass',flush=True)
for j,qq in enumerate(out):
    vs=[K.to_sympy(qq[mkpow(i,k)]) for i,k in mons2]
    assert all(v.is_Rational for v in vs)
    if not any(vs):continue
    D0=ilcm(*[v.q for v in vs])
    ints=[int(v*D0) for v in vs]
    g=gcd(*ints)
    print("GAMMA",json.dumps([j,[list(m) for m in mons2],[v//g for v in ints],str(R(g,D0))]),flush=True)
