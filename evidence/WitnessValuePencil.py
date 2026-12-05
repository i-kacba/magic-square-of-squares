
"""Projective value pencils and split elliptic covers with two marked endpoints."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd, isqrt, lcm

from cypari2 import Pari

P0 = (139129,83521,319225,360721,180625,529,42025,277729,222121)
Q0 = (82369,78481,156025,179281,105625,31969,55225,132769,128881)
LINES = ((0,1,2),(3,4,5),(6,7,8),(0,3,6),(1,4,7),(2,5,8),(0,4,8),(2,4,6))
M = P0[4]
pari = Pari()


def root(value):
    q = Q(value)
    if q <= 0:
        return None
    a,b = isqrt(q.numerator),isqrt(q.denominator)
    return Q(a,b) if a*a==q.numerator and b*b==q.denominator else None


def orient(cells, rot, reflect):
    grid = tuple(tuple(cells[3*i:3*i+3]) for i in range(3))
    if reflect:
        grid = tuple(row[::-1] for row in grid)
    for _ in range(rot):
        grid = tuple(zip(*grid[::-1]))
    return tuple(n for row in grid for n in row)


def shape_key(cells):
    return tuple(sorted(abs(cells[i]/cells[4]-1) for i in (0,2)))


def pencil(name):
    if name=="Turn":
        endpoint = orient(P0,1,False)
    elif name=="Flip":
        endpoint = orient(P0,2,True)
    else:
        endpoint = tuple(Q(M,Q0[4])*v for v in Q0)
    assert all(v>0 for v in endpoint) and len(set(endpoint))==9
    assert all(sum(endpoint[i] for i in line)==3*M for line in LINES)
    a,b = P0[0]-M,P0[2]-M
    c,d = endpoint[0]-M,endpoint[2]-M
    assert a*d!=b*c and a!=c and b!=d
    assert Q(d-b,c-a) not in (0,-1,Q(42025,41496),Q(138600,139129))
    return tuple((Q(p),Q(q-p)) for p,q in zip(P0,endpoint))


def values(forms,t):
    return tuple(a+b*t for a,b in forms)


def slots(cells):
    return tuple(i for i,v in enumerate(cells) if root(v))


def common(forms):
    return tuple(i for i in range(9) if i in slots(values(forms,0)) and i in slots(values(forms,1)))


def ratio_forms(forms,anchor,ref):
    a,b = forms[anchor]
    c,d = forms[ref]
    det = a*d-b*c
    if not det:
        return None
    return tuple(((d*u-c*v)/det,(a*v-b*u)/det) for u,v in forms)


def cubic(ratios, triple):
    factors = tuple(ratios[i] for i in triple)
    if any(not b for _,b in factors):
        return None
    K = Q(1)
    for a,b in factors:
        K *= b
    offsets = tuple(K*a/b for a,b in factors)
    if len(set(offsets))!=3:
        return None
    D = lcm(*(c.denominator for c in offsets))
    a,b,c = (k*D**2 for k in offsets)
    e = pari.ellinit([0,int(a+b+c),0,int(a*b+a*c+b*c),int(a*b*c)])
    return e,K,D,tuple(map(int,(a,b,c)))


def ordinate(ratios, triple, r):
    ans = Q(1)
    for i in triple:
        x = root(ratios[i][0]+ratios[i][1]*r)
        assert x is not None
        ans *= x
    return ans


def point(e,x,y):
    p=pari([str(x),str(y)])
    assert pari.ellisoncurve(e,p)
    return p


def parameter(forms,anchor,ref,r):
    a,b=forms[anchor]
    c,d=forms[ref]
    denominator = d-r*b
    return (r*a-c)/denominator if denominator else None


def check(forms,name,t,anchor,meta,seen):
    if t is None:
        return "parameter infinity"
    cells = values(forms,t)
    if min(cells)<=0:
        return "nonpositive"
    if len(set(cells))!=9:
        return "collision"
    if t in (0,1) or shape_key(cells) in (
            shape_key(values(forms,0)),shape_key(values(forms,1))):
        return "endpoint orbit"
    grid = tuple(v/cells[anchor] for v in cells)
    found = slots(grid)
    assert all(sum(grid[i] for i in line)==3*grid[4] for line in LINES)
    orbit = (shape_key(grid),tuple(sorted(grid)))
    if orbit in seen:
        return "repeated square scale"
    seen.add(orbit)
    if len(found)==9:
        den = lcm(*(root(v).denominator for v in grid))
        roots = tuple(int(den*root(v)) for v in grid)
        primitive = gcd(*roots)
        board = tuple((n//primitive)**2 for n in roots)
        assert len(set(board))==9 and min(board)>0
        assert all(sum(board[i] for i in line)==3*board[4] for line in LINES)
        print("FULL",name,meta,"parameter",t,"grid",board,flush=True)
        raise SystemExit(90)
    return len(found),t,anchor,found,tuple(root(grid[i]) for i in found),meta


def save(name,result,stats,best):
    if isinstance(result,str):
        stats[result]+=1
        return
    n,t,anchor,found,roots,meta = result
    stats[n]+=1
    key=(-n,max(abs(t.numerator),t.denominator),anchor,t)
    if not best or key<best[0]:
        best[:]=[key,result]
    if n>=5:
        print("AT LEAST FIVE",name,result,flush=True)


# Nontrivial combinations of the two marked points, always in their
# common Kummer coset. The second stage grows from the first secants.
COMBINATIONS = ((2,1),(2,-1),(1,2),(1,-2),(3,0),(0,3),
                (3,2),(3,-2),(2,3),(2,-3),(4,1),(4,-1),(1,4),(1,-4))


def elliptic(name, anchored):
    forms=pencil(name)
    share=common(forms)
    print("PENCIL",name,"forms",forms,"common",share,"combinations",COMBINATIONS,flush=True)
    stats=Counter()
    best=[]
    seen=set()
    models=0
    anchors=tuple(i for i in share if i!=4) if anchored else (4,)
    for anchor in anchors:
        targets=tuple(i for i in share if i!=anchor and (not anchored or i!=4))
        for triple in combinations(targets,3):
            ref=triple[0]
            ratios=ratio_forms(forms,anchor,ref)
            if ratios is None:
                stats["constant reference"]+=1
                continue
            model=cubic(ratios,triple)
            if model is None:
                stats["degenerate cubic"]+=1
                continue
            e,K,D,offsets=model
            marked=[]
            for t in (0,1):
                cells=values(forms,t)
                r=cells[ref]/cells[anchor]
                marked.append(point(e,K*D**2*r,K*D**3*ordinate(ratios,triple,r)))
            p,q=marked
            models+=1
            print("MODEL",name,anchor,triple,"offsets",offsets,"K",K,"D",D,
                  "points",marked,"orders",(int(pari.ellorder(e,p)),int(pari.ellorder(e,q))),flush=True)
            def multiples(g):
                return {n:pari.ellmul(e,g,n) for n in range(-4,5)}
            pm,qm=multiples(p),multiples(q)
            for a,b in COMBINATIONS:
                combined=pari.elladd(e,pm[a],qm[b])
                if len(combined)==1:
                    stats["identity"]+=1
                    continue
                if not combined[1]:
                    stats["branch point"]+=1
                    continue
                x=Q(str(combined[0]))
                r=x/(K*D**2)
                t=parameter(forms,anchor,ref,r)
                if t is not None:
                    assert all(root(ratios[i][0]+ratios[i][1]*r) for i in triple)
                meta=("elliptic",anchor,triple,(a,b))
                save(name,check(forms,name,t,anchor,meta,seen),stats,best)
    print("FINAL ELLIPTIC",name,anchored,"models",models,"counts",dict(stats),
          "best",best,flush=True)


# A conic line with slope (p*m0+q*m1)/(p+q), using the secant of
# the marked roots and a tangent at the second marked point.
WEIGHTS=((1,1),(1,-2),(2,-1),(2,1),(1,2),(3,1),(1,3),(3,-1),(1,-3))


def conic(name):
    forms=pencil(name)
    share=common(forms)
    print("PENCIL",name,"forms",forms,"common",share,"weights",WEIGHTS,flush=True)
    stats=Counter()
    best=[]
    seen=set()
    models=0
    for anchor in share:
        others=[i for i in share if i!=anchor]
        for ref,target in combinations(others,2):
            ratios=ratio_forms(forms,anchor,ref)
            if ratios is None:
                stats["constant reference"]+=1
                continue
            a,b=ratios[target]
            if not (a*b):
                stats["degenerate conic"]+=1
                continue
            models+=1
            for signx,signy in product((1,-1),repeat=2):
                start,finish=values(forms,0),values(forms,1)
                x0,y0=(root(start[i]/start[anchor]) for i in (ref,target))
                x1=signx*root(finish[ref]/finish[anchor])
                y1=signy*root(finish[target]/finish[anchor])
                if x0==x1:
                    stats["vertical secant"]+=1
                    continue
                m0=(y1-y0)/(x1-x0)
                m1=b*x1/y1
                for p,q in WEIGHTS:
                    m=(p*m0+q*m1)/(p+q)
                    if m*m==b:
                        stats["asymptote"]+=1
                        continue
                    x=x0+2*(b*x0-m*y0)/(m*m-b)
                    y=y0+m*(x-x0)
                    assert y*y==a+b*x*x
                    t=parameter(forms,anchor,ref,x*x)
                    meta=("conic",anchor,ref,target,(signx,signy),(p,q))
                    save(name,check(forms,name,t,anchor,meta,seen),stats,best)
    print("FINAL CONIC",name,"models",models,"counts",dict(stats),"best",best,flush=True)



def local(name):
    forms=pencil(name)
    clear=lcm(*(x.denominator for pair in forms for x in pair))
    forms=tuple((int(a*clear),int(b*clear)) for a,b in forms)
    print("INTEGRAL FORMS",name,forms,"denominator",clear,flush=True)
    moduli=((2,3),(2,4),(2,5),(2,6),(3,1),(3,2),(3,3),(3,4),
            (5,1),(5,2),(5,3),(7,1),(7,2),(11,1),(11,2),(13,1),(13,2),
            (17,1),(19,1),(23,1),(29,1),(31,1),(37,1),(41,1),(43,1),
            (47,1),(53,1),(59,1),(61,1),(67,1),(71,1),(73,1),(79,1),
            (83,1),(89,1),(97,1),(101,1))
    first=None
    for p,k in moduli:
        m=p**k
        sq={r*r %m for r in range(m)}
        charts=[(r,1) for r in range(m)]+[(1,s) for s in range(0,m,p)]
        hist=Counter()
        for u,v in charts:
            residues=[(a*v+b*u)%m for a,b in forms]
            tests={(i,j) for i,j in combinations(range(9),2) if residues[i]*residues[j]%m not in sq}
            for size in range(9,0,-1):
                if any(not (set(combinations(slots,2))&tests)
                       for slots in combinations(range(9),size)):
                    hist[size]+=1
                    break
        if max(hist)<9 and first is None:
            first=(p,k)
        print("LOCAL",name,p,k,sorted(hist.items()),flush=True)
    print("FINAL LOCAL",name,"first nine-square obstruction",first,flush=True)

if __name__ == "__main__":
    from sys import argv
    mode,name=argv[1:3]
    if mode=="local":
        local(name)
    elif mode=="conic":
        conic(name)
    else:
        elliptic(name,mode=="anchor")
