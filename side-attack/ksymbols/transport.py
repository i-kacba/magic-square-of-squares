"""Express every type in the same coordinates by flipping selected corner roots."""
from itertools import product
import gzip
import math
import pickle
import random
import sys

import experiment as E
from fields import PrecisionError, val_unit

CORNERS = ((-1,-1),(-1,1),(1,-1))
FLIPS = {}
for choose in product((False,True),repeat=3):
    cells = tuple(c for c,bit in zip(CORNERS,choose) if bit)
    t = "".join(str(int((x in cells) ^ (y in cells))) for x,_,y in E.H.PROG)
    assert t not in FLIPS
    FLIPS[t] = cells
assert set(FLIPS)==set(E.TYPES)


def transport(roots, rho, flips, p, k):
    """Apply rho'=(w+other)/rho when flipping one endpoint of a line."""
    r, s = dict(roots), list(rho)
    for c in flips:
        prec=k
        for j,(x,w,y) in enumerate(E.H.PROG):
            if c not in (x,y):
                continue
            other=y if c==x else x
            num=r[w]+r[other]
            den=s[j]
            if p==0:
                s[j]=1 if (num>0)==(den>0) else -1
                continue
            v,unit=val_unit(den,p)
            if v>=k or num % p**v:
                raise PrecisionError
            prec=min(prec,k-v)
            modulus=p**(k-v)
            s[j]=(num//p**v)*pow(unit,-1,modulus)%modulus
        r[c]=-r[c]
        k=prec
    return r,s,k


def real_rows(flips):
    rays={(b,-a) for _,a,b in E.hl4.LINE_FORMS} | {(-b,a) for _,a,b in E.hl4.LINE_FORMS}
    rays=sorted(rays,key=lambda v:math.atan2(v[1],v[0]))
    for (a0,b0),(a1,b1) in zip(rays,rays[1:]+rays[:1]):
        a,b=a0+a1,b0+b1
        # The signed affine values preserve signs of root sums, differences,
        # and w+other. For H use its exact norm and trace signs.
        roots={(i,j):100+i*a+j*b for i,j in E.H.CELLS}
        roots,rho,_=transport(roots,[1]*8,flips,0,1)
        vals=E.H.gen_values(roots,rho)
        groups=list(E.generators(vals,roots,E.H.PROG))
        h=[]
        for x,_,y in E.H.PROG:
            dx=1 if roots[x]>roots[y] else -1
            h.extend(((1,0),(1,0)) if roots[x]>0 else ((0,dx),(0,-dx)))
            h.extend(((1,0),(1,0)) if roots[y]>0 else ((0,-dx),(0,dx)))
        groups[2]=groups[2][:-len(h)]+h
        yield E.MAIN.combine(groups,0,1),(a,b)


def local_rows(n2,n3,sign_count,seed,quartic=False):
    rng=random.Random(seed)
    if quartic:
        from quartic_run import SHIFT, board_row
    else:
        board_row=E.board_row
    seen={t:{p:{} for p in (2,3,0)} for t in E.TYPES}
    for roots,rho,tbits,info,k in E.H.dyadic_boards(n2,rng):
        t="".join(map(str,tbits))
        k=min(k,k+9-max(val_unit(x,2)[0] for x in rho))
        for _ in range(sign_count):
            signed=[x if rng.getrandbits(1) else -x for x in rho]
            try:
                r,s,k1=transport(roots,signed,FLIPS[t],2,k)
                row=board_row(r,s,2,k1)
            except PrecisionError:
                continue
            seen[t][2].setdefault(row,(info,tuple(x>0 for x in signed)))
    triadic={}
    for roots,rho,info,k in E.H.triadic_boards(n3,rng,(0,)*8):
        k=min(k,k+8-max(val_unit(x,3)[0] for x in rho))
        for _ in range(sign_count):
            signed=[x if rng.getrandbits(1) else -x for x in rho]
            try:
                row=board_row(roots,signed,3,k)
            except PrecisionError:
                continue
            triadic.setdefault(row,(info,tuple(x>0 for x in signed)))
    for t,places in seen.items():
        places[3]=triadic
        for row,info in real_rows(FLIPS[t]):
            places[0][(0,row<<SHIFT) if quartic else row]=info
        print(t,"local rows",tuple(len(a) for a in places.values()),flush=True)
    return seen


if __name__=="__main__":
    n2,n3,signs,seed=map(int,sys.argv[1:5])
    quartic="--quartic" in sys.argv[5:]
    seen=local_rows(n2,n3,signs,seed,quartic)
    for t,places in seen.items():
        if quartic:
            with gzip.open(f"{t}-quartic-transport.pkl.gz","wb",compresslevel=1) as fh:
                pickle.dump(places,fh)
            continue
        with gzip.open(f"{t}-transport.pkl.gz","wb",compresslevel=1) as fh:
            pickle.dump({"type":t,"basis_type":"00000000","locals":places,
                         "n2":n2,"n3":n3,"signs":signs,"seed":seed},fh)
