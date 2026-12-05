"""Combine quadratic coordinates with all Gaussian quartic pairs for type 0."""
import argparse
import gzip
from pathlib import Path
import pickle
import random
import time

import experiment as E
from fields import PrecisionError, val_unit
import quartic as K

SHIFT=(E.H.NGEN+2+2*len(E.H.PROG))**2


def board_row(roots,rho,p,k,pr=None):
    vals=E.H.gen_values(roots,rho)
    groups=E.generators(vals,roots,E.H.PROG)
    square=E.MAIN.combine(groups,p,k,pr)
    lo,hi=K.symbol_row(groups[1],p,k,0,pr)
    return lo,hi | (square<<SHIFT)


def make_row(pr,sr,rho,prec,rng):
    k=min(prec,prec+3-max(val_unit(r,pr.p)[0] for r in rho))
    if k<=0:
        return None
    roots=dict(zip(E.H.CELLS,sr))
    rho=[r if rng.getrandbits(1) else -r for r in rho]
    try:
        row=board_row(roots,rho,pr.p,k,pr)
    except PrecisionError:
        return None
    return row if any(row) else None


def write_basis(filename,basis,primes):
    path=Path(filename)
    temp=path.with_suffix(".tmp")
    with temp.open("wb") as fh:
        pickle.dump({"basis":[a for _,a in basis.piv.values()],"primes":primes},fh)
    temp.replace(path)


def sample(out,primes,seed,cap1,lifts2):
    E.hl4.make_row=make_row
    E.hl4.Prime=E.LiftPrime
    rng=random.Random(seed)
    W=K.Howell()
    stats={}
    start=time.monotonic()
    tbits=(0,)*8
    for j,p in enumerate(primes):
        before=len(W.piv)
        E.hl4.sample_prime(p,tbits,rng,W,stats,cap1=cap1,lifts2=lifts2)
        print(f"p={p} mod48={p%48} pivots={before}->{len(W.piv)} elapsed={time.monotonic()-start:.1f}",flush=True)
        if j==len(primes)-1 or j%5==4:
            write_basis(out,W,primes[:j+1])


def locals(out,n2,n3,signs,seed):
    rng=random.Random(seed)
    t=(0,)*8
    seen={p:{} for p in (2,3,0)}
    two=((r,s,info,k) for r,s,tb,info,k in E.H.dyadic_boards(n2,rng) if tb==t)
    for p,boards in ((2,two),(3,E.H.triadic_boards(n3,rng,t))):
        for r,s,info,k in boards:
            k=min(k,k+(9 if p==2 else 8)-max(val_unit(x,p)[0] for x in s))
            for _ in range(signs):
                rho=[x if rng.getrandbits(1) else -x for x in s]
                try:
                    row=board_row(r,rho,p,k)
                except PrecisionError:
                    continue
                seen[p].setdefault(row,(info,tuple(x>0 for x in rho)))
    for row,info in E.real_rows():
        seen[0].setdefault((0,row<<SHIFT),info)
    print("quartic local rows",tuple(len(a) for a in seen.values()),flush=True)
    with open(out,"wb") as fh:
        pickle.dump(seen,fh)


def test(lfile,files):
    W=K.Howell()
    primes=set()
    for f in files:
        with open(f,"rb") as fh:
            data=pickle.load(fh)
        for row in data["basis"]:
            W.add(row)
        primes.update(data["primes"])
    opener = gzip.open if str(lfile).endswith(".gz") else open
    with opener(lfile,"rb") as fh:
        rows=pickle.load(fh)
    sets={}
    for p,originals in rows.items():
        dest={}
        for row,info in originals.items():
            dest.setdefault(W.nf(row),info)
        sets[p]=dest
    a2,a3,ai=(sets[p] for p in (2,3,0))
    hits=0
    example=None
    for b in a3:
        for c in ai:
            key=K.add(b,c)
            target=W.nf(K.mul(3,key))
            if target in a2:
                hits+=1
                if example is None:
                    example=(a2[target],a3[b],ai[c])
    t=Path(lfile).name.split("-")[0]
    if t not in E.TYPES:
        t="00000000"
    print("quartic",t,len(primes),"primes, max",max(primes),"mod48",sorted({p%48 for p in primes}),
          "W type",W.rank(),"local sets",(len(a2),len(a3),len(ai)),"zero-sum triples",hits,
          "COMPATIBLE" if hits else "NO SAMPLED TRIPLE")
    if example:
        print("  (2,3,real) example",example)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    sp=parser.add_subparsers(dest="cmd",required=True)
    for cmd in ("sample","locals","test"):
        sub=sp.add_parser(cmd)
        sub.add_argument("file")
        if cmd=="sample":
            sub.add_argument("primes",type=int,nargs="+")
            sub.add_argument("--seed",type=int,default=144)
            sub.add_argument("--cap1",type=int,default=4)
            sub.add_argument("--lifts2",type=int,default=4)
        elif cmd=="locals":
            sub.add_argument("--n2",type=int,default=120)
            sub.add_argument("--n3",type=int,default=120)
            sub.add_argument("--signs",type=int,default=3)
            sub.add_argument("--seed",type=int,default=74)
        else:
            sub.add_argument("bases",nargs="+")
    a=parser.parse_args()
    if a.cmd=="sample":
        sample(a.file,a.primes,a.seed,a.cap1,a.lifts2)
    elif a.cmd=="locals":
        locals(a.file,a.n2,a.n3,a.signs,a.seed)
    else:
        test(a.file,a.bases)
