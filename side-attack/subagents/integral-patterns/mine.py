"""Survey of integral invariants, with a randomized finite-population holdout."""
from collections import Counter, defaultdict
import csv
from ctypes import CDLL, POINTER, Structure, c_char_p, c_int, c_ulong
from itertools import combinations
from math import ceil, gcd, isqrt, log
from random import Random
import numpy as np
from catalogue import CELLS, ROOT, SYMMETRIES, root

MODULI = sorted({4,5,7,8,12,16,24,48,72,*(2**k for k in range(2,9)),*(3**k for k in range(1,6))})
MAGIC = 'ABC DEF GHI ADG BEH CFI AEI CEG'.split()
APS = 'DEF BEH AEI CEG FAH DCH BGF BID'.split()
CHAR_PRIMES = (5,13,17,41,97)


class Mpz(Structure):
    _fields_ = [('alloc', c_int), ('size', c_int), ('limbs', POINTER(c_ulong))]


def gmp_function(name, signature, result):
    f=getattr(CDLL('libgmp.so.10'),'__gmpz_'+name)
    f.argtypes=signature
    f.restype=result
    return f


init = gmp_function('init2', [POINTER(Mpz),c_ulong],None)
clear = gmp_function('clear',[POINTER(Mpz)],None)
load = gmp_function('set_str', [POINTER(Mpz),c_char_p,c_int],c_int)
kronecker = gmp_function('jacobi', [POINTER(Mpz),POINTER(Mpz)],c_int)
assertions = [(3,2,-1),(7,2,1),(2,-3,-1),(3,0,0),(-1,-1,-1)]
for a,b,expected in assertions:
    x,y=Mpz(),Mpz()
    init(x,64);init(y,64)
    load(x,str(a).encode(),10);load(y,str(b).encode(),10)
    assert kronecker(x,y)==expected
    clear(x);clear(y)


def valuation(n,p):
    if n==0:
        return 2
    count=0
    while n%p==0:
        n//=p
        count+=1
    return count%2


def powers(p,k):
    # Fix the least residue of exact order k as generator of the target group.
    a=next(j for j in range(2,p) if pow(j,k//2,p)==p-1 and pow(j,k,p)==1)
    logs={pow(a,j,p):j for j in range(k)}
    return [k]+[logs[pow(t,(p-1)//k,p)] for t in range(1,p)]


POWER = {(p,k):powers(p,k) for p in CHAR_PRIMES for k in (4,8) if (p-1)%k==0}


def forms(m,a,b,mask,shape):
    perm=next(g for g in SYMMETRIES if ''.join(str(mask>>j&1) for j in g)==shape)
    coords=[CELLS[j] for j in perm]
    a,b=(coords[j][0]*a+coords[j][1]*b for j in (0,2))
    roots={c:root(m+i*a+j*b) for c,(i,j) in zip('ABCDEFGHI',CELLS) if shape[ord(c)-65]=='1'}
    signs = {c:r if r // (r & -r) % 4==1 else -r for c,r in roots.items()}
    result={'m':m,'a':a,'b':b,'a+b':a+b,'a-b':a-b,'2a+b':2*a+b,'2a-b':2*a-b,
            'a+2b':a+2*b,'a-2b':a-2*b}
    result.update(roots)
    result.update({f'signed({c})':r for c,r in signs.items()})
    for c,d in combinations(roots,2):
        x,y=signs[c],signs[d]
        result[f'{c}+{d}']=x+y
        result[f'{c}-{d}']=x-y
    for L in sorted(set(APS+MAGIC)):
        if all(c in roots for c in L):
            v=gcd(*(roots[c] for c in L))
            result[f'gcd({L})']=v
            if L in APS:
                x,w,z=(roots[c]//v for c in L)
                result[f'APprod({L})']=x*w*z
            if L in MAGIC and 'E' in roots:
                x,y,z=(roots[c] for c in L)
                result[f'sphere-prod({L})']=x*y*z*roots['E']
    return result


def matrix(rows,shape):
    first=forms(*rows[0],shape)
    quantities=list(first)
    # Both orientations, including even and negative denominators. A basic
    # representative from each class is sufficient since the scan also tests
    # class relations on signed sum and difference forms.
    pairs=[(i,j) for i in range(len(quantities)) for j in range(len(quantities)) if i!=j]
    names=[f'{t} mod {m}' for t in quantities for m in MODULI]
    names+= [f'v{p}({t}) parity' for t in quantities for p in (2,3,5,7,17)]
    names+= [f'sign({t})' for t in quantities]
    names+= [f'power{k}({t}/{p})' for t in quantities for p,k in POWER]
    names+= [f'K({quantities[i]},{quantities[j]})' for i,j in pairs]
    result=np.empty((len(rows),len(names)),dtype=np.uint8)
    ints=[Mpz() for _ in quantities]
    for x in ints:
        init(x,64)
    for r,row in enumerate(rows):
        vs=list(forms(*row,shape).values())
        vals=[x%m for x in vs for m in MODULI]
        vals.extend(valuation(x,p) for x in vs for p in (2,3,5,7,17))
        vals.extend((x>0)-(x<0)+1 for x in vs)
        vals.extend(P[x%p] for x in vs for (p,_),P in POWER.items())
        for x,v in zip(ints,vs):
            load(x,str(v).encode(),10)
        vals.extend(kronecker(ints[i],ints[j])+1 for i,j in pairs)
        result[r]=vals
    for x in ints:
        clear(x)
    return names,result


def no_miss(population, sample):
    # Exact hypergeometric probability, under a predeclared 5% or larger
    # failure rate on the finite held-back population.
    bad=ceil(population/20)
    if sample>population-bad:
        return 0
    return np.exp(sum(log((population-bad-i)/(population-i)) for i in range(sample)))


def data():
    cohorts=defaultdict(list)
    with (ROOT/'grids.tsv').open() as f:
        for c in csv.DictReader(f,delimiter='\t'):
            cohorts[c['shape']].append(tuple(int(c[t]) for t in ('m','a','b','mask')))
    return cohorts


def main():
    selected=[]
    rng=Random(708103)
    totals=Counter()
    descriptive=[]
    for shape,rows in sorted(data().items()):
        names,L=matrix(rows,shape)
        totals['raw_features']+=len(names)
        if len(rows)<12:
            print('descriptive only',shape,len(rows),'features',len(names))
            descriptive.extend((shape,name,','.join(f'{v}:{n}' for v,n in sorted(Counter(L[:,j]).items())))
                               for j,name in enumerate(names))
            continue
        n=len(rows)
        mid=n//3
        hold=sorted(rng.sample(range(mid,n),min(512,(n-mid)*3//4)))
        discovery=L[:mid]
        validation=L[hold]
        certified=[]
        for j in np.flatnonzero(np.all(discovery==discovery[0],axis=0)):
            s=f'{names[j]} = {discovery[0,j]}'
            certified.append((s,validation[:,j]==discovery[0,j],L[:,j]==discovery[0,j]))
        # Correlate binary character/valuation columns, with each column
        # compared to one representative of an equal/complement class.
        classes={}
        begin=next(j for j,t in enumerate(names) if t.startswith('v2('))
        for j in range(begin,len(names)):
            mn,mx=discovery[:,j].min(),discovery[:,j].max()
            if mn==mx or len(np.unique(discovery[:,j]))!=2:
                continue
            code=discovery[:,j] == mn
            if min(np.count_nonzero(code),np.count_nonzero(~code))<3:
                continue
            flipped=not code[0]
            key=bytes(~code if flipped else code)
            if key not in classes:
                classes[key]=(j,mn,mx,flipped)
                continue
            q,qn,qx,qflip=classes[key]
            # Unseen values count as failures in both columns.
            parity=flipped!=qflip
            def check(z):
                x,y=z[:,j],z[:,q]
                return ((x==mn)|(x==mx)) & ((y==qn)|(y==qx)) & (((x==mn)!=(y==qn))==parity)
            s=f'[{names[j]}={mn}] XOR [{names[q]}={qn}] = {int(parity)}'
            certified.append((s,check(validation),check(L)))
        p=no_miss(n-mid,len(hold))
        for label,valid,full in certified:
            selected.append((shape,label,int(np.count_nonzero(~valid)),int(np.count_nonzero(~full)),p,n))
        print(shape,'n',n,'features',len(names),'preselected',len(certified),'holdout',len(hold),
              'held',sum(np.all(valid) for _,valid,_ in certified),'finite-census-p',p)
    with (ROOT/'screen.tsv').open('w') as f:
        print('shape','feature (Kronecker encoded -1/0/+1 as 0/1/2)','holdout_failures','census_failures',
              'adjusted_p_upper_bound','population','status',sep='\t',file=f)
        for shape,label,miss,all_miss,p,n in selected:
            corrected=min(1.,p*len(selected)) if miss==0 else 1.
            status='[computed-conjecture]' if corrected<=.05 and all_miss==0 else ''
            print(shape,label,miss,all_miss,corrected,n,status,sep='\t',file=f)
            totals['bonferroni_5pc']+=corrected<=.05
            totals['bonferroni_and_no_census_exceptions']+=(corrected<=.05 and all_miss==0)
    with (ROOT/'descriptive.tsv').open('w') as f:
        print('shape','feature','value:count',sep='\t',file=f)
        for row in descriptive:
            print(*row,sep='\t',file=f)
    print(dict(totals),'post-discovery_tests',len(selected))


if __name__=='__main__':
    main()
