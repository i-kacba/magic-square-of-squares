"""Verify the proved restrictions, factor the sieve survivors, and check the field control."""
from collections import Counter
from functools import lru_cache
from math import gcd, isqrt, prod
from pathlib import Path
import subprocess
import sys
from catalogue import CELLS, root
from mine import APS, MAGIC, data
from zero_patterns import possible


def chi(n):
    assert gcd(n,6)==1
    return 1 if n%12 in (1,11) else -1


def ap_checks():
    count=Counter()
    for mask_shape,rows in data().items():
        for m,a,b,mask in rows:
            entries=dict(zip('ABCDEFGHI',[m+x*a+y*b for x,y in CELLS]))
            assert min(entries.values())>0 and len(set(entries.values()))==9
            assert all(sum(entries[c] for c in L)==3*m for L in MAGIC)
            roots={c:root(w) for c,w in entries.items()}
            assert mask==sum(1<<j for j,v in enumerate(roots.values()) if v)
            for L in APS:
                x,w,z=(roots[c] for c in L)
                if min(x,w,z)==0:
                    continue
                count['AP instances']+=1
                g=gcd(x,z)
                assert w%g==0
                x,w,z=x//g,w//g,z//g
                assert x*x+z*z==2*w*w and gcd(x,w,z)==1
                assert x%8 in (1,7) and z%8 in (1,7) and w%4==1
                assert (x*w*z)%12 in (1,11)
                d=abs(x*x-w*w)
                assert d%8==0 and w*w%16==(1+d)%16
                for p in (5,13,17,29,37,41,73,97,113):
                    if w%p:
                        continue
                    for k in (2,4,8):
                        if (p-1)%(2*k)==0:
                            ratio=x*pow(z,-1,p)%p
                            assert pow(ratio,(p-1)//k,p)==(-1)**((p-1)//(2*k))%p
                            count[f'order-{k} AP checks']+=1
            for L in MAGIC:
                e=root(m)
                x,y,z=(roots[c] for c in L)
                if min(e,x,y,z)==0 or gcd(e,6)!=1:
                    continue
                assert chi(x*y*z)==(1 if e%4==1 else -1)*(1 if gcd(x,y,z)%3==1 else -1)
                count['sphere instances']+=1
            table=profiles(mask)
            for p in (5,7,11,13,17,19,23,29,31,37,41,47,53,73,97):
                Z=sum(1<<j for j,v in enumerate(entries.values()) if v%p==0)
                if (Z&mask).bit_count()>=2:
                    assert p%24 in table[Z],(m,a,b,mask,p,Z)
                    count['prime profile instances']+=1
    print(dict(count))


profiles=lru_cache(None)(possible)


def factor_many(values):
    result={}
    values=sorted(set(values))
    for i in range(0,len(values),256):
        args=[str(n) for n in values[i:i+256]]
        text=subprocess.run(['factor',*args],check=True,text=True,capture_output=True).stdout
        for L in text.splitlines():
            v,parts=L.split(':')
            pieces=[int(p) for p in parts.split()]
            assert prod(pieces)==int(v)
            result[int(v)]=set(pieces)
    return result


def layout(e,h,k):
    a,b=(h+k)//2,(h-k)//2
    return tuple(e*e+i*a+j*b for i,j in CELLS)


def survivor_factors(log):
    records=[]
    to_factor=set()
    for L in log.read_text().splitlines():
        if not L.startswith('SURV '):
            continue
        e,h,k=map(int,L.split()[1:4])
        board=layout(e,h,k)
        sides={c:root(v) for c,v in zip('ABCDEFGHI',board) if c in 'BDFH'}
        assert min(sides.values())>0
        corner_data=[]
        for L in APS[4:]:
            x,w,z=L
            n=board[ord(w)-65]
            g=gcd(sides[x],sides[z]);d=gcd(e*e,n)
            assert d==isqrt(d)**2 and n%(g*g)==0
            corner_data.append((w,n,n//(g*g),n//d))
            to_factor.update((n,n//(g*g),n//d))
        records.append(((e,h,k),board,corner_data))
    factors=factor_many(to_factor)
    Z0=profiles(511)
    count=Counter()
    for (e,h,k),board,corner_data in records:
        outer=[];diag=[];bad_profile=[]
        count['checked']+=1
        for c,n,s,t in corner_data:
            outer.extend((c,p) for p in factors[s] if p%4!=1)
            diag.extend((c,p) for p in factors[t] if p%8 not in (1,7))
            for p in factors[n]:
                if p<5:
                    continue
                zeros=sum(1<<j for j,v in enumerate(board) if v%p==0)
                if zeros.bit_count()>=2 and p%24 not in Z0[zeros]:
                    bad_profile.append((c,p))
        count['outer_support_pass']+=not outer
        count['center_diagonal_support_pass']+=not diag
        count['prime_profile_pass']+=not bad_profile
        count['combined_support_pass']+=not (outer or diag or bad_profile)
        if (e,h,k)==(4935457,19047448626720,818607597360) or not diag and not outer:
            print('record',e,h,k,'outer',outer,'diagonal',diag,'profile',bad_profile)
    print(dict(count))


def control():
    board=(529,17,729,625,425,225,121,833,321)
    assert all(sum(board[ord(c)-65] for c in L)==1275 for L in MAGIC)
    assert all(board[ord(L[0])-65]+board[ord(L[2])-65]==2*board[ord(L[1])-65] for L in APS)
    # Finite residue field at one prime over 5, with r^2=17=2 and t=1.
    def square(x):
        a,b=x
        return (a*a+2*b*b)%5,2*a*b%5
    residues=((23,0),(0,1),(27,0),(25,0),(0,5),(15,0),(11,0),(0,7),(1,0))
    assert [square(r) for r in residues]==[(n%5,0) for n in board]
    zeros=sum(1<<j for j,r in enumerate(residues) if square(r)==(0,0))
    assert zeros==sum(1<<(ord(c)-65) for c in 'DEF') and 5 not in profiles(511)[zeros]
    print('K control has common line sum 1275; its reduction over 5 has zero profile DEF in F_25.')


if __name__=='__main__':
    ap_checks()
    survivor_factors(Path(sys.argv[1]))
    control()
