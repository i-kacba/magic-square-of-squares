import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from math import gcd, isqrt
import json


BOUND = 2**18
RESERVED = (161,240,289)


@dataclass(frozen=True)
class Offset:
    value: Fraction
    h: int
    r: int
    s: int
    a: int
    b: int
    two_exp: int
    support: tuple
    odd_support: tuple


def least_factors(bound):
    least = list(range(bound+1))
    for p in range(2,isqrt(bound)+1):
        if least[p] == p:
            for v in range(p*p,bound+1,p):
                if least[v] == v:
                    least[v] = p
    return least


def factor(v, least):
    out = Counter()
    while v > 1:
        p = least[v]
        out[p] += 1
        v //= p
    return out


def offsets(bound, least):
    out = []
    cache = {v:factor(v,least) for v in range(1,2*isqrt(bound)+1)}
    for r in range(2,isqrt(bound-1)+1):
        for s in range(1+(r%2),min(r-1,isqrt(bound-r*r))+1,2):
            if gcd(r,s) != 1:
                continue
            h = r*r+s*s
            a,b = r*r-s*s,2*r*s
            f = cache[r]+cache[s]+cache[r-s]+cache[r+s]
            f[2] += 2
            z = Fraction(2*a*b,h*h)
            assert z.denominator == h*h
            support = tuple(p for p in f if p != 2)
            odd = tuple(p for p in support if f[p]%2)
            out.append(Offset(z,h,r,s,a,b,f[2],support,odd))
    out.sort(key=lambda t:t.value)
    assert all(x.value<y.value for x,y in zip(out,out[1:]))
    return out


def sqrt_int(n):
    r = isqrt(n)
    return r if r*r == n else None


def board_input(u, z, a, b, H):
    c,d,K = z.value.numerator,abs(z.a*z.a-z.b*z.b),z.h*z.h
    e = isqrt(H)*z.h
    C = e*e
    A,B = a*c,b*d
    R,S = sqrt_int((H+a)//2),sqrt_int((H-a)//2)
    t,w = max(z.a,z.b),min(z.a,z.b)
    assert R is not None and S is not None and 2*R*S == b
    assert R*R+S*S == H and t*t+w*w == K
    assert a*a+b*b == H*H and c*c+d*d == K*K
    assert a%2 == d%2 == 1 and b%2 == c%2 == 0
    assert gcd(a,b) == gcd(c,d) == 1 and gcd(C,gcd(A,B)) == 1
    assert A*u.value.denominator == C*u.value.numerator and e%u.h == 0
    p,q = R*t-S*w,R*w+S*t
    r,s = R*t+S*w,S*t-R*w
    assert A+B == 2*p*q and A-B == -2*r*s
    assert p*p+q*q == r*r+s*s == C
    grid = ((C+A,C-A-B,C+B),(C+B-A,C,C+A-B),(C-B,C+A+B,C-A))
    labels = [[sqrt_int(v) for v in row] for row in grid]
    assert labels[0][0] == (u.a+u.b)*(e//u.h) and labels[2][2] == abs(u.a-u.b)*(e//u.h)
    assert labels[0][1] == abs(p-q) and labels[2][1] == abs(p+q)
    assert labels[1][0] == abs(r+s) and labels[1][2] == abs(r-s) and labels[1][1] == e
    lines = list(grid)+list(zip(*grid))
    lines += [[grid[i][i] for i in range(3)],[grid[i][2-i] for i in range(3)]]
    assert [sum(q) for q in lines] == [3*C]*8
    assert all(v>0 for row in grid for v in row) and len({v for row in grid for v in row}) == 9
    return {'u':str(u.value),'z':str(z.value),'v':str(Fraction(B,C)),
            'hyp_inputs':(u.h,z.h),'euclid_inputs':((u.r,u.s),(z.r,z.s)),
            'first':(a,b,H),'second':(c,d,K),'root':e,'offsets':(A,B),
            'gaussian':((R,S),(t,w)),'grid':grid,'roots':labels,'sum':3*C}


def search(lo,hi,bound):
    least = least_factors(bound)
    data = offsets(bound,least)
    by_exp, by_prime = defaultdict(set),defaultdict(set)
    for i,u in enumerate(data):
        by_exp[u.two_exp].add(i)
        for p in u.support:
            by_prime[u.two_exp,p].add(i)
    counts = Counter()
    hist = Counter()
    best = None
    rank = None
    for j,z in enumerate(data):
        if not lo <= z.h <= hi:
            continue
        counts['z_offsets'] += 1
        if z.value == Fraction(240,289):
            counts['reserved_z'] += 1
            continue
        counts['ordered_u_lt_z'] += j
        if z.odd_support:
            buckets = sorted((by_prime[z.two_exp,p] for p in z.odd_support),key=len)
            possible = buckets[0].intersection(*buckets[1:])
        else:
            possible = by_exp[z.two_exp]
        B,K = z.value.numerator,z.value.denominator
        for i in possible:
            if i>=j:
                continue
            counts['indexed_pairs'] += 1
            u = data[i]
            A,U = u.value.numerator,u.value.denominator
            a,H = A*K,B*U
            g = gcd(a,H)
            a,H = a//g,H//g
            h = isqrt(H)
            if h*h != H or not a%2:
                continue
            counts['square_denominator'] += 1
            b = sqrt_int(H*H-a*a)
            if not b or b%2:
                continue
            counts['circle_lifts'] += 1
            if (a,b,H) == RESERVED:
                counts['reserved_first'] += 1
                continue
            common = factor(gcd(h,z.h),least)
            if any(p%8 != 1 for p in common):
                counts['common_prime_reject'] += 1
                continue
            d = abs(z.a*z.a-z.b*z.b)
            C = H*K
            p,q = a*B,b*d
            if p+q >= C or p in (q,2*q) or q == 2*p:
                counts['degenerate'] += 1
                continue
            counts['nondegenerate'] += 1
            score = 7+sum(sqrt_int(x) is not None for x in (C+q,C-q))
            hist[score] += 1
            r = (-score,h*z.h,u.value,z.value)
            if rank is None or r<rank:
                rank,best = r,board_input(u,z,a,b,H)
            if score == 9:
                print('WITNESS',json.dumps(best),flush=True)
                return
    assert counts['circle_lifts'] == sum(counts[k] for k in ('reserved_first','common_prime_reject','degenerate','nondegenerate'))
    assert sum(hist.values()) == counts['nondegenerate']
    print('RESULT',json.dumps({'bound':bound,'z_min':lo,'z_max':hi,'offsets':len(data),
                              'counts':counts,'scores':hist,'best':best}),flush=True)


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('lo',type=int)
    p.add_argument('hi',type=int)
    p.add_argument('--bound',type=int,default=BOUND)
    args = p.parse_args()
    assert 5 <= args.lo <= args.hi <= args.bound
    search(args.lo,args.hi,args.bound)
