"""Recover a single prime which is balanced only in one corner."""

from collections import Counter
from itertools import combinations
from math import gcd, isqrt, prod
import sys

from extreme_prime_recovery import SIGNS, cross, exact_root, families, generators
from search import mul, split_prime, squared_representations


LINES = ((0,1,2),(3,4,5),(6,7,8),(0,3,6),(1,4,7),(2,5,8),(0,4,8),(2,4,6))


def block_words(block):
    m = prod(p**k for p,k in block)
    words = sorted(set(squared_representations(tuple((p,split_prime(p),k) for p,k in block))))
    assert len(words) == prod(2*k+1 for _,k in block)
    assert len({(abs(x),abs(y)) for x,y in words})*2-1 == len(words)
    assert all(x%2 and y%4==0 and x*x+y*y==m**4 for x,y in words)
    return m, words


def board_from_corner(center, a, b):
    return (center+a,center-a-b,center+b,center-a+b,center,center+a-b,
            center-b,center+a+b,center-a)


def inspect_layout(m,q,offsets,exceptional,counts):
    a,b,c,d = offsets
    assert a+b == c and a-b == d
    if len({0,*map(abs,offsets)}) != 5:
        counts['collisions'] += 1
        return
    if any(gcd(p,q) != 1 for p in (b,c,d)):
        counts['nonunit_extremes'] += 1
        return
    center = (m*q)**2
    assert all(exact_root(center-p) and exact_root(center+p) for p in (b,c,d))
    if a % (q*q):
        counts['not_divisible_by_q_squared'] += 1
        return
    if a//(q*q) not in exceptional:
        counts['missing_exceptional_word'] += 1
        return
    board = board_from_corner(center,a,b)
    roots = tuple(map(exact_root,board))
    sums = tuple(sum(board[j] for j in line) for line in LINES)
    assert all(roots) and len(set(board))==9 and set(sums)=={3*center}
    print('WITNESS',m,q,'offsets',offsets,'BOARD',board,'ROOTS',roots,'SUMS',sums,flush=True)
    raise SystemExit(10)


def recover(block, report=True):
    m,words = block_words(block)
    exceptional = {y for _,y in words}
    counts = Counter()
    processed = set()
    for i,corner in enumerate(words):
        edges = words[:i]+words[i+1:]
        for left,right in combinations(edges,2):
            for s,t in SIGNS:
                # The surviving corner has coefficient 2.
                x = 2*corner[0]+s*left[0]+t*right[0]
                y = 2*corner[1]+s*left[1]+t*right[1]
                counts['signed_triples'] += 1
                g = gcd(x,y)
                if not g:
                    # Equality in the midpoint norm identity would repeat an edge.
                    assert (s*left[0],s*left[1]) == (t*right[0],t*right[1])
                    counts['zero_error_collisions'] += 1
                    continue
                x,y = x//g,y//g
                norm = x*x+y*y
                q = isqrt(isqrt(norm))
                if q**4 != norm:
                    continue
                counts['fourth_power'] += 1
                if q<=1 or gcd(q,m)>1:
                    continue
                counts['coprime_candidate'] += 1
                direction = (x,y) if x>0 else (-x,-y)
                bs = generators(direction,q)
                if not bs:
                    counts['no_generator'] += 1
                    continue
                counts['generator_match'] += 1
                b = cross(direction,corner)
                c = -s*cross(direction,left)
                d = t*cross(direction,right)
                assert c-d == 2*b and (c+d)%2==0
                a = (c+d)//2
                key = q,abs(a),abs(b)
                if key in processed:
                    counts['duplicates'] += 1
                    continue
                processed.add(key)
                print('CANDIDATE',m,q,'generators',sorted(bs),'offsets',(a,b,c,d),flush=True)
                inspect_layout(m,q,(a,b,c,d),exceptional,counts)
    if report:
        print('BLOCK',block,'m',m,'words',len(words),dict(counts),flush=True)
    return counts


def control():
    m, words = block_words(((5,1),(13,1),(17,1)))
    q, b = 37, split_prime(37)
    direction = mul(mul(b,b),mul(b,b))
    center = (m*q)**2
    column = (m*m,0)
    regular = cross(direction,column)
    assert b in generators(direction,q) and gcd(regular,q)==1
    d0 = next(y for _,y in words if y > 0)
    exceptional = q*q*d0
    assert gcd(exceptional,q*q)==q*q
    roots = tuple(map(exact_root,(center-exceptional,center+exceptional)))
    assert all(roots)
    # A balanced zero is recovered from opposite edges. It gives repeated cells.
    counts = Counter()
    inspect_layout(m,q,(0,regular,regular,-regular),{y for _,y in words},counts)
    assert counts=={'collisions':1}
    print('CONTROL',m,q,'b',b,'center',center,'regular',regular,
          'balanced_offset',exceptional,'balanced_roots',roots,'zero_corner',dict(counts),flush=True)


if __name__ == '__main__':
    batch = sys.argv[1]
    if batch=='control':
        control()
        raise SystemExit(0)
    if batch=='representative':
        blocks = [((5,1),(13,1),(17,1))]
    else:
        blocks = families(batch)
        if batch=='powers':
            blocks = [block for block in blocks if prod(p**k for p,k in block)>10**15]
    counts = Counter()
    for block in blocks:
        counts.update(recover(block))
    heights = [prod(p**k for p,k in block) for block in blocks]
    print('TOTAL',batch,'blocks',len(blocks),'m_range',(min(heights),max(heights)),
          'm_above_10^15',sum(m>10**15 for m in heights),dict(counts),flush=True)
