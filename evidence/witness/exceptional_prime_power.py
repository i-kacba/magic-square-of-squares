"""Finish the exceptional-corner search with the full prime-power lift."""

import ast
from collections import Counter
from itertools import combinations
from math import comb, gcd, isqrt, prod
from pathlib import Path
import re
import sys

from exceptional_prime_recovery import LINES, block_words, board_from_corner
from extreme_prime_recovery import SIGNS, cross, exact_root, families, generators
from search import mul, powers, split_prime


OLD_BATCHES = ('small', 'large', 'powers', 'four')
OLD_CORNER_BATCHES = ('representative', 'large', 'powers', 'four')


def all_blocks():
    return {block for batch in OLD_BATCHES for block in families(batch)}


def read_blocks(paths, weight):
    seen = set()
    totals = Counter()
    for path in paths:
        for line in Path('witness', path).read_text().splitlines():
            if not line.startswith('BLOCK '):
                continue
            match = re.fullmatch(r'BLOCK (.*) m (\d+) words (\d+) (\{.*\})', line)
            assert match
            block, counts = map(ast.literal_eval, (match[1], match[4]))
            m, n = int(match[2]), int(match[3])
            assert m == prod(p**k for p,k in block) and n == prod(2*k+1 for _,k in block)
            assert counts['signed_triples'] == 4*weight*comb(n,3)
            assert not counts.get('coprime_candidate',0) and block not in seen
            seen.add(block)
            totals.update(counts)
    return seen, totals


def existing():
    all_scan, all_totals = read_blocks(
        [f'extreme_prime_recovery_{tag}.log' for tag in OLD_BATCHES], 1)
    old_corner, corner_totals = read_blocks(
        [f'exceptional_prime_recovery_{tag}.log' for tag in OLD_CORNER_BATCHES], 3)
    assert len(all_scan) == 116 and all_scan == all_blocks()
    assert len(old_corner) == 56 and old_corner <= all_scan
    print('REUSED_EDGE',len(all_scan),dict(all_totals),flush=True)
    print('REUSED_CORNER',len(old_corner),dict(corner_totals),flush=True)
    return sorted(all_scan - old_corner)


def prime_power(n):
    """Return (prime, exponent) with exact trial division."""
    for p in range(2,isqrt(n)+1):
        if n%p:
            continue
        exponent = 0
        while n%p==0:
            n //= p
            exponent += 1
        return (p,exponent) if n==1 else None
    return n,1


def recover(block):
    m,words = block_words(block)
    counts = Counter()
    checked = set()
    for i,corner in enumerate(words):
        for left,right in combinations(words[:i]+words[i+1:],2):
            for s,t in SIGNS:
                counts['signed_triples'] += 1
                x = 2*corner[0]+s*left[0]+t*right[0]
                y = 2*corner[1]+s*left[1]+t*right[1]
                g = gcd(x,y)
                if not g:
                    assert (s*left[0],s*left[1]) == (t*right[0],t*right[1])
                    counts['zero_error_collisions'] += 1
                    continue
                x,y = x//g,y//g
                norm = x*x+y*y
                Q = isqrt(isqrt(norm))
                if Q**4 != norm:
                    continue
                counts['fourth_power'] += 1
                if Q<=1 or gcd(Q,m)>1:
                    continue
                counts['coprime_candidate'] += 1
                assert Q<=2*m
                qk = prime_power(Q)
                if not qk or qk[0]%4 != 1:
                    counts['not_split_prime_power'] += 1
                    continue
                q,k = qk
                assert q**k == Q
                direction = (x,y) if x>0 else (-x,-y)
                roots = generators(direction,Q)
                if not roots:
                    counts['no_generator'] += 1
                    continue
                beta = split_prime(q)
                beta_k = powers(beta,k)[k]
                # The two conjugate orientations and Gaussian units exhaust the generators.
                u,v = beta_k
                expected = {(a*u,b*v) for a,b in SIGNS} | {(a*v,b*u) for a,b in SIGNS}
                if not roots & expected:
                    counts['no_prime_power_generator'] += 1
                    continue
                b = cross(direction,corner)
                c = -s*cross(direction,left)
                d = t*cross(direction,right)
                assert c-d == 2*b and (c+d)%2==0
                a = (c+d)//2
                key = Q,abs(a),abs(b)
                if key in checked:
                    continue
                checked.add(key)
                assert a+b==c and a-b==d
                center = (m*Q)**2
                board = board_from_corner(center,a,b)
                board_roots = tuple(map(exact_root,board))
                sums = tuple(sum(board[j] for j in line) for line in LINES)
                assert set(sums)=={3*center}
                assert all(exact_root(center-z) and exact_root(center+z) for z in (b,c,d))
                exceptional = a%q==0 and all(z%q for z in (b,c,d))
                distinct = len(set(board))==9
                counts['board_checks'] += 1
                print('CANDIDATE',m,q,k,(a,b,c,d),'roots',board_roots,
                      'sums',sums,'distinct',distinct,'exceptional',exceptional,flush=True)
                if all(board_roots) and distinct:
                    print('WITNESS',board,'ROOTS',board_roots,'SUMS',sums,flush=True)
                    raise SystemExit(10)
    assert counts['signed_triples'] == 12*comb(len(words),3)
    print('BLOCK',block,'m',m,'words',len(words),dict(counts),flush=True)
    return counts


def control():
    m,q,k = 1105,37,2
    Q = q**k
    beta = split_prime(q)
    beta_k = powers(beta,k)[k]
    direction = powers(beta,4*k)[4*k]
    assert beta_k in generators(direction,Q) and prime_power(Q)==(q,k)
    center = (m*Q)**2
    extreme = cross(direction,(m*m,0))
    # This interior column assigns the unsquared exponents (3,1).
    interior = mul((q*q,0),powers(beta,4)[4])
    exception = mul(interior,(m*m,0))[1]
    assert extreme%q and exception%(q*q)==0 and exception%(q**4)!=0
    extreme_pair = tuple(map(exact_root,(center-extreme,center+extreme)))
    interior_pair = tuple(map(exact_root,(center-exception,center+exception)))
    assert all(extreme_pair) and all(interior_pair)
    print('CONTROL',m,q,k,'center',center,'primitive_direction',direction,
          'extreme',extreme,extreme_pair,'interior',exception,interior_pair,flush=True)


if __name__ == '__main__':
    if sys.argv[1:] == ['control']:
        control()
        raise SystemExit(0)
    blocks = existing()
    assert len(blocks)==60
    totals = Counter()
    for block in blocks:
        totals.update(recover(block))
    values = [prod(p**k for p,k in block) for block in blocks]
    print('TOTAL','new_corner_blocks',len(blocks),'m_range',(min(values),max(values)),dict(totals),flush=True)
