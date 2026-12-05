"""Recover a single all-extreme prime from the complementary block."""

from collections import Counter
from itertools import combinations, product
from math import gcd, isqrt, prod
import sys

from search import mul, split_prime, squared_representations


SIGNS = tuple(product((-1, 1), repeat=2))


def primes_between(low, high):
    return [p for p in range(low + (1 - low) % 4, high, 4)
            if p > 2 and all(p % d for d in range(3, isqrt(p) + 1, 2))]


def families(batch):
    if batch == 'small':
        return [tuple((p, 1) for p in ps) for ps in combinations(primes_between(5, 62), 3)]
    large = primes_between(1_000_000, 1_000_200)
    if batch == 'large':
        return [tuple((p, 1) for p in ps) for ps in combinations(large, 3)]
    if batch == 'powers':
        return [tuple((p, k) for p, k in zip(ps, ks))
                for ps in ((5, 13, 17), tuple(large[:3]))
                for ks in ((2, 1, 1), (1, 2, 1), (1, 1, 2), (2, 2, 1), (3, 1, 1))]
    if batch == 'four':
        support = (5, 13, 17, 29, *large[:2])
        return [tuple((p, 1) for p in ps) for ps in combinations(support, 4)]
    raise ValueError(batch)


def gaussian_square_roots(z, norm):
    """Return all r with r²=z, when norm(r)=norm."""
    x, y = z
    if norm < abs(x) or (norm - x) % 2:
        return ()
    u2, v2 = (norm + x) // 2, (norm - x) // 2
    u, v = isqrt(u2), isqrt(v2)
    if u*u != u2 or v*v != v2:
        return ()
    return tuple(sorted({(s*u, t*v) for s,t in SIGNS if 2*s*t*u*v == y}))


def generators(direction, q):
    x, y = direction
    return {b for sign in (-1, 1)
            for root in gaussian_square_roots((sign*x, sign*y),q*q)
            for b in gaussian_square_roots(root,q)}


def cross(a, b):
    return a[0]*b[1]-a[1]*b[0]


def exact_root(n):
    if n <= 0:
        return None
    r = isqrt(n)
    return r if r*r == n else None


def fourth_vectors(direction, q, center, offset):
    """Solve the prescribed projection and fixed norm for the missing word."""
    dot = exact_root(center**2 - offset**2)
    if dot is None:
        return set()
    x, y = direction
    norm = q**4
    assert x*x+y*y == norm
    result = set()
    for s,t in SIGNS:
        re = s*dot*x-t*offset*y
        im = s*dot*y+t*offset*x
        if re % norm == im % norm == 0:
            result.add((re//norm,im//norm))
    return result


def control():
    m, q = 1105, 37
    b = split_prime(q)
    direction = mul(mul(b,b),mul(b,b))
    assert b in generators(direction,q)
    word = (m*m,0)
    d = abs(cross(direction,word))
    center = (m*q)**2
    pair = tuple(map(exact_root,(center-d,center+d)))
    assert all(pair)
    inverse = fourth_vectors(direction,q,center,d)
    assert word in inverse
    assert all(abs(cross(direction,v))==d and v[0]**2+v[1]**2==m**4 for v in inverse)
    print('CONTROL',m,q,'b',b,'direction',direction,'center',center,'offset',d,
          'pair_roots',pair,'inverse',sorted(inverse),
          'zero_corner_collision',(0,d,d,d),flush=True)


def finish(m, q, ab, c, direction, words, counts):
    x, y = ab
    center = (m*q)**2
    difference = y-x
    signed_pair = (center-difference,center+difference)
    roots = tuple(map(exact_root,signed_pair))
    for offset in (x,y,c):
        assert exact_root(center-offset) and exact_root(center+offset)
    vectors = fourth_vectors(direction,q,center,difference)
    fourth_words = sorted(vectors.intersection(words))
    if fourth_words:
        assert all(roots) and gcd(difference,q) == 1
        counts['fourth_extreme'] += 1
    collision = difference == x
    if collision:
        counts['difference_collision'] += 1
    print('HOURGLASS',m,q,'offsets',(x,y,c,difference),'center_root',m*q,
          'fourth_cells',signed_pair,'fourth_roots',roots,
          'fourth_words',fourth_words,'collision',collision,flush=True)
    if not all(roots) or collision:
        return
    a,b = x,y
    board = (center+a,center-a-b,center+b,center-a+b,center,center+a-b,
             center-b,center+a+b,center-a)
    lines = ((0,1,2),(3,4,5),(6,7,8),(0,3,6),(1,4,7),(2,5,8),(0,4,8),(2,4,6))
    sums = tuple(sum(board[j] for j in line) for line in lines)
    assert len(set(board)) == 9 and all(map(exact_root,board)) and set(sums)=={3*center}
    print('WITNESS',board,'ROOTS',tuple(map(exact_root,board)),'SUMS',sums,flush=True)
    raise SystemExit(10)


def recover(block, report=True):
    m = prod(p**k for p,k in block)
    words = sorted(set(squared_representations(tuple((p,split_prime(p),k) for p,k in block))))
    assert len(words)==prod(2*k+1 for _,k in block)
    assert len({(abs(x),abs(y)) for x,y in words})*2-1 == len(words)
    assert all(x%2 and y%4==0 and x*x+y*y==m**4 for x,y in words)
    counts = Counter()
    processed = set()
    for w0,w1,w2 in combinations(words,3):
        for s,t in SIGNS:
            x = w0[0]+s*w1[0]+t*w2[0]
            y = w0[1]+s*w1[1]+t*w2[1]
            assert x % 2
            g = gcd(x,y)
            x,y = x//g,y//g
            N = x*x+y*y
            q = isqrt(isqrt(N))
            counts['signed_triples'] += 1
            if q**4 != N:
                continue
            counts['fourth_power'] += 1
            if q<=1 or gcd(q,m)>1:
                continue
            counts['coprime_candidate'] += 1
            if x < 0:
                x,y = -x,-y
            direction = (x,y)
            if not generators(direction,q):
                counts['no_generator'] += 1
                continue
            counts['generator_match'] += 1
            offsets = sorted(abs(cross(direction,w)) for w in (w0,w1,w2))
            a,b,c = offsets
            if not 0<a<b<c:
                counts['zero_projection_or_repeat'] += 1
                continue
            assert a+b==c
            key = q,a,b
            if key in processed:
                counts['repeated_hourglass'] += 1
                continue
            processed.add(key)
            counts['hourglass'] += 1
            finish(m,q,(a,b),c,direction,words,counts)
    if report:
        print('BLOCK',block,'m',m,'words',len(words),dict(counts),flush=True)
    return counts


if __name__ == '__main__':
    batch = sys.argv[1]
    if batch == 'control':
        control()
        raise SystemExit(0)
    blocks = families(batch)
    total = Counter()
    for block in blocks:
        total.update(recover(block))
    values = [prod(p**k for p,k in block) for block in blocks]
    print('TOTAL',batch,'blocks',len(blocks),'m_range',(min(values),max(values)),
          'm_above_10^15',sum(m>10**15 for m in values),dict(total),flush=True)
