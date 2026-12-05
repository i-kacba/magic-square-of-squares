from collections import Counter
from dataclasses import dataclass
from math import gcd, isqrt, lcm
import argparse
import json

from quartic_lattice import locally_square


S = 73
BOUND = 4096
MODULUS = 64*9*5*7
SQUARES = frozenset(i*i % MODULUS for i in range(MODULUS))


def mul(z, w):
    a,b = z
    c,d = w
    return a*c-b*d, a*d+b*c


def power(z, n):
    result = (1,0)
    while n:
        if n & 1:
            result = mul(result,z)
        z = mul(z,z)
        n //= 2
    return result


def split_prime(p):
    for a in range(1,isqrt(p)+1):
        b = isqrt(p-a*a)
        if b and a*a+b*b == p:
            return a,b
    raise ValueError(f'No Gaussian factor for {p}')


def factor_sieve(bound):
    least = list(range(bound+1))
    for p in range(2,isqrt(bound)+1):
        if least[p] == p:
            for m in range(p*p,bound+1,p):
                if least[m] == m:
                    least[m] = p
    return least


def factor(m, least):
    result = Counter()
    while m > 1:
        p = least[m]
        result[p] += 1
        m //= p
    return result


@dataclass(frozen=True, order=True)
class Triple:
    odd: int
    even: int
    r: int
    s: int


def positive_root(z):
    r,s = z
    if r*r < s*s:
        r,s = -s,r
    if r*s < 0:
        s = -s
    if r < 0:
        r,s = -r,-s
    return r,s


def triples(h_factors, h, gaussian_primes):
    products = [(1,0)]
    for j,(p,exp) in enumerate(sorted(h_factors.items())):
        r,s = gaussian_primes[p]
        choices = [power((r,s),exp)]
        if j:
            choices.append((choices[0][0],-choices[0][1]))
        products = [mul(z,w) for z in products for w in choices]
    result = set()
    for z in products:
        r,s = positive_root(z)
        a,b = r*r-s*s,2*r*s
        assert 0 < s < r and r*r+s*s == h
        assert a%2 == 1 and b%2 == 0 and gcd(a,b) == 1
        assert a*a+b*b == h*h
        result.add(Triple(a,b,r,s))
    assert len(result) == 2**(len(h_factors)-1)
    return tuple(sorted(result))


def inputs(s, bound):
    least = factor_sieve(bound)
    gp = {p:split_prime(p) for p in range(5,bound+1,4) if least[p] == p}
    gp.setdefault(s,split_prime(s))
    data = []
    for m in range(2 if s in (73,113) else 1,bound+1):
        fs = factor(m,least)
        if any(p%4 != 1 for p in fs):
            continue
        bad = 1
        for p in fs:
            if p%8 == 5:
                bad *= p
        hf = Counter({p:2*e for p,e in fs.items()})
        hf[s] += 1
        h = s*m*m
        data.append((m,h,bad,triples(hf,h,gp)))
    return data


def square_root(x):
    if x % MODULUS not in SQUARES:
        return None
    r = isqrt(x)
    return r if r*r == x else None


def available_prime_divisors(values, primes):
    """Find proven prime divisors with bounded trial division."""
    divisors, unresolved = set(), set()
    for value in values:
        for p in primes:
            if p*p > value:
                break
            if value % p == 0:
                divisors.add(p)
                while value % p == 0:
                    value //= p
        if value > 1:
            # A composite remainder here must have two factors above BOUND.
            (divisors if value <= BOUND**2 else unresolved).add(value)
    return sorted(divisors), sorted(unresolved)


def chi12(n):
    return 1 if n % 12 in (1, 11) else -1


def full_board_checks(grid, roots):
    """Test full extensions of an already checked, positive integer grid."""
    (A, B, C), (D, m, F), (G, H, I) = grid
    (ra, rb, rc), (rd, e, rf), (rg, rh, ri) = roots
    a, b = A-m, C-m
    if e is None:
        return {'skipped': 'square_center_required'}
    edges = (rb, rd, rf, rh)
    if None in edges:
        return {'skipped': 'four_square_edges_required'}
    if gcd(m, a, b) != 1:
        return {'skipped': 'primitive_grid_required'}

    corners = (
        ('A', A, ra, rf, rh, a, b),
        ('C', C, rc, rd, rh, b, a),
        ('G', G, rg, rb, rf, b, a),
        ('I', I, ri, rb, rd, a, b),
    )
    central = (gcd(rb, rh), gcd(rd, rf), gcd(m, a), gcd(m, b))
    all_aps_primitive = all(g == 1 for g in central) and all(
        gcd(x, z) == 1 for _, _, _, x, z, _, _ in corners
    )
    entries = (A, B, C, D, m, F, G, H, I)
    least = factor_sieve(BOUND)
    primes = [p for p in range(2, BOUND+1) if least[p] == p]
    divisors, unresolved = available_prime_divisors((e, *edges, A, C, G, I), primes)
    local_primes = sorted(set(divisors).union(p for p in primes if p <= 131))
    obstructions = {
        'entries_mod24': any(value % 24 != 1 for value in entries),
        'edge_contents_mod24': central[0] % 24 != central[1] % 24,
        'center_prime_support': [p for p in divisors if p % 4 != 1 and e % p == 0],
        'edge_prime_support': [
            p for p in divisors if p % 8 not in (1, 7) and any(r % p == 0 for r in edges)
        ],
    }

    for name, value, root, x, z, diagonal_step, outer_step in corners:
        diagonal = gcd(m, diagonal_step)
        if isqrt(diagonal)**2 != diagonal:
            obstructions.setdefault('diagonal_contents', []).append(name)
        normalized_corner = value // diagonal
        for p in divisors:
            if p % 8 not in (1, 7) and normalized_corner % p == 0:
                obstructions.setdefault('diagonal_prime_support', []).append((name, p))
        outer = gcd(x, z)
        quotient, remainder = divmod(value, outer**2)
        if remainder:
            obstructions.setdefault('outer_contents', []).append(name)
        else:
            if outer % 2 and quotient % 16 != (1+outer_step) % 16:
                obstructions.setdefault('outer_dyadic', []).append(name)
            for p in divisors:
                if p % 4 != 1 and quotient % p == 0:
                    obstructions.setdefault('outer_prime_support', []).append((name, p))
        if all_aps_primitive and root is not None and root % 24 != 1:
            obstructions.setdefault('primitive_corner_roots_mod24', []).append(name)
        # Local squareness of every entry implies the zero-position restriction
        # at these primes, since the four edges and center are already squares.
        bad = [p for p in local_primes if not locally_square(value, p)]
        if bad:
            obstructions.setdefault('corner_local', {})[name] = bad

    if not obstructions['entries_mod24']:
        ca, cc, cg, ci = (chi12(lcm(x, z)) for _, _, _, x, z, _, _ in corners)
        obstructions['outer_line_characters'] = (
            (ca*cc*chi12(rb), cg*ci*chi12(rh), ca*cg*chi12(rd), cc*ci*chi12(rf))
            != (1, 1, 1, 1)
        )
        for name, content, product in (('AEI', central[2], ca*ci), ('CEG', central[3], cc*cg)):
            g = isqrt(content)
            if g*g == content and product*chi12(e) != (1 if g % 3 == 1 else -1):
                obstructions.setdefault('diagonal_line_characters', []).append(name)

    if all_aps_primitive:
        obstructions['primitive_center_steps'] = e % 24 != 1 or a % 336 != 0 or b % 336 != 0
        obstructions['primitive_edge_roots_mod24'] = any(r % 24 not in (1, 23) for r in edges)
        obstructions['primitive_shared_primes'] = [
            p for p in divisors if p % 24 != 1 and sum(value % p == 0 for value in entries) >= 2
        ]

    return {'all_aps_primitive': all_aps_primitive,
            'obstructions': {key: value for key, value in obstructions.items() if value},
            'unfactored_cofactors': unresolved}


def certificate(s, m, n, first, second):
    e = s*m*n
    center = e*e
    a,b,c,d = first.odd,first.even,second.even,second.odd
    A,B = a*c,b*d
    p,q = mul((first.r,first.s),(second.r,second.s))
    R,T = mul((first.r,first.s),(second.r,-second.s))
    assert p*p+q*q == R*R+T*T == center
    assert A+B == 2*p*q and A-B == -2*R*T
    grid = ((center+A,center-A-B,center+B),
            (center+B-A,center,center+A-B),
            (center-B,center+A+B,center-A))
    roots = [[square_root(x) for x in row] for row in grid]
    assert roots[0][1] == abs(p-q) and roots[2][1] == abs(p+q)
    assert roots[1][0] == abs(R+T) and roots[1][2] == abs(R-T)
    assert roots[1][1] == e
    rows = list(grid) + list(zip(*grid))
    rows += [[grid[i][i] for i in range(3)],[grid[i][2-i] for i in range(3)]]
    assert [sum(z) for z in rows] == [3*center]*8
    assert len({x for row in grid for x in row}) == 9
    assert all(x>0 for row in grid for x in row)
    assert gcd(center,gcd(A,B)) == 1
    A2, B2 = A*A, B*B
    J = 3*center**4 - 6*(A2+B2)*center**2 - (A2-B2)**2
    return {'m':m,'n':n,'root':e,'first':(a,b,s*m*m),'second':(c,d,s*n*n),
            'gaussian':((first.r,first.s),(second.r,second.s)),
            'offsets':(A,B),'grid':grid,'roots':roots,'sum':3*center,
            'J':J,'full_board_checks':full_board_checks(grid, roots)}


def search(s, lo, hi, bound):
    data = inputs(s,bound)
    counts = Counter()
    hist = Counter()
    best = None
    key = None
    for i,(m,h,bad,first) in enumerate(data):
        if not lo <= m <= hi:
            continue
        for n,k,other,second in data[i:]:
            total = len(first)*len(second)
            if m == n:
                total = len(first)*(len(first)+1)//2
            counts['raw'] += total
            if gcd(bad,other) != 1:
                counts['common_prime_reject'] += total
                continue
            counts['eligible'] += total
            e = s*m*n
            center = e*e
            for j,P in enumerate(first):
                for Q in (second[j:] if m == n else second):
                    A,B = P.odd*Q.even,P.even*Q.odd
                    if A+B >= center or A in (B,2*B) or B == 2*A:
                        counts['degenerate'] += 1
                        continue
                    score = 5+sum(square_root(x) is not None for x in (center+A,center-A,center+B,center-B))
                    hist[score] += 1
                    cand = (-score,e,m,n,P,Q)
                    if key is None or cand < key:
                        key = cand
                        best = certificate(s,m,n,P,Q)
                    if score == 9:
                        print('WITNESS',json.dumps(best),flush=True)
                        return
    assert counts['raw'] == counts['common_prime_reject']+counts['eligible']
    assert counts['eligible'] == counts['degenerate']+sum(hist.values())
    print('RESULT',json.dumps({'s':s,'m_min':lo,'m_max':hi,'n_max':bound,
                              'n_inputs':len(data),'n_triples':sum(len(z[3]) for z in data),
                              'counts':counts,'scores':hist,'best':best}),flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('lo',type=int)
    parser.add_argument('hi',type=int)
    parser.add_argument('--bound',type=int,default=BOUND)
    parser.add_argument('--s',type=int,default=S)
    args = parser.parse_args()
    assert 1 <= args.lo <= args.hi <= args.bound and args.s in (73,137)
    search(args.s,args.lo,args.hi,args.bound)
