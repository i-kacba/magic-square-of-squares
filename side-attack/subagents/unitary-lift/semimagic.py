"""Semi-magic squares of squares (rows and columns only) as test objects.

The unitary lift never uses the diagonals: any 3x3 matrix of integer roots
with all rows/columns of squared length S has the same J and the same
structure with Q(sqrt 3) replaced by Q(sqrt S).  These exist over Q, so the
generic claims can be tested on real data:

  * six Heron factorisations / nine rectangle factorisations of J,
  * every prime p | J (p not dividing 2 S prod x) has S a square mod p,
  * the 16 sign classes sigma in F_2^4:  J_sigma = gcd of the six signed
    Gram off-diagonals; each Heron factor is the product of J_sigma over an
    affine plane and  J = prod_sigma J_sigma  away from bad primes.

Run:  python3 semimagic.py [Smax]
"""
import itertools
import sys
from math import gcd, isqrt


def factor(n):
    n = abs(n)
    f = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def heron(s):
    s1, s2, s3 = s
    return (s1 + s2 + s3) * (-s1 + s2 + s3) * (s1 - s2 + s3) * (s1 + s2 - s3)


def J_of(X):
    return heron([X[0][j] * X[1][j] for j in range(3)])


def sign_classes():
    """Representatives of {+-1}^9 modulo row and column sign changes: first row and column +."""
    out = []
    for bits in itertools.product((1, -1), repeat=4):
        s = [[1, 1, 1], [1, bits[0], bits[1]], [1, bits[2], bits[3]]]
        out.append(s)
    return out


def gram_offdiag(X, s):
    Z = [[X[i][j] * s[i][j] for j in range(3)] for i in range(3)]
    rows = [sum(Z[i][j] * Z[k][j] for j in range(3)) for (i, k) in ((0, 1), (0, 2), (1, 2))]
    cols = [sum(Z[j][i] * Z[j][k] for j in range(3)) for (i, k) in ((0, 1), (0, 2), (1, 2))]
    return rows, cols


def legendre(n, p):
    return pow(n % p, (p - 1) // 2, p)


def search(Smax):
    found = []
    for S in range(3, Smax + 1):
        trip = [(x, y, z) for x in range(1, isqrt(S) + 1) for y in range(1, isqrt(S - x * x) + 1)
                for z in [isqrt(S - x * x - y * y)] if z >= 1 and x * x + y * y + z * z == S]
        if len(trip) < 3:
            continue
        for r1, r2 in itertools.combinations(trip, 2):
            r3 = []
            for j in range(3):
                t = S - r1[j] ** 2 - r2[j] ** 2
                if t <= 0 or isqrt(t) ** 2 != t:
                    break
                r3.append(isqrt(t))
            else:
                X = [list(r1), list(r2), r3]
                flat = [v for row in X for v in row]
                if len(set(flat)) == 9 and gcd(*flat) == 1 and tuple(r3) > r2:
                    found.append((S, X))
    return found


def analyse(S, X, verbose=True):
    J = J_of(X)
    flat = [v for row in X for v in row]
    bad = set(factor(2 * S)) | {p for v in flat for p in factor(v)}
    fj = factor(J) if J else {}
    good_primes = [p for p in fj if p not in bad]
    qr_ok = all(legendre(S, p) == 1 for p in good_primes)
    # 16 sign classes
    cls = sign_classes()
    Js = []
    for s in cls:
        rows, cols = gram_offdiag(X, s)
        Js.append(gcd(*(rows + cols)))
    prod = 1
    for v in Js:
        prod *= v
    # compare J and prod(J_sigma) on the good primes only
    def good_part(n):
        n = abs(n)
        for p in bad:
            while n % p == 0 and n:
                n //= p
        return n
    match = good_part(J) == good_part(prod)
    # each good prime sits in exactly one class
    unique = all(sum(1 for v in Js if v % p == 0) == 1 for p in good_primes)
    if verbose:
        print(f'S={S} X={X} J={J} sign={"+" if J > 0 else "-"}')
        print(f'   J = {fj}')
        print(f'   good primes {good_primes}: S is QR mod each: {qr_ok}; unique class: {unique}; '
              f'prod J_sigma matches J on good primes: {match}')
        print(f'   J_sigma = {Js}')
    return J, qr_ok, unique, match


if __name__ == '__main__':
    Smax = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    found = search(Smax)
    print(f'{len(found)} primitive semi-magic squares of squares with 9 distinct roots, S <= {Smax}')
    stats = {'J>0': 0, 'J<0': 0, 'J=0': 0, 'qr_fail': 0, 'unique_fail': 0, 'match_fail': 0}
    shown = 0
    for S, X in found:
        J, qr_ok, unique, match = analyse(S, X, verbose=(shown < 6))
        shown += 1
        stats['J>0' if J > 0 else 'J<0' if J < 0 else 'J=0'] += 1
        if J:
            stats['qr_fail'] += not qr_ok
            stats['unique_fail'] += not unique
            stats['match_fail'] += not match
    print(stats)
