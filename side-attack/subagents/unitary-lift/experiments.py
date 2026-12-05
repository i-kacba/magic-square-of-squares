"""Numerical / exact experiments for the unitary lift of a 3x3 magic square of squares.

Sections (run all:  ./venv/bin/python experiments.py):
  A  control over K = Q(sqrt17, sqrt321): exact lift, what changes w.r.t. Q
  B  Bremner's 7-square grid
  C  degenerate (three squares in AP, circulant) family: J statistics
  D  p-adic position of the lattice Y.O^3 at a split prime p | e
  E  representation of Z/3 * Z/3: traces, commutator trace vs sqrt(J)
  F  the 6 x 16 sign matrix and the Z[sqrt S] prime pattern (S = 5691 example)
  G  the "Eisenstein" double plane 3w^2 = J(m,a,b): rational points
"""
import itertools
import sys
from fractions import Fraction
from math import gcd, isqrt

import numpy as np
import sympy as sp

from semimagic import factor, legendre, sign_classes, gram_offdiag, J_of


def Jmagic(m, a, b):
    return 3 * m**4 - 6 * (a * a + b * b) * m * m - (a * a - b * b) ** 2


def is_sq(n):
    return n >= 0 and isqrt(n) ** 2 == n


def lift(X, S, w):
    """Dephased lift Y (first row/column = roots).  Works for any ring elements."""
    c = 1 / (2 * X[0][0] * X[0][1] * X[0][2] * X[1][0] * X[2][0])
    v = {1: X[2][0], 2: -X[1][0]}
    u = {1: X[0][2], 2: -X[0][1]}
    Y = [[X[i][j] for j in range(3)] for i in range(3)]
    for i in (1, 2):
        for j in (1, 2):
            jp = 3 - j
            A = (X[0][jp]**2 * X[i][jp]**2 - X[0][0]**2 * X[i][0]**2 - X[0][j]**2 * X[i][j]**2) / (2 * X[0][0] * X[i][0] * X[0][j])
            Y[i][j] = A + w * c * v[i] * u[j]
    return Y


# ---------------------------------------------------------------- A
def section_A():
    print('== A. control over K = Q(sqrt17, sqrt321) ==')
    m, a, b = 425, 104, 304
    ent = [[m + a, m - a - b, m + b], [m - a + b, m, m + a - b], [m - b, m + a + b, m - a]]
    print('   entries', ent, ' squares over Q:', [[is_sq(v) for v in r] for r in ent])
    J = Jmagic(m, a, b)
    print('   J =', J, ' -J =', factor(-J), ' v_3(J) =', factor(J).get(3, 0),
          ' 24|a,b:', a % 24 == 0 and b % 24 == 0)
    sf = 1
    for p, k in factor(J).items():
        if k % 2:
            sf *= p
    print('   squarefree part of -J:', sf, '-> lift field K(sqrt(%d)), real: J<0' % sf)
    print('   primes of J mod 12:', {p: p % 12 for p in factor(J) if p > 3})
    X = [[sp.sqrt(v) for v in r] for r in ent]
    W = sp.Symbol('W')                      # W^2 = -J, conjugation W -> -W

    def red(z):
        num, den = sp.fraction(sp.together(z))
        pn = sp.Poly(sp.expand(num), W)
        val = sum(cf * (-J) ** (k // 2) * W ** (k % 2) for (k,), cf in pn.terms())
        return sp.simplify(sp.expand(val) / den)

    Y = sp.Matrix(lift(X, 3 * m, W))
    Ys = Y.T.subs(W, -W)
    P = (Y * Ys).applyfunc(red)
    print('   Y Y^sigma = 1275 I exactly:', P == 1275 * sp.eye(3))
    d = Y.det()
    nd = red(d * d.subs(W, -W))
    print('   N(det Y) =', nd, '= 1275^3:', nd == 1275**3)
    print('   Y[1][1] =', sp.radsimp(Y[1, 1]), ' with W^2 =', -J)
    # which rational-field statements fail here
    P1sq, P2sq = m * m - a * a, m * m - b * b
    print('   (m^2-a^2, m^2-b^2) squares over Q:', is_sq(P1sq), is_sq(P2sq),
          ' -> J = 3(2 m P2)^2 - X^2 with P2 =', isqrt(P2sq))


# ---------------------------------------------------------------- B
def section_B():
    print('== B. Bremner 7-square grid ==')
    m, a, b = 425**2, 373**2 - 425**2, 565**2 - 425**2
    ent = [[m + a, m - a - b, m + b], [m - a + b, m, m + a - b], [m - b, m + a + b, m - a]]
    sq = [[is_sq(v) for v in r] for r in ent]
    print('   m,a,b =', m, a, b)
    print('   square pattern:', sq, ' count', sum(map(sum, sq)))
    J = Jmagic(m, a, b)
    print('   J =', J, 'sign', '+' if J > 0 else '-', ' factor', factor(J))
    print('   v_3(J) =', factor(J).get(3, 0), ' a mod 24, b mod 24 =', a % 24, b % 24)
    for name, val in (('m^2-a^2', m * m - a * a), ('m^2-b^2', m * m - b * b),
                      ('m^2-(a+b)^2', m * m - (a + b)**2), ('m^2-(a-b)^2', m * m - (a - b)**2)):
        print('   ', name, 'square:', is_sq(val))
    print('   primes p>3 of J with p mod 12 not in {1,11}:', [p for p in factor(J) if p > 3 and p % 12 not in (1, 11)])
    print('   p | e=425 dividing J:', [p for p in (5, 17) if J % p == 0])


# ---------------------------------------------------------------- C
def section_C(bound=60):
    print('== C. degenerate circulant family (a = 0; r^2, e^2, t^2 in AP) ==')
    tot = pos = eis = 0
    bad12 = 0
    v3bad = 0
    minomega = 99
    examples = []
    for p in range(2, bound):
        for q in range(1, p):
            if gcd(p, q) != 1 or (p - q) % 2 == 0:
                continue
            e = p * p + q * q
            r = abs(p * p - 2 * p * q - q * q)
            t = p * p + 2 * p * q - q * q
            b = t * t - e * e
            assert r * r + t * t == 2 * e * e and b % 24 == 0
            m = e * e
            J = Jmagic(m, 0, b)
            tot += 1
            if J % 3 or J % 9 == 0:
                v3bad += 1
            Jp = J // 3
            if J > 0:
                pos += 1
                if is_sq(Jp):
                    eis += 1
                    examples.append((r, e, t))
            if tot <= 400:
                f = factor(Jp)
                # primes not dividing e: must be +-1 mod 12 (identity J = 3U^2 - V^2)
                for pr in f:
                    if pr > 3 and e % pr and pr % 12 not in (1, 11):
                        bad12 += 1
                if J > 0:
                    minomega = min(minomega, len(f))
    print(f'   {tot} primitive APs; v_3(J) != 1 in {v3bad}; J>0 in {pos} ({pos/tot:.3f}); '
          f'J/3 a perfect square in {eis} {examples[:5]}')
    print(f'   primes p>3, p not | e, p | J, p != +-1 mod 12 (first 400): {bad12}; min omega(J\') for J>0: {minomega}')
    r, e, t = 17, 25, 31
    J = Jmagic(e * e, 0, t * t - e * e)
    print('   example (17,25,31): J =', J, factor(J))


# ---------------------------------------------------------------- D
def hensel_sqrt(n, p, N):
    """square root of n in Z/p^N (n a unit QR mod p)."""
    r = next(x for x in range(1, p) if (x * x - n) % p == 0)
    mod = p
    while mod < p**N:
        mod = min(mod * mod, p**N)
        r = (r - (r * r - n) * pow(2 * r, -1, mod)) % mod
    return r


def val(n, p, N):
    n %= p**N
    if n == 0:
        return N
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def section_D():
    print('== D. p-adic position of Y.O^3 at a split prime p | e ==')
    N = 60
    for p, v in ((29, 1), (29, 2), (37, 1), (41, 3)):
        mod = p**N
        # find a,b mod p with a, b, a+b, a-b nonzero squares (then all eight non-central cells are p-adic squares)
        cand = [(a, b) for a in range(1, p) for b in range(1, p)
                if all(legendre(z, p) == 1 for z in (a, b, a + b, a - b) if z % p) and (a + b) % p and (a - b) % p]
        a, b = cand[len(cand) // 3]
        e = p**v * 3
        m = e * e
        ent = [[m + a, m - a - b, m + b], [m - a + b, m, m + a - b], [m - b, m + a + b, m - a]]
        X = [[e if z == m else hensel_sqrt(z, p, N) for z in r] for r in ent]
        J = Jmagic(m, a, b)
        w0 = hensel_sqrt(-J, p, N)
        out = []
        for w in (w0, mod - w0):
            inv = lambda z: pow(z, -1, mod)
            c = inv(2 * X[0][0] * X[0][1] * X[0][2] * X[1][0] * X[2][0])
            vv = {1: X[2][0], 2: -X[1][0]}
            uu = {1: X[0][2], 2: -X[0][1]}
            Y = [[X[i][j] for j in range(3)] for i in range(3)]
            for i in (1, 2):
                for j in (1, 2):
                    jp = 3 - j
                    A = (X[0][jp]**2 * X[i][jp]**2 - X[0][0]**2 * X[i][0]**2 - X[0][j]**2 * X[i][j]**2) * inv(2 * X[0][0] * X[i][0] * X[0][j])
                    Y[i][j] = (A + w * c * vv[i] * uu[j]) % mod
            d1 = min(val(Y[i][j], p, N) for i in range(3) for j in range(3))
            minors = []
            for i in range(3):
                for j in range(3):
                    r_ = [k for k in range(3) if k != i]
                    c_ = [k for k in range(3) if k != j]
                    minors.append(Y[r_[0]][c_[0]] * Y[r_[1]][c_[1]] - Y[r_[0]][c_[1]] * Y[r_[1]][c_[0]])
            d12 = min(val(z, p, N) for z in minors)
            det = sum(Y[0][j] * (-1)**j * minors[j] for j in range(3))
            d123 = val(det, p, N)
            out.append((d1, d12 - d1, d123 - d12, val(Y[1][1], p, N)))
        print(f'   p={p} v_p(e)={v} (a,b)=({a},{b}): elementary divisors at the two primes above p:',
              out[0][:3], out[1][:3], ' v(Y22):', out[0][3], out[1][3])


# ---------------------------------------------------------------- E
def section_E():
    print('== E. representation of Z/3*Z/3 in SU(3) (J>0 examples) ==')
    om = np.exp(2j * np.pi / 3)
    g1 = np.diag([om, 1, om.conjugate()])
    for (r, e, t) in ((17, 25, 31), (49, 221, 311)):
        m = e * e
        a, b = 0, t * t - e * e
        if not is_sq(m - b):
            continue
        J = Jmagic(m, a, b)
        if J <= 0:
            print('   skip, J<0 for', (r, e, t))
            continue
        ent = [[m + a, m - a - b, m + b], [m - a + b, m, m + a - b], [m - b, m + a + b, m - a]]
        X = [[float(isqrt(z)) for z in rr] for rr in ent]
        Y = np.array(lift(X, 3 * m, 1j * float(J) ** 0.5), dtype=complex)
        U = Y / (3 * m) ** 0.5
        g2 = U @ g1 @ U.conj().T
        t1 = np.trace(g1 @ g2)
        t2 = np.trace(g1 @ np.linalg.inv(g2))
        comm = np.trace(g1 @ g2 @ np.linalg.inv(g1) @ np.linalg.inv(g2))
        print(f'   ({r},{e},{t}): |UU*-1|={abs(U @ U.conj().T - np.eye(3)).max():.1e}  tr(g1g2)={t1:.6f} '
              f'(expect {-1j*3**0.5*a/m:.6f})  tr(g1g2^-1)={t2:.6f} (expect {-1j*3**0.5*b/m:.6f})')
        print(f'      tr[g1,g2] = {comm:.8f};  Im * 2 m^4 / (sqrt3 sqrtJ) = {comm.imag * 2 * m**4 / (3**0.5 * J**0.5):.8f}')


# ---------------------------------------------------------------- F
def section_F():
    print('== F. sign matrix (6 diagonals x 16 classes) and prime pattern, S=5691 example ==')
    S = 5691
    X = [[11, 23, 71], [43, 59, 19], [61, 41, 17]]
    J = J_of(X)
    cls = sign_classes()
    perms = list(itertools.permutations(range(3)))

    def sgn(pm):
        return 1 if sum(1 for i in range(3) for k in range(i) if pm[k] > pm[i]) % 2 == 0 else -1

    M = np.array([[sgn(pm) * np.prod([s[i][pm[i]] for i in range(3)]) for s in cls] for pm in perms])
    print('   rank over Q of the 6x16 matrix sgn(pi) sigma(pi):', np.linalg.matrix_rank(M),
          '; pairwise products of rows are the 15 nonzero characters of F_2^4:',
          len({tuple(M[i] * M[k]) for i in range(6) for k in range(i)}) == 15)
    flat = [v for r in X for v in r]
    ok = True
    rows_out = []
    for p in factor(J):
        if p == 2 or S % p == 0 or any(v % p == 0 for v in flat):
            continue
        k = [idx for idx, s in enumerate(cls) if all(z % p == 0 for z in sum(gram_offdiag(X, s), []))]
        assert len(k) == 1
        s = cls[k[0]]
        r = next(z for z in range(1, p) if (z * z - S) % p == 0)
        O = [[X[i][j] * s[i][j] for j in range(3)] for i in range(3)]
        det = (O[0][0] * (O[1][1] * O[2][2] - O[1][2] * O[2][1]) - O[0][1] * (O[1][0] * O[2][2] - O[1][2] * O[2][0])
               + O[0][2] * (O[1][0] * O[2][1] - O[1][1] * O[2][0]))
        eta = 1 if (det - r**3) % p == 0 else -1
        assert (det - eta * r**3) % p == 0
        pat = []
        for pm in perms:
            D = X[0][pm[0]] * X[1][pm[1]] * X[2][pm[2]]
            c0 = (0, pm[0])
            rr = [1, 2]
            cc = [j for j in range(3) if j != pm[0]]
            R1sq = (X[1][pm[1]] * X[2][pm[2]]) ** 2
            R2sq = (X[1][pm[2]] * X[2][pm[1]]) ** 2
            Xpi = S * X[0][pm[0]] ** 2 + R1sq - R2sq
            assert Xpi * Xpi + J == 4 * S * D * D
            pred = 2 * sgn(pm) * s[0][pm[0]] * s[1][pm[1]] * s[2][pm[2]] * eta * r * D
            ok &= (Xpi - pred) % p == 0
            pat.append('+' if (Xpi + 2 * D * r) % p == 0 else '-')
        rows_out.append((p, k[0], ''.join(pat)))
    print('   X_pi = 2 sgn(pi) sigma(pi) eta sqrt(S) D_pi (mod p) for all good p | J:', ok)
    print('   (p, class, which prime above p divides Theta_pi for the six pi):', rows_out)


# ---------------------------------------------------------------- G
def section_G(B=40):
    print('== G. Eisenstein double plane  w^2 = m^4 - 18(a\'^2+b\'^2)m^2 - 27(a\'^2-b\'^2)^2  (a=3a\', b=3b\') ==')
    pts = []
    for m in range(1, 4 * B):
        for a in range(0, B):
            for b in range(a, B):
                if gcd(m, gcd(a, b)) != 1 or (a == 0 and b == 0):
                    continue
                v = m**4 - 18 * (a * a + b * b) * m * m - 27 * (a * a - b * b) ** 2
                if v > 0 and is_sq(v):
                    pts.append((m, 3 * a, 3 * b, isqrt(v)))
    print(f'   {len(pts)} primitive points with J>0, 0<=a\'<=b\'<{B}, m<{4*B}; first:', pts[:8])
    best = 0
    for (m, a, b, w) in pts:
        cells = [m + i * a + j * b for i in (-1, 0, 1) for j in (-1, 0, 1)]
        best = max(best, sum(is_sq(z) for z in cells if z > 0))
    print('   max number of square cells among these points:', best)


if __name__ == '__main__':
    which = sys.argv[1] if len(sys.argv) > 1 else 'ABCDEFG'
    for ch in which:
        globals()['section_' + ch]()
