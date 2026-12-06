"""Gaussian phase rank of a full board with coordinates in F = Q(sqrt d) (Sage python).
The board is a magic square of nine squares over K = F(sqrt(delta)) for the non-square cells delta
(relative to the dominant F-class; at most two distinct new classes supported); phases w^2/m live
in L = K(i).  Rank modulo torsion = rank of valuations at the primes of L in the support plus the
rank of archimedean logs on the integral kernel (units); torsion ratios are reported explicitly.
usage: sage -python phaseF.sage.py FILE   (lines: d m_a m_b S_a S_b D_a D_b tag)"""
import sys
from sage.all import QQ, QuadraticField, polygen, matrix, ZZ, RealField
RF = RealField(200)

def numrank(rows, tol_exp=-40):
    """Numerical rank of a real matrix (list of rows, entries in RealField(200)) via the
    eigenvalues of its Gram matrix: eigenvalues below 10^tol_exp * max(1, trace) count as zero."""
    from sage.all import matrix, RealField
    R = RealField(200)
    if not rows:
        return 0
    A = matrix(R, rows)
    G = A * A.transpose()
    tr = max(R(1), sum(G[i, i] for i in range(G.nrows())))
    ev = G.charpoly().roots(ring=R, multiplicities=True)
    nz = sum(mult for (x, mult) in ev if x > R(10) ** tol_exp * tr)
    # charpoly roots of a PSD matrix are real; if some were lost numerically, fall back to the minimum
    return nz
def phase_rank(d, m, S, D):
    F = QuadraticField(d, 'r'); r = F.gen()
    cells = {(i, j): m + i*S + j*D for i in (-1,0,1) for j in (-1,0,1)}
    best = max(cells, key=lambda a: sum(1 for b in cells if (cells[b]/cells[a]).is_square()))
    sc = {a: cells[a]/cells[best] for a in cells}
    T = F
    for a in sorted(cells):
        if not T(sc[a]).is_square():
            T = T.extension(polygen(T)**2 - T(sc[a]), 'b%d' % len(T.gens()))
    if not T(-1).is_square():
        T = T.extension(polygen(T)**2 + 1, 'ii')
    La = T.absolute_field('l'); fromLa, toLa = La.structure()
    I = T(-1).sqrt()
    phases = []
    for (a, b) in [((1,0),(-1,0)), ((0,1),(0,-1)), ((1,1),(-1,-1)), ((1,-1),(-1,1))]:
        zp = T(sc[a]).sqrt(); zm = T(sc[b]).sqrt()
        w = (zp + zm)/2 + I*(zp - zm)/2
        phases.append(toLa(w**2 / T(sc[(0,0)])))
    primes = set()
    for ph in phases:
        for P, e in La.ideal(ph).factor():
            primes.add(P)
    primes = list(primes)
    V = matrix(ZZ, len(primes), 4, [ph.valuation(P) for P in primes for ph in phases])
    rV = V.rank()
    ker = V.right_kernel().basis()
    embs = La.places(prec=200)
    A = [[sum(int(v[k]) * RF(abs(e_(phases[k]))).log() for k in range(4)) for e_ in embs] for v in ker]
    rA = numrank(A)
    mu = set(La.roots_of_unity())
    tors = [(i, j) for i in range(4) for j in range(i+1, 4) if (phases[i]/phases[j]) in mu or (phases[i]*phases[j]) in mu]
    return rV + rA, La.degree(), len(La.roots_of_unity()), tors
for line in open(sys.argv[1]):
    p = line.split()
    if not p or p[0].startswith('#'): continue
    d = int(p[0]); v = [QQ(t) for t in p[1:7]]
    F = QuadraticField(d, 'r'); r = F.gen()
    res = phase_rank(d, v[0]+v[1]*r, v[2]+v[3]*r, v[4]+v[5]*r)
    print(' '.join(p[7:]), '| phase rank', res[0], '| [L:Q]', res[1], '| #mu(L)', res[2], '| phase pairs with torsion ratio (S,D,S+D,S-D indices)', res[3])
