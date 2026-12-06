# Experiment 1: own common pole depth K_D on configurations with two full D-lines.
# Run from code/: sage -python exp1.py 80 > ../out/exp1.out
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
from sage.all import EllipticCurve, QQ, ZZ, factor, squarefree_part

OUT = []


def rec(source, m, S, D, **kw):
    d = describe(m, S, D, kw)
    d['source'] = source
    if d['digits'] < 60:
        d['mSD'] = (int(m), int(S), int(D))
    d.pop('qD') if d['digits'] > 60 else None
    d.pop('qS') if d['digits'] > 60 else None
    OUT.append(d)
    return d


def roots_of_double(T, D):
    """root triple (a,b,c) of the line of the double 2T on y^2 = x^3 - D^2 x."""
    x, y = QQ(T[0]), QQ(T[1])
    a = (x * x - 2 * D * x - D * D) / (2 * y)
    b = (x * x + D * D) / (2 * y)
    c = (x * x + 2 * D * x - D * D) / (2 * y)
    a, b, c = abs(a), abs(b), abs(c)
    assert b * b - a * a == D and c * c - b * b == D
    return (Fr(int(a.numerator()), int(a.denominator())), Fr(int(b.numerator()), int(b.denominator())),
            Fr(int(c.numerator()), int(c.denominator())))


def check_formula(m, S, D):
    """K_D = (1/2) log sf(D) + log(k / prod d_i) when the three g_i are squares: report the class part."""
    n = int(squarefree_part(ZZ(D))) if len(str(D)) < 80 else None
    return n


# ---------------- validation on the control board over Q(sqrt17, sqrt321) ----------------
for (m, S, D) in [(425, 304, 104), (425, 104, 304)]:
    q = KD_exact(m, S, D)
    print(f"control (m,S,D)=({m},{S},{D}): D/lcm g_i = {q}, K_D/L = {0.5*lg(q)/(0.5*lg(m)):.4f}")

# Validation: Bremner-Sallows seven (additive grid m=425^2, S=-41496, D=138600; rows 0 and 1 full).
m0, S0, D0 = 180625, -41496, 138600
d = rec('bremner-sallows seven', m0, S0, D0)
print('Bremner-Sallows:', {k: d[k] for k in ('rows', 'cols', 'nsq', 'qD', 'qS', 'KD_L', 'KS_L')})
assert d['rows'] == [0, 1] and d['cols'] == [-1] and d['nsq'] == 7

# ---------------- (a) generic six-square configurations from primitive progressions ----------------
Rmax = int(sys.argv[1]) if len(sys.argv) > 1 else 120
groups = {}
for r in range(2, Rmax):
    for s in range(1, r):
        if (r - s) % 2 == 0 or gcd(r, s) != 1:
            continue
        f = r * s * (r * r - s * s)
        n = int(squarefree_part(ZZ(f)))
        u2 = Fr(4 * f, n)  # delta = n * u^2
        groups.setdefault(n, []).append(((abs(r*r - 2*r*s - s*s), r*r + s*s, r*r + 2*r*s - s*s), u2))
npairs = 0
for n, lst in groups.items():
    for x in range(len(lst)):
        for y in range(x + 1, len(lst)):
            (l1, u1sq), (l2, u2sq) = lst[x], lst[y]
            lam2 = u1sq / u2sq  # scale line 2 roots by sqrt(lam2)
            lam = QQ(lam2).sqrt()
            l2s = tuple(Fr(int((QQ(v) * lam).numerator()), int((QQ(v) * lam).denominator())) for v in l2)
            for (i1, i2) in ((0, 1), (1, 0), (-1, 1)):
                m, S, D, rows = config_from_lines(l1, i1, l2s, i2)
                rec('generic-six', m, S, D, n=n, labels=(i1, i2), lines=(l1, l2))
                npairs += 1
print(f"(a) generic six-square configurations: {npairs} (from {sum(len(v) for v in groups.values())} primitive progressions, r < {Rmax})")

# ---------------- (b) E4896 family: P = (145^2, 127*145*161) on E_4896, marks P and [q]P ----------------
d0 = 4896
E = EllipticCurve(QQ, [-d0 ** 2, 0])
P = E(145 ** 2, 127 * 145 * 161)
T = P.division_points(2)[0]
assert 2 * T == P
for q in range(2, 26):
    Tq = q * T
    lP = roots_of_double(T, d0)
    lq = roots_of_double(Tq, d0)
    X = (q * P)[0]
    for (i1, i2) in ((0, 1), (1, 0), (-1, 1)):
        m, S, D, rows = config_from_lines(lP, i1, lq, i2)
        dd = rec('E4896', m, S, D, n=34, nu=q, labels=(i1, i2),
                 in_interval=bool(0 < X - 145 ** 2 < min(QQ(d0) / 3, 145 ** 2 - d0)))
    print(f"E4896 q={q}: L={dd['L']:.2f}  K_D(labels 0,1)={[o for o in OUT if o['source']=='E4896' and o['nu']==q][0]['KD']:.4f}"
          f"  K_D/L={[o for o in OUT if o['source']=='E4896' and o['nu']==q][0]['KD_L']:.5f}", flush=True)

# ---------------- (c) two-support (deficient) families on fixed twists: marks [a]R, [b]R, R = 2T ----------------
for n in (5, 6, 7, 13, 14, 15, 21, 22, 23, 29, 30, 31, 34, 41, 154):
    En = EllipticCurve(QQ, [-n * n, 0])
    gens = En.gens()
    if not gens:
        continue
    G = gens[0]
    for (a, b) in ((1, 2), (1, 3), (2, 3), (1, 5), (2, 5), (3, 5), (4, 5), (1, 7), (3, 7), (5, 7), (6, 7), (1, 9), (5, 9), (7, 9)):
        la = roots_of_double(a * G, n)
        lb = roots_of_double(b * G, n)
        for (i1, i2) in ((0, 1), (1, 0), (-1, 1)):
            m, S, D, rows = config_from_lines(la, i1, lb, i2)
            rec('two-support fixed n', m, S, D, n=n, nu=max(a, b), ab=(a, b), labels=(i1, i2), rank=len(gens))
print('(c) done', flush=True)

# ---------------- (d) two-support families with varying twist: x(T)/n = u, marks [a]R, [b]R, R = 2T ----------------
us = sorted({QQ(p) / qq for p in range(2, 40) for qq in range(1, 20) if gcd(p, qq) == 1 and p != qq})
cnt = 0
for (a, b) in ((1, 2), (2, 1), (1, 3), (2, 3), (1, 5), (2, 5), (3, 5)):
    for u in us[:: max(1, len(us) // 60)]:
        f = u * (u * u - 1)
        n = int(squarefree_part(ZZ(f.numerator() * f.denominator())))
        En = EllipticCurve(QQ, [-n * n, 0])
        y2 = QQ(n) ** 3 * f
        if not y2.is_square() or y2 == 0:
            continue
        T0 = En(n * u, y2.sqrt())
        la = roots_of_double(a * T0, n)
        lb = roots_of_double(b * T0, n)
        for (i1, i2) in ((0, 1), (-1, 1)):
            m, S, D, rows = config_from_lines(la, i1, lb, i2)
            rec('two-support varying n', m, S, D, n=n, nu=max(a, b), ab=(a, b), u=str(u), labels=(i1, i2))
            cnt += 1
print(f'(d) varying-twist two-support configurations: {cnt}', flush=True)

# ---------------- (e) the two Bremner-Sallows row-line families (PART4 six-square lines with two full rows) ----
# Row 0 roots (205,425,565), row 1 roots (23,373,527) on D = 138600 = 154*30^2. Vary the other row over doubles.
E154 = EllipticCurve(QQ, [-154 ** 2, 0])
g1, g2 = E154.gens()
tors = E154.torsion_points()
row0 = (Fr(205), Fr(425), Fr(565))
row1 = (Fr(23), Fr(373), Fr(527))
cnt = 0
for a in range(-3, 4):
    for b in range(-3, 4):
        for t in tors:
            Tv = a * g1 + b * g2 + t
            if Tv == E154(0) or Tv[1] == 0:
                continue
            lv = roots_of_double(Tv, 154)
            lv = tuple(v * 30 for v in lv)  # to difference 138600
            for fixed, fname in ((row0, 'row0'), (row1, 'row1')):
                for (i1, i2) in ((0, 1), (1, 0)):
                    m, S, D, rows = config_from_lines(fixed, i1, lv, i2)
                    if S == 0:
                        continue
                    rec('bremner-sallows line ' + fname, m, S, D, n=154, coeff=(a, b), labels=(i1, i2))
                    cnt += 1
print(f'(e) Bremner-Sallows line-family members: {cnt}', flush=True)

# ---------------- summary ----------------
THR = 2 / (5 * 3 ** 0.5)
print(f"\nthreshold 2/(5 sqrt 3) = {THR:.6f}")
srcs = sorted({o['source'] for o in OUT})
for s in srcs:
    L = [o for o in OUT if o['source'] == s]
    bs = [o for o in L if o['board_shaped']]
    below = sum(o['KD_L'] < THR for o in L)
    mn = min(L, key=lambda o: o['KD_L'])
    print(f"{s:28s} N={len(L):5d} board-shaped={len(bs):5d}  K_D/L: min={mn['KD_L']:.5f} median={sorted(o['KD_L'] for o in L)[len(L)//2]:.4f} "
          f"max={max(o['KD_L'] for o in L):.4f}  below threshold: {below}/{len(L)}"
          + (f"  (board-shaped below: {sum(o['KD_L'] < THR for o in bs)}/{len(bs)}, min {min(o['KD_L'] for o in bs):.5f})" if bs else ''))
json.dump(OUT, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'out', 'exp1.json'), 'w'), default=str)
