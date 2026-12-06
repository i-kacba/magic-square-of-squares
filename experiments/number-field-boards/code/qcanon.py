"""Canonicalise qzoo output (boards with coordinates in Q(sqrt d)).

Element a + b sqrt d as a pair of Fractions.  A board (m:S:D) is normalised to (1, S/m, D/m);
symmetries: S,D -> +-S, +-D, swap S<->D, Galois conjugation sqrt d -> -sqrt d.  The key is the
lexicographically least image.  Also reports: twisted (Galois conjugate = (m,-S,-D) up to scale,
i.e. S/m, D/m in sqrt(d) Q), the number of F-square cells and the non-square cells.
usage: python3 qcanon.py files...  -> one line per class
"""
import sys
from fractions import Fraction as Fr
from math import isqrt


def mul(x, y, d):
    return (x[0] * y[0] + d * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def div(x, y, d):
    n = y[0] * y[0] - d * y[1] * y[1]
    c = (y[0] / n, -y[1] / n)
    return mul(x, c, d)


def conj(x):
    return (x[0], -x[1])


def is_sq_rat(q):
    if q < 0:
        return False
    a, b = q.numerator, q.denominator
    return isqrt(a) ** 2 == a and isqrt(b) ** 2 == b


def is_sq_F(x, d):
    a, b = x
    if b == 0:
        return a != 0 and (is_sq_rat(a) or is_sq_rat(a / d))
    N = a * a - d * b * b
    if not is_sq_rat(N):
        return False
    n = Fr(isqrt(N.numerator), isqrt(N.denominator))
    return any(t > 0 and is_sq_rat(t) for t in ((a + n) / 2, (a - n) / 2))


def key(m, S, D, d):
    best = None
    for g in (False, True):
        mm, SS, DD = (conj(m), conj(S), conj(D)) if g else (m, S, D)
        s = div(SS, mm, d)
        t = div(DD, mm, d)
        for sa in (1, -1):
            for sb in (1, -1):
                for sw in (False, True):
                    u = (sa * s[0], sa * s[1]); v = (sb * t[0], sb * t[1])
                    if sw:
                        u, v = v, u
                    k = (u, v)
                    if best is None or k < best:
                        best = k
    return best


def main(files):
    seen = {}
    for f in files:
        for line in open(f):
            p = line.split()
            if len(p) < 8:
                continue
            d = int(p[0])
            m = (Fr(int(p[1])), Fr(int(p[2])))
            S = (Fr(int(p[3])), Fr(int(p[4])))
            D = (Fr(int(p[5])), Fr(int(p[6])))
            k = (d, key(m, S, D, d))
            if k in seen:
                continue
            one = (Fr(1), Fr(0))
            s, t = k[1]
            cells = [(one[0] + i * s[0] + j * t[0], one[1] + i * s[1] + j * t[1]) for i in (-1, 0, 1) for j in (-1, 0, 1)]
            # largest F-square class among the cells (classes are only defined up to a common factor)
            best_k, best = 0, -1
            for kk, ck in enumerate(cells):
                cnt = sum(1 for cl in cells if is_sq_F(div(cl, ck, d), d))
                if cnt > best:
                    best, best_k = cnt, kk
            ref = cells[best_k]
            sq = [is_sq_F(div(c, ref, d), d) for c in cells]
            twisted = s[0] == 0 and t[0] == 0
            seen[k] = (sum(sq), twisted, [str(c[0]) + ("+" if c[1] >= 0 else "") + str(c[1]) + "r" for c, q in zip(cells, sq) if not q])
    for k, v in sorted(seen.items(), key=lambda kv: (-kv[1][0], kv[0])):
        d, (s, t) = k
        print(d, f"S/m={s[0]}+{s[1]}r", f"D/m={t[0]}+{t[1]}r", "nsqF", v[0], "twisted" if v[1] else "general", "nonsq", v[2])


if __name__ == "__main__":
    main(sys.argv[1:])
