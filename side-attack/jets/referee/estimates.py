"""Bombieri–Vaaler with distinct geometric jets and an integral monomial basis."""
from itertools import product
from math import log2, log, sqrt, fsum

C = 4*sqrt(2)
C_REAL = 4*sqrt(1.5)
N = {3: 10139, 4: 26624, 5: 51200}
LOG2_10 = log2(10)


def entropy(x):
    return -x*log2(x) - (1-x)*log2(1-x) if 0 < x < 1 else 0


def row_sums(d, bound, cauchy):
    n = N[d]
    accum = [0.]
    for k in range(bound):
        size = k+1
        height = (d*log2(C) + (3*k + fsum(k*entropy(i/k) for i in range(size))/size
                                if k else 0)) if cauchy else 3.5*k
        accum.append(accum[-1] + size*(height + 0.5*log2(n)))
    return accum


def equal_order(d, points, base, cauchy, real=C):
    n = N[d]
    tmax = int(sqrt(2*n/points))+1
    costs = row_sums(d, tmax, cauchy)
    return max((
        ((t*log2(base) - log2(n) - points*costs[t]/(n-points*t*(t+1)/2))/d
         - log2(real))/LOG2_10, t
    ) for t in range(1, tmax+1) if points*t*(t+1)/2 < n)


def asymptotic(points, base, cauchy):
    beta = 3 + 1/(2*log(2)) if cauchy else 3.5
    scale = sqrt(8192/points)
    def value(x):
        return (scale*(x*log2(base) - (2*beta/3)*x**3/(1-x*x))
                - (log2(C)*x*x/(1-x*x) if cauchy else 0)
                - log2(C))/LOG2_10
    return max((value(k/10000), k/10000) for k in range(1, 10000))


def cases():
    from jets import CELLS, LINES
    center = CELLS.index((0, 0))

    def pattern(e):
        t = [0]*8
        for l, (x, _, y) in enumerate(LINES):
            t[l] = e[CELLS.index(x)] ^ e[CELLS.index(y)]
        return tuple(t)

    signs = [e for e in product((0, 1), repeat=9) if not e[center]]
    mids = {CELLS.index(w) for _,w,_ in LINES}
    cuts = {pattern(e) for e in signs if all(not e[k] for k in mids)}
    for t in sorted(cuts):
        s2 = [e for e in signs if all(not e[k] for k in mids) and pattern(e) == t]
        s5 = [e for e in signs if len(set(a^b for a,b in zip(pattern(e),t))) == 1]
        rational_s5 = [e for e in s5 if all(not e[k] for k in mids)]
        print("twist", ''.join(map(str, t)), "2/3 roots", len(s2),
              "5 roots", len(s5), "5 rational roots", len(rational_s5))


if __name__ == '__main__':
    for m, r in [(7,1),(7,2),(35,2),(35,3),(35,4),(210,3),(210,4),(210,5),(210,6)]:
        for cauchy in (False, True):
            print(f"M={m:3} r={r} {'Cauchy' if cauchy else 'raw3.5':7}",
                  " ".join(f"{bound:5.2f}@{t:<3}" for bound,t in
                           (equal_order(d,r,m,cauchy) for d in (3,4,5))),
                  f"limit {asymptotic(r,m,cauchy)[0]:5.2f}")
    print("Cauchy with sharper real size at D=4:", equal_order(4, 1, 7, True, C_REAL))
    cases()
