from fractions import Fraction as Q
from math import gcd, lcm
from pathlib import Path

from sympy import Poly, cancel, factor_list, fraction, primerange, symbols


def stop_if_requested():
    if Path('STOP').exists() or Path('witness/STOP').exists():
        raise SystemExit('STOP')


def on_curve(c, p):
    x, y = p
    return y * y == x * (x * x - c * c)


def point_add(c, p, q):
    assert on_curve(c, p) and on_curve(c, q)
    x, y = p
    u, v = q
    if x == u:
        if y != v or y == 0:
            return None
        slope = (3 * x * x - c * c) / (2 * y)
    else:
        slope = (v - y) / (u - x)
    w = slope * slope - x - u
    result = w, slope * (x - w) - y
    assert on_curve(c, result)
    return result


def triple_roots(c, p):
    x, y = p
    if not y:
        return None
    denom = 2 * y
    center = (x * x + c * c) / denom
    upper = (x * x + 2 * c * x - c * c) / denom
    lower = (x * x - 2 * c * x - c * c) / denom
    assert upper * upper == center * center + c
    assert lower * lower == center * center - c
    assert point_add(c, p, p)[0] == center * center
    return center, upper, lower


def board_info(c, parents, label):
    if c < 0:
        c = -c
    triples = [triple_roots(c, p) for p in parents]
    if any(row is None for row in triples):
        print(f'{label} degeneracy=torsion parent')
        return
    triples.sort(key=lambda r: r[0] ** 2)
    (x, xp, xm), (y, yp, ym), (z, zp, zm) = triples
    a, b = y * y, y * y - x * x
    vals = (x, zp, ym, zm, y, xp, yp, xm, z)
    denom = lcm(*(r.denominator for r in vals))
    signed_roots = [int(denom * r) for r in vals]
    assert [Q(r, denom) for r in signed_roots] == list(vals)
    common = gcd(*signed_roots)
    roots = [abs(r) // common for r in signed_roots]
    ints = [r * r for r in roots]
    lines = ((0, 1, 2), (3, 4, 5), (6, 7, 8), (0, 3, 6), (1, 4, 7), (2, 5, 8),
             (0, 4, 8), (2, 4, 6))
    sums = [sum(ints[i] for i in line) for line in lines]
    assert len(set(sums[:7])) == 1
    defect = x * x + z * z - 2 * y * y
    distinct = len(set(roots)) == 9
    positive = min(roots) > 0
    print(f'{label} c={c} a={a} b={b} rational_defect={defect} '
          f'primitive_roots={roots} positive={positive} distinct={distinct} '
          f'line_sums={sums}', flush=True)
    if defect == 0:
        assert distinct == (b * c * (b*b-c*c) * (b*b-4*c*c) * (4*b*b-c*c) != 0)
        assert len(set(sums)) == 1
        if positive and distinct:
            print(f'FULL WITNESS roots={roots} sum={sums[0]}', flush=True)
            raise SystemExit(10)


def horizontal(t):
    h = t*t+t+1
    return (t*t-1)/h, -t*(t+2)/h, (2*t+1)/h


def residual_numerator(n, d, middle):
    h = n*n+n*d+d*d
    u, v, w = n*n-d*d, -n*(n+2*d), d*(2*n+d)
    a, b, e = ((x*x + h*h)**2 for x in (u, v, w))
    k = 4*h*u*(u*u-h*h)
    g = (e*e+k*k)**2
    f = 4*e*(e*e-k*k)
    return (3*(a*f, b*f, g)[middle] - a*f - b*f - g)


def lift(t, label):
    u, v, w = horizontal(t)
    c = u**3-u
    if c == 0 or u == v:
        print(f'{label} t={t} degeneracy=singular twist or coincident secant parents')
        return
    p, q, r = ((c*x, c*c) for x in (u, v, w))
    assert all(on_curve(c, pt) for pt in (p, q, r))
    negative_r = r[0], -r[1]
    assert point_add(c, p, q) == negative_r
    doubled_secant = point_add(c, negative_r, negative_r)
    assert doubled_secant is not None
    board_info(c, (p, q, doubled_secant), f'{label} t={t}')


def main():
    stop_if_requested()
    # One exact constructive control on E_210, obtained from the t=2
    # specialization by scaling x by (49/2)^2 and y by (49/2)^3.
    p, q = (Q(-90), Q(1800)), (Q(240), Q(1800))
    secant = point_add(Q(210), p, q)
    assert secant == (Q(-150), Q(-1800))
    tangent = point_add(Q(210), secant, secant)
    print(f'E210 parents={p,q} secant={secant} doubled_secant={tangent}', flush=True)
    board_info(Q(210), (p, q, secant), 'E210 SECANT CONTROL')
    board_info(Q(210), (p, q, tangent), 'E210 DOUBLED SECANT')
    stop_if_requested()

    t = symbols('t')
    u, v, w = horizontal(t)
    c = cancel(u**3-u)
    assert cancel(v**3-v-c) == 0 and cancel(w**3-w-c) == 0
    p2, q2, s2 = (cancel((x*x+1)**2/4) for x in (u, v, w))
    s4 = cancel((s2*s2+c*c)**2/(4*s2*(s2*s2-c*c)))
    xs = (p2, q2, s4)
    all_roots = set()
    for middle in range(3):
        stop_if_requested()
        residual = cancel(3*xs[middle]-sum(xs))
        numerator, denominator = fraction(residual)
        np = Poly(numerator, t)
        dp = Poly(denominator, t)
        leads = np.ground_roots()
        all_roots.update(Q(int(r.p), int(r.q)) for r in leads)
        print(f'SYMBOLIC middle={middle} degree={np.degree()} denominator_degree={dp.degree()} '
              f'rational_roots={leads} factors={factor_list(np)}', flush=True)
        print(f'POLYNOMIAL middle={middle} coefficients={np.all_coeffs()}', flush=True)
        projective_prime = next((
            p for p in primerange(2, 258)
            if residual_numerator(1, 0, middle) % p
            and all(residual_numerator(n, 1, middle) % p for n in range(p))
        ), None)
        print(f'MODULAR middle={middle} projective_prime={projective_prime}', flush=True)
    for root in sorted(all_roots):
        stop_if_requested()
        lift(root, 'RATIONAL ROOT')
    print(f'SUMMARY three middle placements; rational_roots={sorted(all_roots)}', flush=True)


if __name__ == '__main__':
    main()
