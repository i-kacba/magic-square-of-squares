from fractions import Fraction as Q
from math import isqrt

from sympy import Poly, factor_list, primerange, symbols

from elliptic_lift import board_info, on_curve, point_add, stop_if_requested


def square_root(q):
    if q < 0:
        return None
    a, b = isqrt(q.numerator), isqrt(q.denominator)
    if a*a == q.numerator and b*b == q.denominator:
        return Q(a, b)
    return None


def polynomials(q):
    u = (q+2)**2+36
    v = 4*(q+2)**2+(q+8)**2
    w = (q+8)**2+36
    return u*u*(q+4)*(q+14), v*v*(q+14), w*w*(q*q-16)


def lift(q):
    if q <= 4:
        print(f'QUOTIENT q={q} boundary_or_outside_real_domain')
        return
    a, b, d = (square_root(q+i) for i in (-4, 4, 14))
    print(f'QUOTIENT q={q} three_square_roots={a,b,d}', flush=True)
    if any(v is None for v in (a, b, d)):
        return
    t = (b-a)/2
    assert t != 0 and t*t+4/(t*t) == q
    w = t*d
    assert w*w == t**4+14*t*t+4
    u, v = t.numerator, t.denominator
    a, b = u**4+2*u*u*v*v+4*v**4, u**4+8*u*u*v*v+4*v**4
    c = Q(6*a*b)
    parents = (
        (Q(-36*u*u*v*v*b), Q(36*u*v*(u*u-2*v*v)*b*b)),
        (Q(12*a*a), Q(36*(u**4-4*v**4)*a*a)),
        (Q(-36*u*u*v*v*a), 36*u*v**3*a*a*w),
    )
    assert all(on_curve(c, p) and p[1] for p in parents)
    assert len({p[1] for p in parents}) > 1
    print(f'CURVE q={q} t={t} w={w} c={c} parents={parents}', flush=True)
    values = tuple(point_add(c, p, p)[0] for p in parents)
    common = 4*(q-4)*(q+4)*(q+14)
    assert values == tuple((u*v)**4*x/common for x in polynomials(q))
    print(f'DOUBLED x={values} residuals={tuple(3*x-sum(values) for x in values)}', flush=True)
    board_info(c, parents, f'JOHNSTONE-SPEARMAN q={q}')


def main():
    stop_if_requested()
    lift(Q(65, 4))
    q = symbols('q')
    numerators = polynomials(q)
    candidate_roots = set()
    for middle in range(3):
        stop_if_requested()
        residual = Poly(3*numerators[middle]-sum(numerators), q)
        roots = residual.ground_roots()
        candidate_roots.update(Q(int(r.p), int(r.q)) for r in roots)
        content, factors = factor_list(residual)
        print(f'RESIDUAL middle={middle} roots={roots} content={content}', flush=True)
        for factor, exponent in factors:
            p = next((p for p in primerange(2, 128)
                      if factor.LC() % p
                      and all(factor.eval(z) % p for z in range(p))), None)
            print(f'FACTOR degree={factor.degree()} exp={exponent} coefficients={factor.all_coeffs()} '
                  f'projective_prime={p}', flush=True)
    for candidate in sorted(candidate_roots):
        stop_if_requested()
        lift(candidate)
    print(f'SUMMARY all rational roots of the three quotient residuals={sorted(candidate_roots)}',
          flush=True)


if __name__ == '__main__':
    main()
