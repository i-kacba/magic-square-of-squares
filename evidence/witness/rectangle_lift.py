from fractions import Fraction as Q
from math import isqrt, lcm


def root(value):
    if value < 0:
        return None
    n, d = isqrt(value.numerator), isqrt(value.denominator)
    if n*n == value.numerator and d*d == value.denominator:
        return Q(n, d)
    return None


def add(p, q, coefficients):
    if p is None:
        return q
    if q is None:
        return p
    x, y = p
    u, v = q
    s, t = coefficients
    if x == u:
        if y == -v:
            return None
        m = (3*x*x + 2*s*x + t) / (2*y)
    else:
        m = (v-y)/(u-x)
    z = m*m-s-x-u
    return z, -y-m*(z-x)


def neg(point):
    return point[0], -point[1]


def check_lift(label, point, a, b, scale, roots):
    u, v = point
    assert v*v == (u+roots[0])*(u+roots[1])*(u+roots[2])
    print(f'E {label} u={u} v={v}')
    if not 0 < u < a*b:
        print(f'OUTSIDE {label} fraction={u/(a*b)}')
    x = scale/u
    positive_offsets = (0, a, b, a+b)
    missing_offsets = (-a, -b, -a-b, a-b, b-a)
    known = tuple(root((x+k)/x) for k in positive_offsets)
    assert all(r is not None for r in known)
    missing = tuple(((x+k)/x, root((x+k)/x)) for k in missing_offsets)
    print(f'LIFT {label} x={x} roots={known}')
    for offset, (value, r) in zip(missing_offsets, missing):
        print(f'FIELD {offset} value={value} root={r}')
    if 0 < u < a*b and all(r is not None for _, r in missing):
        offsets = ((a, -a-b, b), (b-a, 0, a-b), (-b, a+b, -a))
        board = [[root((x+k)/x) for k in row] for row in offsets]
        den = lcm(*(r.denominator for row in board for r in row))
        integers = [[int(den*r) for r in row] for row in board]
        squares = [[v*v for v in row] for row in integers]
        assert all(r > 0 for row in integers for r in row)
        assert len({r for row in integers for r in row}) == 9
        lines = list(squares) + list(zip(*squares))
        lines += [[squares[i][i] for i in range(3)], [squares[i][2-i] for i in range(3)]]
        sums = tuple(map(sum, lines))
        assert len(set(sums)) == 1
        print(f'WITNESS {integers} sums={sums}', flush=True)


def main():
    # The Pythagorean triple (728, 54, 730) gives the first three squares.
    x, a = Q(730**2), Q(2*728*54)
    g = Q(48)
    lower, upper = (a/g-g)/2, (a/g+g)/2
    b = lower**2-x
    assert root(x-a) == 674 and root(x+a) == 782
    assert root(x+b) == lower == 795 and root(x+a+b) == upper == 843
    assert 0 < a < b and b != 2*a and x > a+b
    c = a*b*(a+b)
    roots = (b*(a+b), a*(a+b), a*b)
    coeffs = (sum(roots), roots[0]*roots[1]+roots[0]*roots[2]+roots[1]*roots[2])
    o = (Q(0), c)
    p = (c/x, c*782*lower*upper/730**3)
    p2 = add(p, p, coeffs)
    print(f'E O={o} 2P={p2}')
    candidates = (('P', p), ('2P-O', add(p2, neg(o), coeffs)),
                  ('2P+O', add(p2, o, coeffs)))
    for name, point in candidates:
        check_lift(name, point, a, b, c, roots)


if __name__ == '__main__':
    main()
