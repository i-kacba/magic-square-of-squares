"""Search the conic under the quaternion squaring map by slope height."""
from itertools import chain, product
from math import gcd, isqrt
from sys import argv

def add(x, y):
    return x[0] + y[0], x[1] + y[1]

def neg(x):
    return -x[0], -x[1]

def mul(x, y):
    return x[0] * y[0] + 3 * x[1] * y[1], x[0] * y[1] + x[1] * y[0]

def intsqrt(n):
    if n < 0:
        return None
    r = isqrt(n)
    return r if r * r == n else None

def root(x):
    a, b = x
    if b == 0:
        t = intsqrt(a)
        if t is not None:
            return t, 0
        if a % 3 == 0 and (t := intsqrt(a // 3)) is not None:
            return 0, t
        return None
    n = intsqrt(a * a - 3 * b * b)
    if n is None:
        return None
    for sign in (1, -1):
        m = a + sign * n
        if m % 2:
            continue
        r = intsqrt(m // 2)
        if r and b % (2 * r) == 0:
            s = b // (2 * r)
            if mul((r, s), (r, s)) == x:
                return r, s
    return None

def coords(a, b, c):
    u2 = mul((a, b), (a, b))
    t = add((c * c, 0), u2)
    s = mul((2, 1), t)
    p = mul((1, 1), add((c * c, 0), neg(u2)))
    q = mul((1, 1), (2 * a * c, 2 * b * c))
    return add(s, p), add(t, q), add(s, neg(p)), add(t, neg(q))

def rank(values):
    independent = [(1, 0)]
    for v in values:
        if not any(root(mul(v, u)) is not None for u in independent):
            independent += [mul(v, u) for u in independent]
    return len(independent).bit_length() - 1

def generic(values):
    w, x, y, z = values
    p, q = add(w, neg(y)), add(x, neg(z))
    s, t = add(w, y), add(x, z)
    diagonal_roots = (add(p, q), add(s, neg(t)), add(p, neg(q)))
    diagonal = [mul(r, r) for r in diagonal_roots]
    off_diagonal = [
        mul((4, 0), add(mul(x,y), mul(w,z))),
        mul((4, 0), add(mul(x,z), mul(w,y))),
        mul((4, 0), add(mul(y,z), mul(w,x))),
    ]
    cross = root(mul(mul(w,x),mul(y,z)))
    if cross is None:
        return (0,0) not in diagonal and len(set(diagonal)) == len(set(off_diagonal)) == 3
    shift = mul((8, 0), cross)
    squares = diagonal + [add(v,d) for v in off_diagonal for d in (shift,neg(shift))]
    return (0,0) not in squares and len(set(squares)) == 9

def shell(h):
    full, interior, denominators = range(-h,h+1), range(1-h,h), range(1,h+1)
    return chain(
        product((-h,h), full, denominators),
        product(interior, (-h,h), denominators),
        product(interior, interior, (h,)),
    )

if __name__ == "__main__":
    limit = int(argv[1])
    best = 4
    for h in range(1, limit+1):
        for a,b,c in shell(h):
            if gcd(a,b,c)!=1:
                continue
            values = coords(a,b,c)
            if (0,0) in values:
                continue  # Zero quaternion coordinates force repeated matrix squares.
            z = values[-1]
            r = rank([mul(x,z) for x in values[:-1]])
            if r < best and generic(values):
                best = r
                print(f"slope {(a,b,c)} quaternion squares {values}, field degree {2**(r+1)}",flush=True)
                if best == 1:
                    break
        if best == 1:
            break
    print(f"stopped at H={h} best_degree={2**(best+1)}")
