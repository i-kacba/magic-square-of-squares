"""Eisenstein data w_L = (x-z)+(y-z)omega, N(w_L/2) = u v / 2, u,v = (3r -+ sigma)/2,
for the full magic lines of Bremner's 7-square grid (e = 425 = 5^2*17)."""
import itertools

def fac(n):
    out, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1; n //= p
        p += 1
    if n > 1: out[n] = out.get(n, 0) + 1
    return out

e = 425
for name, (x, y, z) in [("S,E,N (central)", (205, 425, 565)), ("C,E,A (central)", (289, 425, 527)),
                        ("Ea,N,C (broken diagonal)", (373, 565, 289))]:
    print(name)
    for sy, sz in itertools.product((1, -1), repeat=2):
        X, Y, Z = x, sy * y, sz * z
        s = X + Y + Z
        a, b = (X - Z) // 2, (Y - Z) // 2
        N = a * a - a * b + b * b
        u, v = (3 * e - s) // 2, (3 * e + s) // 2
        assert 2 * N == u * v
        f = fac(N)
        split = {p: k for p, k in f.items() if p % 3 == 1}
        inert = {p: k for p, k in f.items() if p % 3 == 2}
        print(f"  signs (+,{sy:+d},{sz:+d}) sigma={s:5d} u={u:5d} v={v:5d} N(w/2)={N} "
              f"split {split} inert {inert} ram3^{f.get(3, 0)}")
