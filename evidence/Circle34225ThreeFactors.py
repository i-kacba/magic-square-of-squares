"""Joint local conditions on the two positive factors of the partner quartic."""
from math import gcd
from Circle34225Local import charts, factors


def candidate_rows():
    for d in (1, 257):
        kernels = [1]
        for p in ([2, 5, 13, 37] if d == 1 else [2, 5, 13, 37, 257]):
            kernels += [k*p for k in kernels]
        for e in kernels:
            yield d, e, d*e // gcd(d, e)**2


def main():
    candidates = set(candidate_rows())
    for p, modulus in ((2, 32), (3, 3), (17, 17), (5, 125)):
        squares = {i*i % modulus for i in range(modulus)}
        classes = {c for _, e, f in candidates for c in (e, f)}
        masks = {c: {c*x % modulus for x in squares} for c in classes}
        found = set()
        for m, n in charts(p, modulus):
            a, b, u, v = factors(m, n)
            found.update((d, e, f) for d, e, f in candidates
                         if d*a*b % modulus in squares and u % modulus in masks[e]
                         and v % modulus in masks[f])
        candidates = found
        print(modulus, len(found), "rows")
    print("surviving (d,e,f)", sorted(candidates))
    assert candidates == {(1, 1, 1), (257, 47545, 185)}


if __name__ == "__main__":
    main()
