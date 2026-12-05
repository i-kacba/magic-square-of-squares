"""Search for off-axis rational points with two bounded generating hypotenuses."""

from fractions import Fraction
from math import gcd, isqrt
from sys import argv


OMITTED = {Fraction(24, 25), Fraction(120, 169), Fraction(240, 289)}
PRIMES = (
    7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83,
    103, 107, 127, 131, 139, 151, 163, 167, 179, 191, 199, 211,
)


def offsets(bound):
    rows = {}
    for v in range(2, isqrt(bound) + 1):
        for u in range(1, v):
            h = u * u + v * v
            if h > bound:
                break
            if (u + v) % 2 == 0 or gcd(u, v) != 1:
                continue
            k = Fraction(4 * u * v * (v * v - u * u), h * h)
            if k not in OMITTED:
                rows[k] = (u, v)
    return sorted(rows.items())


def residue_filter(rows, prime):
    # A prime 3 mod 4 cannot divide u²+v² for a primitive pair.
    residues = [
        pow(k.numerator * pow(k.denominator, -1, prime), 2, prime)
        for k, _ in rows
    ]
    by_residue = [0] * prime
    for i, residue in enumerate(residues):
        by_residue[residue] |= 1 << i
    squares = {i * i % prime for i in range(prime)}
    compatible = [0] * prime
    for a in squares:
        for b in squares:
            if (a - b) % prime in squares:
                compatible[a] |= by_residue[b]
    return residues, compatible


def search(bound):
    rows = offsets(bound)
    print("distinct offsets", len(rows), "generating hypotenuse <=", bound, flush=True)
    filters = [residue_filter(rows, prime) for prime in PRIMES]
    checked = 0
    for i, (k, base) in enumerate(rows):
        mask = (1 << i) - 1
        for residues, compatible in filters:
            mask &= compatible[residues[i]]
            if not mask:
                break
        while mask:
            bit = mask & -mask
            mask -= bit
            second, parameter = rows[bit.bit_length() - 1]
            w = second / k
            radicand = w.denominator**2 - w.numerator**2
            root = isqrt(radicand)
            checked += 1
            if root * root == radicand:
                print("off-axis", k, base, second, parameter, w, Fraction(root, w.denominator))
                return
    print("exact survivors checked", checked, "no off-axis ratio", flush=True)


if __name__ == "__main__":
    search(int(argv[1]))
