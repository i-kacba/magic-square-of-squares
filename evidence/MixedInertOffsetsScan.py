"""Scan the normalized positive mixed projection over inert prime fields."""

from math import isqrt


def inert_primes(limit):
    for p in range(3, limit, 4):
        if all(p % d for d in range(3, isqrt(p) + 1, 2)):
            yield p


def candidates(p):
    roots = {}
    for x in range(p):
        roots.setdefault(x * x % p, []).append(x)
    allowed = {d for d in range(p) if (1 + d) % p in roots and (1 - d) % p in roots}
    projections = []
    quartic = []
    for a in sorted(allowed):
        for b in sorted(allowed):
            if (a == 0 and b == 0) or (a + b) % p not in allowed or (a - b) % p not in allowed:
                continue
            c = (a + b) % p
            # Complete the square in the high projection.
            for u in roots.get((1 - a * a) * (1 - c * c) % p, []):
                r = (u - a * c) % p
                t2 = (1 - r * r) % p
                low = b * b + 2 * (2 * r * r - 1) * b * (a - b) + (a - b)**2
                if (low - 4 * r * r * t2) % p:
                    continue
                projections.append((a, b, r))
                if (4 * r**4 - 12 * r**3 - 15 * r * r + 12 * r + 12) % p in roots:
                    quartic.append((a, b, r))
    return projections, quartic


def forced_offsets(points, p):
    offsets = {
        "A": lambda a, b: a,
        "B": lambda a, b: b,
        "A+B": lambda a, b: a + b,
        "A-B": lambda a, b: a - b,
    }
    return ",".join(name for name, value in offsets.items()
                    if all(value(a, b) % p == 0 for a, b, _ in points)) or "-"


if __name__ == "__main__":
    for p in inert_primes(500):
        projections, quartic = candidates(p)
        print(f"{p}: projection={len(projections)} quartic={len(quartic)}"
              f" forced={forced_offsets(projections, p)}"
              f" forced_with_quartic={forced_offsets(quartic, p)}"
              f" examples={quartic[:4]}")
