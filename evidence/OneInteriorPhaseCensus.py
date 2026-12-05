from collections import defaultdict
from itertools import combinations, product
from math import gcd


def canonical(vector):
    return vector if next(value for value in vector if value) > 0 else tuple(-v for v in vector)


def det3(rows):
    (a, b, c), (d, e, f), (g, h, i) = rows
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


def normal(rows):
    z = tuple((-1)**j * det3(tuple(row[:j] + row[j + 1:] for row in rows)) for j in range(4))
    return canonical(tuple(v // gcd(*z) for v in z)) if any(z) else None


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def separates(rows):
    cols = list(zip(*rows))
    return all(map(any, cols)) and len({canonical(c) for c in cols}) == 4


def basis_rank3(rows):
    return any(normal(basis) for basis in combinations(rows, 3))


def coherent_triple(rows):
    return any(
        all(not (min(row[:j] + row[j + 1:]) < 0 < max(row[:j] + row[j + 1:])) for row in rows)
        for j in range(4)
    )


def profile(n):
    return tuple(sorted(map(abs, n)))


def normalized_signed(n):
    return canonical((n[0],) + tuple(sorted(n[1:]))) if n[0] else min(tuple(sorted(n[1:])), tuple(sorted(-v for v in n[1:])))


E = (1, 2, 2, 2)
rows = sorted({canonical(r) for r in product((-1, 0, 1), repeat=4) if r.count(0) <= 1})
d = {2: defaultdict(set), 3: defaultdict(set)}
after_triple = {2: set(), 3: set()}
for B in combinations(rows, 2):
    n = normal((E, *B))
    if not n:
        continue
    allowed = [r for r in rows if dot(r, n) == 0]
    for k in (2, 3):
        if k == 2 and not separates((E, *B)):
            continue
        if k == 3 and not (basis_rank3(allowed) and separates((E, *allowed))):
            continue
        key = profile(n), abs(n[0])
        d[k][key].add(normalized_signed(n))
        plane = [r for r in allowed if not normal((*B, r))] if k == 2 else allowed
        if not coherent_triple(plane):
            after_triple[k].add(key)
print(f"special row scaled to {E}, {len(rows)} binary projective rows")
existing = {(0, 0, 1, 1), (0, 1, 1, 1), (1, 1, 1, 1), (0, 1, 1, 2)}
for k, data in d.items():
    print(f"binary rank {k}, distinct absolute profile and distinguished magnitude pairs: {len(data)}")
    for (p, m), v in sorted(data.items()):
        if p in existing:
            status = "existing phase obstruction"
        elif (p, m) not in after_triple[k]:
            status = "excluded by strict orthant triple"
        else:
            status = "remains in census"
        print(f"  {p}, special magnitude {m}, oriented: {sorted(v)}, {status}")
    remaining = after_triple[k] - {key for key in data if key[0] in existing}
    print(f"  remaining after the two filters: {len(remaining)}")
    if k == 3:
        assert remaining == {((1, 2, 3, 4), 4)}
assert [len(d[k]) for k in (2, 3)] == [28, 4]

