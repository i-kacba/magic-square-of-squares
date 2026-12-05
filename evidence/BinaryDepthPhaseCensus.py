from collections import Counter
from itertools import combinations, product
from math import gcd


def canonical(vector):
    return vector if next(value for value in vector if value) > 0 else tuple(-v for v in vector)


def det3(rows):
    (a, b, c), (d, e, f), (g, h, i) = rows
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


def profile(normal):
    values = tuple(sorted(map(abs, normal)))
    return tuple(value // gcd(*values) for value in values)


def separates(rows):
    columns = list(zip(*rows))
    return all(map(any, columns)) and len({canonical(column) for column in columns}) == 4


rows = sorted({canonical(row) for row in product((-1, 0, 1), repeat=4) if row.count(0) <= 1})
normals = set()
for basis in combinations(rows, 3):
    cofactors = tuple(
        (-1)**j * det3(tuple(row[:j] + row[j + 1:] for row in basis))
        for j in range(4)
    )
    if any(cofactors):
        divisor = gcd(*cofactors)
        normals.add(canonical(tuple(value // divisor for value in cofactors)))

histogram = Counter()
examples = {}
for normal in sorted(normals):
    supported = [row for row in rows if sum(a*b for a, b in zip(row, normal)) == 0]
    if len(supported) >= 4 and separates(supported):
        key = profile(normal), len(supported)
        histogram[key] += 1
        examples[key] = (normal, supported)
print(f"canonical ternary rows: {len(rows)}, primitive rank-three normals up to sign: {len(normals)}")
for key, count in sorted(histogram.items()):
    print(f"profile={key[0]}, types={key[1]}, normals={count}, example={examples[key]}")
assert {key[0] for key in histogram} == {(0, 1, 1, 1), (0, 1, 1, 2), (1, 1, 2, 2)}
assert all(k[1] == 4 for k in histogram if k[0] == (1, 1, 2, 2))

