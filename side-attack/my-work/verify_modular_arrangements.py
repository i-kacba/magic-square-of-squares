from collections import Counter
from fractions import Fraction
from itertools import combinations


def multiplicities(lines):
    intersections = set()
    for (a, b, c), (d, e, f) in combinations(lines, 2):
        x, y, z = b*f - c*e, c*d - a*f, a*e - b*d
        intersections.add(frozenset(line for line in lines
                                    if line[0]*x + line[1]*y + line[2]*z == 0))
    return Counter(map(len, intersections))


def numbers(lines):
    count = multiplicities(lines)
    eu = 3 - len(lines) + sum(count[r] * correction for r, correction in
                              [(2, Fraction(1, 4)), (3, Fraction(9, 16)), (4, 1)])
    return tuple(count[r] for r in (2, 3, 4)), (Fraction(len(lines), 2) - 3)**2, eu


entry = [(1, i, j) for i in range(-1, 2) for j in range(-1, 2)]
cuboid = [(x, y, z) for x in range(2) for y in range(2) for z in range(2) if x or y or z]
b3 = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, -1, 0),
      (1, 0, 1), (1, 0, -1), (0, 1, 1), (0, 1, -1)]
b3_other = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, -1, 0),
            (1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1)]
for name, lines in [('entry', entry), ('cuboid', cuboid), ('B3', b3), ('B3 other', b3_other)]:
    print(name, numbers(lines))
for size in range(10):
    hits = Counter()
    for subset in combinations(entry, size):
        _, k2, e = numbers(subset)
        for ratio in (2, 3):
            if e > 0 and k2 == ratio*e:
                hits[ratio] += 1
    if hits:
        print(size, dict(hits))
