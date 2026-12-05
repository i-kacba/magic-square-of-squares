"""Count signatures passing the stated physical filters, preserving both pairs."""
from collections import Counter
from itertools import combinations, permutations, product


def project(v):
    return min(v, tuple(-x for x in v))


columns = sorted({project(v) for v in product((-1, 0, 1), repeat=4) if any(v)})
index = {v: i for i, v in enumerate(columns)}
axes = [v for v in columns if 0 not in v]
stars = [sum(1 << i for i, x in enumerate(v) if x == 0) for v in columns]
compatible = [sum(1 << k for k, s in enumerate(axes)
                  if all(x in (0, t) for x, t in zip(v, s)) or
                  all(x in (0, -t) for x, t in zip(v, s)))
              for v in columns]


def determinant(c):
    total = 0
    for perm in permutations(range(4)):
        parity = sum(perm[i] > perm[j] for i, j in combinations(range(4), 2))
        term = (-1) ** parity
        for j, i in enumerate(perm):
            term *= columns[c[j]][i]
        total += term
    return total


def classify(c):
    a, b, d, f = (stars[k] for k in c)
    if a & (b | d | f) or b & (d | f) or d & f:
        return "repeated star in row", ""
    if not (a | b | d | f):
        det = abs(determinant(c))
        return ("accepted", f"all-unit det {det}") if det % 3 else ("all-unit deficient rank", "")
    masks = [compatible[k] for k in c]
    if masks[0] & masks[1] & masks[2] & masks[3]:
        return "four compatible", ""
    for i, j, k in combinations(range(4), 3):
        if masks[i] & masks[j] & masks[k] and (stars[c[i]] | stars[c[j]] | stars[c[k]]) != 15:
            return "compatible triple with a full row", ""
    collision = max(mask.bit_count() for mask in (a, b, d, f)) > 1
    return "accepted", ("mixed, shared column" if collision else "mixed, separate columns")


def generators():
    for i in range(3):
        def flip(v):
            return tuple(-x if k == i else x for k, x in enumerate(v))
        yield [index[project(flip(v))] for v in columns]
    for i in range(3):
        def swap(v):
            v = list(v)
            v[i], v[i+1] = v[i+1], v[i]
            return tuple(v)
        yield [index[project(swap(v))] for v in columns]


def transport(c, perm):
    return tuple(sorted((perm[c[0]], perm[c[1]])) + sorted((perm[c[2]], perm[c[3]])))


def orbit(c, transforms):
    reached = {c}
    todo = [c]
    while todo:
        current = todo.pop()
        for perm in transforms:
            other = transport(current, perm)
            if other not in reached:
                reached.add(other)
                todo.append(other)
    return reached


def main():
    pairs = list(combinations(range(len(columns)), 2))
    transforms = list(generators())
    counts, orbits, shapes = Counter(), Counter(), Counter()
    parallel_rows = Counter()
    seen = set()
    for a, b in pairs:
        for c, d in pairs:
            if a in (c, d) or b in (c, d):
                continue
            signature = a, b, c, d
            reason, family = classify(signature)
            counts[reason] += 1
            if reason != "accepted":
                continue
            shapes[family] += 1
            if signature in seen:
                continue
            switches = orbit(signature, transforms)
            assert not seen.intersection(switches)
            assert all(classify(row) == (reason, family) for row in switches)
            seen.update(switches)
            orbits[family] += 1
            rows = list(zip(*(columns[k] for k in signature)))
            kinds = {"starred" if 0 in left else "full"
                     for left, right in combinations(rows, 2)
                     if project(left) == project(right)}
            for kind in kinds:
                parallel_rows[kind] += 1
            if family.startswith("all-unit"):
                assert not kinds
                enc = ["".join("+" if x == 1 else "-" for x in columns[k]) for k in signature]
                print("unit representative:", " ".join(enc[:2]), "|", " ".join(enc[2:]),
                      family, "orbit size", len(switches))
    assert len(columns) == 40 and len(axes) == 8
    assert sum(counts.values()) == 780 * 703
    assert counts["accepted"] == len(seen) == sum(shapes.values())
    print("Nonzero projective columns:", len(columns))
    print("Corner/edge signatures before filters:", sum(counts.values()))
    for reason, count in sorted(counts.items()):
        print(f"{reason}: {count}")
    for family, count in sorted(shapes.items()):
        print(f"{family}: {count} signatures in {orbits[family]} switching classes")
    print("Total switching classes:", sum(orbits.values()))
    for kind, count in sorted(parallel_rows.items()):
        print(f"Classes with proportional {kind} rows (overlap allowed): {count}")


if __name__ == "__main__":
    main()
