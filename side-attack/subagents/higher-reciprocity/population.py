"""Enumerate all globally primitive pairs of nonzero centered progressions."""

import argparse
from collections import Counter, defaultdict
import gzip
import json
from math import gcd, isqrt

SIGNS = ((1, 1), (-1, -1), (-1, 1), (1, -1))


def progressions(limit):
    groups = defaultdict(dict)
    for p in range(2, isqrt(limit) + 1):
        for q in range(1, min(p - 1, isqrt(limit - p * p)) + 1):
            if (p - q) % 2 == 0 or gcd(p, q) != 1:
                continue
            e0 = p * p + q * q
            lo, hi = abs(p * p - 2 * p * q - q * q), p * p + 2 * p * q - q * q
            d0 = e0 * e0 - lo * lo
            assert d0 > 0 and lo > 0 and hi * hi == e0 * e0 + d0
            for k in range(1, limit // e0 + 1):
                d = k * k * d0
                bucket = groups[k * e0]
                assert d not in bucket
                bucket[d] = [d, k * lo, k * hi, k, p, q]
    return groups


def square_root(t):
    if t <= 0:
        return None
    u = isqrt(t)
    return u if u * u == t else None


def parameters(lo, e, hi):
    k = gcd(lo, e, hi)
    lo, e, hi = lo // k, e // k, hi // k
    u, v = (hi + lo) // 2, (hi - lo) // 2
    if u % 2 == 0:
        u, v = v, u
    p, q = isqrt((e + u) // 2), isqrt((e - u) // 2)
    assert p * p - q * q == u and 2 * p * q == v
    return [k, p, q]


def write_population(limit, path):
    groups = progressions(limit)
    counts = Counter(max_center=limit, centers_with_offsets=len(groups),
                     nonzero_progressions=sum(map(len, groups.values())))
    by_center = set()
    open_data = gzip.open if path.endswith(".gz") else open
    with open_data(path, "wt") as output:
        for e, offsets in sorted(groups.items()):
            keys = sorted(offsets)
            if len(keys) >= 2:
                counts["centers_with_two_offsets"] += 1
            for index, x in enumerate(keys):
                for y in keys[index + 1:]:
                    counts["pairs_before_primitivity"] += 1
                    lx, ly = offsets[x], offsets[y]
                    if gcd(lx[3], ly[3]) != 1:
                        continue
                    counts["primitive_pairs"] += 1
                    m = e * e
                    targets = [m + s * x + r * y for s, r in SIGNS]
                    roots = [square_root(t) for t in targets]
                    cells = {(0, 0): e, (-1, 0): lx[1], (1, 0): lx[2],
                             (0, -1): ly[1], (0, 1): ly[2]}
                    cells.update(zip(SIGNS, roots))
                    complete_outer = {}
                    for fixed in (-1, 1):
                        for line, label in (([(fixed, j) for j in (-1, 0, 1)], f"x{fixed:+}"),
                                            ([(j, fixed) for j in (-1, 0, 1)], f"y{fixed:+}")):
                            triple = [cells[c] for c in line]
                            if all(r is not None for r in triple):
                                complete_outer[label] = parameters(*triple)
                    distinct = len({m, m - x, m + x, m - y, m + y, *targets}) == 9
                    eligible = min(targets) > 0 and distinct
                    if min(targets) <= 0:
                        counts["nonpositive_pairs"] += 1
                    if not distinct:
                        counts["colliding_pairs"] += 1
                    if eligible:
                        by_center.add(e)
                        counts["eligible_pairs"] += 1
                        known = 5 + sum(r is not None for r in roots)
                        counts[f"known_{known}"] += 1
                        if lx[3] == ly[3] == 1:
                            counts["both_known_lines_primitive"] += 1
                        if e <= 200_000:
                            counts["eligible_at_200000"] += 1
                            counts[f"known_{known}_at_200000"] += 1
                        if x + y in offsets:
                            counts["sum_triangles"] += 1
                        if y - x in offsets:
                            counts["difference_triangles"] += 1
                        if complete_outer:
                            counts["rows_with_outer_line"] += 1
                    row = dict(e=e, x=lx, y=ly, t=targets, roots=roots,
                               outer=complete_outer, eligible=eligible)
                    if x + y in offsets:
                        row["sum"] = offsets[x + y]
                    if y - x in offsets:
                        row["difference"] = offsets[y - x]
                    output.write(json.dumps(row, separators=(",", ":")) + "\n")
    counts["eligible_centers"] = len(by_center)
    return dict(sorted(counts.items()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=400_000)
    parser.add_argument("--output", default="boards.jsonl.gz")
    args = parser.parse_args()
    print(json.dumps(write_population(args.limit, args.output), indent=2))
