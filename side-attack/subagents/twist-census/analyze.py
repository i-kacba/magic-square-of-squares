#!/usr/bin/env python3
"""Merge completed census shards, verify hits, and count symmetry classes."""

import argparse
import csv
import subprocess
from collections import Counter, defaultdict
from itertools import product
from math import gcd, isqrt, prod
from pathlib import Path

COORDS = ((1, 0), (-1, -1), (0, 1), (-1, 1), (0, 0),
          (1, -1), (0, -1), (1, 1), (-1, 0))
PART_NAMES = [f"c{i}" for i in range(1, 10)]
NAMES = ("i", "ii", "iii", "iv")


def orientations(pattern):
    cells = dict(zip(COORDS, pattern))
    for swap, sx, sy in product((False, True), (-1, 1), (-1, 1)):
        yield tuple(cells[(sx * j, sy * i) if swap else (sx * i, sy * j)]
                    for i, j in COORDS)


def display(pattern):
    return "/".join("".join(map(str, pattern[i:i + 3])) for i in (0, 3, 6))


def squarefree_part(n):
    part, primes = 1, set()
    for p in range(2, isqrt(n) + 1):
        if p * p > n:
            break
        odd = False
        while n % p == 0:
            odd = not odd
            n //= p
        if odd:
            part *= p
            primes.add(p)
    if n > 1:
        part *= n
        primes.add(n)
    return part, primes


def factorization(n):
    if n == 0:
        return "0"
    if abs(n) == 1:
        return str(n)
    output = subprocess.check_output(["factor", "--", str(abs(n))], text=True)
    label, values = output.strip().split(":")
    factors = tuple(int(p) for p in values.split())
    assert int(label) == abs(n) == prod(factors)
    powers = [f"{p}^{e}" if e > 1 else str(p) for p, e in Counter(factors).items()]
    return " * ".join((["-1"] if n < 0 else []) + powers)


def checked_hit(row):
    m, a, b = [int(row[k]) for k in ("m", "a", "b")]
    board = tuple(int(row[k]) for k in PART_NAMES)
    entries = [m + i * a + j * b for i, j in COORDS]
    assert 0 < a < b and a + b < m and gcd(m, a, b) == 1
    assert min(entries) > 0 and len(set(entries)) == 9
    for line in ((0, 1, 2), (3, 4, 5), (6, 7, 8), (0, 3, 6), (1, 4, 7),
                 (2, 5, 8), (0, 4, 8), (2, 4, 6)):
        assert sum(entries[k] for k in line) == 3 * m
    all_primes = set()
    for value, d in zip(entries, board):
        part, primes = squarefree_part(value)
        assert part == d and d * isqrt(value // d) ** 2 == value
        all_primes.update(primes)
    square_count = board.count(1)
    twists = Counter(d for d in board if d > 1)
    best = square_count + max(twists.values(), default=0)
    bits = (best == 9, len(all_primes) <= 2, square_count >= 7, best >= 8)
    flags = sum(int(yes) << i for i, yes in enumerate(bits))
    assert flags and flags == int(row["flags"])
    j = 3 * m**4 - 6 * (a*a + b*b) * m*m - (a*a - b*b)**2
    criteria = [name for name, yes in zip(NAMES, bits) if yes]
    return (m, a, b), board, criteria, j


def parity_report(masks):
    if not masks:
        print("No full single-twist samples for linear or affine parity tests.")
        return
    observed = [sum(v << i for i, v in enumerate(mask)) for mask in sorted(masks)]
    for coeff in range(1, 1 << 9):
        rhs = {(coeff & mask).bit_count() % 2 for mask in observed}
        if len(rhs) == 1:
            value = next(iter(rhs))
            positions = ",".join(str(i + 1) for i in range(9) if (coeff >> i) & 1)
            print(f"Observed parity {value} on cells {positions} ({len(masks)} oriented masks).")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("shards", nargs="+", type=Path)
    args = parser.parse_args()
    hits = {}
    counts = Counter()
    classes = defaultdict(Counter)
    masks = set()
    for shard in args.shards:
        with shard.open(newline="") as stream:
            for row in csv.DictReader(stream, delimiter="\t"):
                triple, board, criteria, j = checked_hit(row)
                assert triple not in hits, f"overlapping shards at {triple}"
                hits[triple] = (board, criteria, j)
                counts.update(criteria)
                if "i" in criteria:
                    d = next((x for x in board if x != 1), 1)
                    mask = tuple(int(x != 1) for x in board)
                    oriented = set(orientations(mask))
                    masks.update(oriented)
                    classes[("D8", min(oriented))][d] += 1
                    complemented = {tuple(1 - x for x in perm) for perm in oriented}
                    classes[("D8+complement", min(oriented | complemented))][d] += 1

    with Path("hits.tsv").open("w", newline="") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(["m", "a", "b", "criteria", *PART_NAMES, "J", "J_factorization"])
        for (m, a, b), (board, criteria, j) in sorted(hits.items()):
            writer.writerow([m, a, b, ",".join(criteria), *board, j, factorization(j)])

    with Path("pattern-classes.tsv").open("w", newline="") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(["symmetries", "canonical_mask", "d", "count"])
        for (symmetries, mask), by_d in sorted(classes.items()):
            for d, count in sorted(by_d.items()):
                writer.writerow([symmetries, display(mask), d if d > 1 else "", count])

    print("Unique hits", len(hits))
    for name in NAMES:
        print(f"Criterion {name}", counts[name])
    for name in ("D8", "D8+complement"):
        print(f"{name} classes", sum(symmetries == name for symmetries, _ in classes))
    parity_report(masks)


if __name__ == "__main__":
    main()
