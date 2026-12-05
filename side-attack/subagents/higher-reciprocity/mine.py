"""Mine constants and kernels across all eligible primitive configurations."""

import argparse
from collections import Counter
from functools import cache
from math import prod
import gzip
import json
import subprocess
import sys

import numpy as np

from characters import (cross_quartic, gparts, norm, octic, quartic, rational_quartic,
                        redei, redei_parameters, trim_pair)
from modular import report

TARGETS = ("s+", "s-", "d+", "d-")


def values(boards):
    for row in boards:
        yield from row["t"]
        for _, u, v, _, p, q in (row["x"], row["y"]):
            yield from (u, v, p*p + q*q, abs(p*p - 2*p*q - q*q), p*p + 2*p*q - q*q)


def factor_all(boards):
    numbers = sorted(set(values(boards)))
    lines = subprocess.run(["factor"], input="\n".join(map(str, numbers)),
                           capture_output=True, text=True, check=True).stdout.splitlines()
    result = {}
    for line in lines:
        n, tail = line.split(":")
        factors = tuple(Counter(map(int, tail.split())).items())
        assert int(n) == prod(p**v for p, v in factors)
        result[int(n)] = factors
    assert len(result) == len(numbers)
    return result


def valuation(n, p):
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


@cache
def line_data(p, q, center_factors):
    return tuple((l, -p * pow(q, -1, l) % l, v) for l, v in center_factors)


def add_named(result, pattern, suffix, exp):
    for name, value in zip(suffix, exp, strict=True):
        result[pattern + name] = value % 8


def scan_row(row, factor):
    forced, raw = {}, {}
    target_factors = [factor[t] for t in row["t"]]
    lines = (row["x"], row["y"])
    g = []
    real = []
    rd = {"unit": (2, 1, 1, -1, ())}
    norm_gate = True
    corner_gate = True
    for label, (d, lo, hi, k, p, q), other in zip("xy", lines, reversed(lines), strict=True):
        px = line_data(p, q, factor[p*p + q*q])
        z = gparts(px)
        assert norm(z) == p*p + q*q
        g.append(px)
        rd[label + ".G"] = redei_parameters(-1, p, q, factor)
        for sign, a, r in (("-", p - q, lo), ("+", p + q, hi)):
            real.append((label + sign, a, q, label))
            rd[label + sign + ".R"] = redei_parameters(2, a, q, factor)
            deficit = sum(max(0, 2*v - valuation(other[0], ell))
                          for ell, v in factor[r] if ell % 4 == 3)
            forced["corner:" + label + sign] = deficit % 8
            corner_gate &= deficit == 0
        Rplus = (p+q)**2 - 2*q*q
        Rminus = (p-q)**2 - 2*q*q
        assert (quartic((Rplus, 0), px) - quartic((Rminus, 0), px) - quartic((0, 1), px)) % 4 == 0
        assert (octic(Rplus, 0, 0, px) - octic(Rminus, 0, 0, px) - octic(0, 1, 0, px)) % 8 == 0
    for name, t, ft in zip(TARGETS, row["t"], target_factors, strict=True):
        counts = [sum(v for l, v in ft if l % 8 == r) for r in (3, 5)]
        norm_gate &= counts == [0, 0]
        for r, count in zip((3, 5), counts):
            forced[f"inert{r}:{name}"] = count % 8
        assert t % 8 == 1
        forced[f"dyadic:{name}"] = 4 * (((t - 1) // 8) % 2)
        for label, px in zip("xy", g, strict=True):
            trim = tuple(f for f in px if t % f[0])
            a = quartic((t, 0), trim)
            b = rational_quartic(gparts(trim), ft)
            assert a == b, (row, t, trim, gparts(trim), a, b, ft)
            o = octic(t, 0, 0, trim)
            raw[f"Q:{name}/{label}"] = 2 * a
            raw[f"Q:{label}/{name}"] = 2 * b
            raw[f"O:{name}/{label}"] = o
            forced[f"Q^2:{name}/{label}"] = 4 * (a % 2)
            forced[f"O^4:{name}/{label}"] = 4 * (o % 2)
        for label, parameters in rd.items():
            forced[f"Redei:{label}:{name}"] = 4 * redei(parameters, ft)
    for label, px in zip("xy", g, strict=True):
        for plus, minus in ((0, 1), (2, 3)):
            t = row["t"][plus]
            u = row["t"][minus]
            trim = tuple(f for f in px if t % f[0])
            assert trim == tuple(f for f in px if u % f[0])
            assert (raw[f"Q:{TARGETS[plus]}/{label}"] - raw[f"Q:{TARGETS[minus]}/{label}"]
                    - 2 * quartic((-1, 0), trim)) % 8 == 0
            assert (raw[f"O:{TARGETS[plus]}/{label}"] - raw[f"O:{TARGETS[minus]}/{label}"]
                    - octic(-1, 0, 0, trim)) % 8 == 0
    px, py = g
    for label, g_y in (("y", py), ("ybar", tuple((l, l-i, v) for l, i, v in py))):
        fwd, rev, sign = cross_quartic(px, g_y)
        assert (fwd - rev) % 4 == 2 * sign
        raw[f"Q:x/{label}"] = 2 * fwd
        raw[f"Q:{label}/x"] = 2 * rev
        raw[f"Q:sign:x,{label}"] = 4 * sign
        gx, gy = trim_pair(px, g_y)
        for top, bottom, left, right in ((gx, gy, "x", label), (gy, gx, label, "x")):
            a, b = gparts(top)
            for branch in (1, -1):
                raw[f"O:{left}/{right}:{branch:+}"] = octic(a, b, 0, bottom, branch)
    for label, a, b, home in real:
        other = "y" if home == "x" else "x"
        n = a*a - 2*b*b
        trim = tuple(f for f in g[other == "y"] if n % f[0])
        for branch in (1, -1):
            key = f"O:{label}.R/{other}:{branch:+}"
            raw[key] = octic(a, 0, b, trim, branch)
            conj = octic(a, 0, -b, trim, branch)
            assert (raw[key] + conj - octic(n, 0, 0, trim, branch)) % 8 == 0
    return forced, raw, norm_gate, corner_gate


def main(path, output):
    open_data = gzip.open if path.endswith(".gz") else open
    boards = []
    with open_data(path, "rt") as source:
        for line in source:
            row = json.loads(line)
            if row["eligible"]:
                boards.append(row)
    factor = factor_all(boards)
    print(f"Factored {len(factor)} distinct positive integers", file=sys.stderr, flush=True)
    filters = {name: [] for name in ("all", "at_200000", "six", "norm", "norm_and_corner", "both_known_lines_primitive")}
    all_forced, all_raw = [], []
    zero_rows = {}
    for i, row in enumerate(boards):
        forced, raw, norm_gate, corner_gate = scan_row(row, factor)
        assert i == 0 or f_names == list(forced) and r_names == list(raw)
        if i == 0:
            f_names, r_names = list(forced), list(raw)
        all_forced.append(list(forced.values()))
        all_raw.append(list(raw.values()))
        selected = ["all"]
        if row["e"] <= 200_000:
            selected.append("at_200000")
        if sum(r is not None for r in row["roots"]) == 1:
            selected.append("six")
        if norm_gate:
            selected.append("norm")
            if corner_gate:
                selected.append("norm_and_corner")
        if row["x"][3] == row["y"][3] == 1:
            selected.append("both_known_lines_primitive")
        for label in selected:
            filters[label].append(i)
            if not any(forced.values()) and label not in zero_rows:
                zero_rows[label] = row
        if (i + 1) % 10000 == 0:
            print(f"Evaluated {i+1} rows", file=sys.stderr, flush=True)
    forced, raw = np.array(all_forced, dtype=np.uint8), np.array(all_raw, dtype=np.uint8)
    is_quartic = [i for i, name in enumerate(r_names) if name.startswith("Q:")]
    q_names = [r_names[i] for i in is_quartic]
    reports = {}
    for label, indices in filters.items():
        if not indices:
            continue
        print(f"Reducing {label} ({len(indices)} rows)", file=sys.stderr, flush=True)
        f, r = forced[indices], raw[indices]
        reports[label] = dict(forced=report(f, f_names, 8),
                              joint=report(np.hstack((f, r)), f_names + r_names, 8),
                              raw_quartic=report(r[:, is_quartic] // 2, q_names, 4))
    with open(output, "w") as dest:
        json.dump(dict(factored_integers=len(factor), zero_rows=zero_rows, reports=reports), dest, indent=2)
        dest.write("\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", default="boards.jsonl.gz")
    parser.add_argument("--output", default="kernels.json")
    args = parser.parse_args()
    main(args.data, args.output)
