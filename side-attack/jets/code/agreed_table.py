#!/usr/bin/env python3
"""One translation table for several primes (REPORT.md §7.5).

Uses the referee's Bombieri-Vaaler estimate (../referee/estimates.py: Cauchy row heights, and the raw
3.5-bit row model) with the agreed worst-case numbers r of distinct geometric points.  Entries are
log10 of a threshold for e that holds only off the zero locus of the (unknown) short form.
Run from code/:  python3 agreed_table.py
"""
import importlib.util, os
HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("est", os.path.join(HERE, "..", "referee", "estimates.py"))
est = importlib.util.module_from_spec(spec); spec.loader.exec_module(est)
est.N[2] = 1943          # exact dimension of V_2 on X (REPORT.md §4)

ROWS = [("7", 7, "type-0", 1), ("7", 7, "all 8 twists", 2),
        ("7,5", 35, "type-0, rational distinct marks", 2), ("7,5", 35, "type-0, worst", 3),
        ("7,5", 35, "all, worst", 4), ("7,5,3", 105, "type-0, worst", 4), ("7,5,3", 105, "all, worst", 5),
        ("7,5,3,2", 210, "type-0, worst", 5), ("7,5,3,2", 210, "all, worst", 6)]
print("primes | coverage | r | D=2 | D=3 | D=4 | D=5 | limit   (Cauchy, raw 3.5-bit in brackets)")
for primes, M, cov, r in ROWS:
    cells = []
    for d in (2, 3, 4, 5):
        c = est.equal_order(d, r, M, True)[0]; raw = est.equal_order(d, r, M, False)[0]
        cells.append(f"{c:.2f} ({raw:.2f})")
    lim = f"{est.asymptotic(r, M, True)[0]:.2f} ({est.asymptotic(r, M, False)[0]:.2f})"
    print(f"{primes} | {cov} | {r} | " + " | ".join(cells) + f" | {lim}")
