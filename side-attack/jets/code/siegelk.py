#!/usr/bin/env python3
"""Earlier several-prime estimate (superseded by agreed_table.py; see REPORT.md §7.5, reconciliation).
Several primes, k points.  Naive and Siegel (Bombieri-Vaaler, row height h*s + 2D + log2(N)/2)
log10 bounds for e, from measured k-point profiles (runs_q) or dimension-count profiles.
Gain bits per order: 7 -> log2 7, 5 -> log2 5, 3 -> log2 3, 2 -> 1 (series integral in u/8, 16 | a,b)."""
import json, glob, math, sys
L10 = math.log10(2); C = 4 * math.sqrt(2)
GAIN = {"7": math.log2(7), "75": math.log2(35), "753": math.log2(105), "7532": math.log2(105) + 1}

def N_of(D):
    return {1: 121, 2: 1943, 3: 10139}.get(D, 10240 + 4096 * D * (D - 3))

def synth(D, k):
    N = N_of(D); piv = []; left = N; t = 0
    while left > 0:
        x = min(k * (t + 1), left); piv.append(x); left -= x; t += 1
    return piv, N

def bounds(piv, N, D, G, h=3.5):
    nu = max(t for t, x in enumerate(piv) if x)
    naive = (nu * G / D - math.log2(C)) * L10
    best = -1e9; r = 0; S = 0.0
    for t in range(1, len(piv) + 1):
        r += piv[t - 1]; S += piv[t - 1] * (h * (t - 1) + 2 * D + 0.5 * math.log2(N))
        kdim = N - r
        if kdim <= 0: break
        v = ((t * G - S / kdim - math.log2(N)) / D - math.log2(C)) * L10
        best = max(best, v)
    return nu, naive, best

if __name__ == "__main__":
    print("== measured k-point profiles (runs_q, prime 1)")
    for f in sorted(glob.glob("runs_q/p1/*/D*/summary.json")):
        d = json.load(open(f)); k = len(d["points"]); D = d["D"]
        if d["hidden"]:
            continue
        G = {1: "7", 2: "75", 3: "75", 4: "753", 5: "753", 6: "7532"}[k]
        if d["name"] == "q3": G = "75"  # p + (q3, q3bar): primes 7,3 -> use 7*3
        g = GAIN[G] if d["name"] != "q3" else math.log2(21)
        nu, nv, sg = bounds(d["pivots"], d["rank"], D, g)
        print(f"  {d['name']:12s} D={D} k={k} primes={G if d['name']!='q3' else '73'} nu={nu} naive={nv:.1f} siegel={sg:.1f}")
    print("== dimension-count profiles")
    cases = [("7", 1, "type-0"), ("7", 2, "all types"), ("75", 2, "type-0, rational q5"), ("75", 3, "type-0 worst"),
             ("75", 4, "all types worst"), ("753", 5, "type-0 worst"), ("753", 6, "all types worst"),
             ("7532", 6, "type-0 worst"), ("7532", 7, "all types worst"), ("7532", 1, "all lifts coincide (best)")]
    print("primes | k | case | " + " | ".join(f"D={D} naive/Siegel" for D in (2, 3, 4, 5, 100)))
    for G, k, lab in cases:
        cells = []
        for D in (2, 3, 4, 5, 100):
            piv, N = synth(D, k); nu, nv, sg = bounds(piv, N, D, GAIN[G])
            cells.append(f"{nv:.0f}/{sg:.1f}")
        print(f"{G} | {k} | {lab} | " + " | ".join(cells))
