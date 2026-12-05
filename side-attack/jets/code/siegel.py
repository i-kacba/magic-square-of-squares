#!/usr/bin/env python3
"""Translate a measured jet-rank profile into an (estimated) lower bound for e.

Model of the argument (one prime l at full strength):
  F integer form of degree D in the coordinates (basis: N monomials), vanishing to
  order t at the lift p; board P 7-adically in the residue disc of p, l | a, b, l
  not dividing e, F(P) != 0  ==>  l^t | F(P),  |F(P)| <= ||F||_1 (c e)^D.
  Siegel/Bombieri-Vaaler with the r_t independent jet rows actually imposed
  (pivot rows of the measured profile): log2||F||_inf <= sum_rows log2||row|| / (N-r_t),
  log2||row of order s|| ~ h*s + 2D + log2(N)/2   (h measured: ~3.5 bits/order, <= 4).
  log2 e >= max_t [ t log2 l - log2 N - log2||F||_inf ]/D - log2 c.
Also prints the naive bound t log2 l / D - log2 c (no coefficient cost).
usage: siegel.py summary.json [...]   (or 'model D' synthetic: X|Y|V and D, dimension-count profile)
"""
import json, math, sys

L2_7 = math.log2(7)
C = 4 * math.sqrt(2)  # coordinates <= 4*sqrt(2)*e at a board (type-0 twist)


def bound(piv, N, D, h, ell=7.0, c=C, twopoint=False):
    best = (-1e9, 0)
    r = 0; S = 0.0
    for t in range(1, len(piv) + 1):
        r += piv[t - 1]
        S += piv[t - 1] * (h * (t - 1) + 2 * D + 0.5 * math.log2(N))
        k = N - r
        if k <= 0:
            break
        lf = S / k + math.log2(N)
        val = (t * math.log2(ell) - lf) / D - math.log2(c)
        if val > best[0]:
            best = (val, t, k, lf)
    return best


def synth(model, D):
    chi = {"X": 10240, "Y": 1472, "V": 112}[model]
    L2 = {"X": 8192, "Y": 1024, "V": 64}[model]
    N = chi + L2 * D * (D - 3) // 2 if D >= 4 else None
    piv = []; left = N; t = 0
    while left > 0:
        k = min(t + 1, left); piv.append(k); left -= k; t += 1
    return piv, N


def main():
    args = sys.argv[1:]
    if args and args[0] in ("X", "Y", "V"):
        model = args[0]
        for D in [int(x) for x in args[1:]]:
            piv, N = synth(model, D)
            nu = len(piv) - 1
            for h in (3.5, 4.0):
                b = bound(piv, N, D, h)
                print(f"{model} D={D} N={N} nu_dimcount={nu} ({nu/D:.1f}) h={h}: log10 e >= {b[0]*math.log10(2):.1f} at t={b[1]} (kernel dim {b[2]}); naive {(nu*L2_7/D-math.log2(C))*math.log10(2):.1f}")
        return
    for fn in args:
        d = json.load(open(fn))
        piv = d["pivots_total"]; N = d["dim"]; D = int(d["cmd"].split()[4]); nu = d["nu"]
        for h in (3.5, 4.0):
            b = bound(piv, N, D, h)
            print(f"{fn}: D={D} N={N} nu={nu} ({nu/D:.1f}) h={h}: log10 e >= {b[0]*math.log10(2):.1f} at t={b[1]} (kernel dim {b[2]}, log2||F||_1 {b[3]:.0f}); naive {(nu*L2_7/D-math.log2(C))*math.log10(2):.1f}")


if __name__ == "__main__":
    main()
