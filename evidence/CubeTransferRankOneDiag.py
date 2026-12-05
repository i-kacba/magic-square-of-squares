"""Degree, timing and planted-root diagnostics for CubeTransferRankOne at large multipliers."""
import sys
import time

sys.argv = [sys.argv[0], "10"]
import CubeTransferRankOne as R

cache = {k: R.mult_x(k) for k in range(1, 11)}
uu = R.pari("-4/5")
for k in [(3, 7, 10), (10, 9, 8), (1, 10, 1), (9, 10, 7)]:
    for t in (("O", "O", "O"), ("T1", "T0", "Tm1")):
        t0 = time.perf_counter()
        F = R.point_x(k[0], t[0], cache) + R.point_x(k[2], t[2], cache) - 2 * R.point_x(k[1], t[1], cache)
        num = R.pari.numerator(F)
        roots = R.pari.nfroots(None, num)
        G = F - R.pari.subst(F, "x", uu)
        planted = uu in list(R.pari.nfroots(None, R.pari.numerator(G)))
        print(k, t, "deg", R.pari.poldegree(num), "digits", len(str(R.pari.content(num))),
              "maxcoeff_digits", max(len(str(c)) for c in R.pari.Vec(num)),
              "roots", list(roots), "planted", planted, "s", round(time.perf_counter() - t0, 3))
