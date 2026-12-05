#!/usr/bin/env python3
"""Driver for jetsq (multi-point profiles, REPORT.md §7.3-7.4).  usage:
runq.py NAME D T NRAND PRIMEIDX TT NTH OUTROOT point1 point2 ...
point = 'ETA9:SHEET8' with + and - characters, e.g. '+++++++++:++++++++'.
"""
import json, os, subprocess, sys, math, time
HERE = os.path.dirname(os.path.abspath(__file__))
PRIMES = [(67108777, 31856090, 18386125), (67108753, 21686951, 6518943)]
DIRS = ["a=0", "b=0", "a=b", "a=-b", "a=2b", "a=-2b", "2a=b", "2a=-b"]
N1 = {1: 121, 2: 1943, 3: 10139, 4: 26624}

def main():
    name, D, T, nrand, pidx, TT, nth, outroot = sys.argv[1:9]
    pts = sys.argv[9:]
    D, T, TT = int(D), int(T), int(TT)
    P, s2, s1 = PRIMES[int(pidx)]
    out = os.path.join(outroot, f"p{int(pidx)+1}", name, f"D{D}")
    os.makedirs(out, exist_ok=True)
    with open(os.path.join(out, "points.txt"), "w") as f:
        for pt in pts:
            eta, sh = pt.split(":")
            f.write(" ".join("1" if c == "+" else "-1" for c in eta) + " " + " ".join("1" if c == "+" else "-1" for c in sh) + "\n")
    cmd = [os.path.join(HERE, "jetsq"), "255", str(D), str(T), nrand, "300", str(P), str(s2), str(s1), "7", str(TT), nth, "points.txt"]
    t0 = time.time()
    p = subprocess.run(cmd, cwd=out, capture_output=True, text=True)
    if p.returncode:
        print(p.stderr); sys.exit(1)
    lines = p.stdout.split("\n")
    w = lines[0].split(); rank, nr, hidden, nu = int(w[1]), int(w[3]), int(w[5]), int(w[7])
    piv = [int(x) for x in lines[1].split()[1:]]
    k = len(pts)
    # dimension count for k points: largest t with k t(t+1)/2 < dim
    tdc = 0
    while k * (tdc + 1) * (tdc + 2) // 2 < rank:
        tdc += 1
    rows = [[int(x) for x in l.split()] for l in open(os.path.join(out, "rows.txt"))]
    base = {}
    for t in range(max(0, nu - 12), nu + 1):
        sel = [r for r in rows if r[0] >= t]
        res = {}
        for pi in range(k):
            for d in range(8):
                o = [r[1 + pi * 8 + d] for r in sel]
                o = [10**9 if x < 0 else x for x in o]
                m = min(o) if o else None
                res[f"q{pi}:{DIRS[d]}"] = (">TT" if m == 10**9 else m)
        base[t] = res
    summ = {"name": name, "D": D, "prime": P, "points": pts, "rank": rank, "nrand": nr, "hidden": hidden,
            "nu": nu, "nu_over_D": nu / D, "nu_dimcount": tdc, "pivots": piv, "base_test": base,
            "seconds": round(time.time() - t0, 1), "full_row": rank >= nr}
    json.dump(summ, open(os.path.join(out, "summary.json"), "w"), indent=1)
    cont = {kk: v for kk, v in base[nu].items() if v == ">TT"}
    print(f"{name:14s} D={D} p={P} k={k} dim={rank} nu={nu} ({nu/D:.1f}) dimcount_k={tdc} 1pt={N1.get(D)} hidden={hidden} fullrow={rank>=nr} "
          f"t={summ['seconds']}s contained@nu: {sorted(cont)}")

if __name__ == "__main__":
    main()
