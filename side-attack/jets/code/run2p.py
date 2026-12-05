#!/usr/bin/env python3
"""Driver: run jets for one (model, S, D, prime) and summarise.

usage: run.py MODEL SMASK L0 D T NRAND PRIME SEED BLOCKS TT NTH H0 OUTDIR [NPOOL]
H0 = expected dim of V_D (or 0 if unknown).  Blocks '0123'; if '012' is given
(swap-symmetric model) block 01 is taken equal to block 10.
Writes OUTDIR/summary.json.
"""
import json, os, subprocess, sys, time, math

HERE = os.path.dirname(os.path.abspath(__file__))
names = {"0": "00", "1": "11", "2": "10", "3": "01"}
TD = ["a=0", "b=0", "a=b", "a=2b", "2a=b"]


def main():
    (model, smask, l0, D, T, nrand, prime, seed, blocks, TT, nth, h0, outdir) = sys.argv[1:14]
    npool = sys.argv[14] if len(sys.argv) > 14 else "0"
    D, T, h0 = int(D), int(T), int(h0)
    os.makedirs(outdir, exist_ok=True)
    jets = os.environ.get("JETS", os.path.join(HERE, "jets2p"))
    if npool == "0":
        npool = str(max(60, 2 * (9 + 200)))
    cmd = [jets, model, smask, l0, str(D), str(T), nrand, npool, prime, seed, blocks, TT, nth, os.environ.get("FLIP", "0")]
    t0 = time.time()
    p = subprocess.run(cmd, cwd=outdir, capture_output=True, text=True)
    el = time.time() - t0
    if p.returncode != 0:
        print(p.stderr); sys.exit(1)
    res = {"cmd": " ".join(cmd), "seconds": round(el, 1), "blocks": {}, "stderr": p.stderr.strip().splitlines()[:1]}
    cur = None
    for line in p.stdout.splitlines():
        w = line.split()
        if w[0] == "BLOCK":
            cur = w[1]; res["blocks"][cur] = {"rank": int(w[3]), "nrand": int(w[5]), "hidden": int(w[7])}
        elif w[0] == "PIVOTS":
            res["blocks"][w[1]]["pivots"] = [int(x) for x in w[2:]]
        elif w[0] == "NU":
            res["blocks"][w[1]]["nu"] = int(w[2])
    bl = dict(res["blocks"])
    if "10" in bl and "01" not in bl:
        bl["01"] = bl["10"]; res["block01_from_symmetry"] = True
    tot = [0] * (T + 1)
    for b in bl.values():
        for t, c in enumerate(b["pivots"]):
            tot[t] += c
    dim = sum(tot)
    nu = max(t for t in range(T + 1) if tot[t] > 0)
    full_row = [k for k, b in res["blocks"].items() if b["rank"] >= b["nrand"]]
    res.update({"dim": dim, "h0": h0, "nu": nu, "nu_over_D": nu / D, "pivots_total": tot,
                "full_row_rank_blocks": full_row,
                "hidden_total": sum(b["hidden"] for b in bl.values())})
    # dimension-count prediction: largest T with T(T+1)/2 < dim
    pred = int((math.isqrt(8 * dim + 1) - 1) // 2)
    while pred * (pred + 1) // 2 >= dim:
        pred -= 1
    res["nu_dimcount"] = pred
    # profile: dim of V_D cap m^t for t near the top
    suffix = [0] * (T + 2)
    for t in range(T, -1, -1):
        suffix[t] = suffix[t + 1] + tot[t]
    res["dim_cap_m"] = {t: suffix[t] for t in range(max(0, nu - 60), nu + 1)}
    res["jet_defect"] = {t: (t * (t + 1) // 2) - (dim - suffix[t]) for t in range(0, nu + 2)}
    # base-locus test: for thresholds t, min vanishing order along each degenerate line
    rows = []
    for k in bl:
        fn = os.path.join(outdir, f"block{k}.rows")
        if not os.path.exists(fn):
            fn = os.path.join(outdir, "block10.rows")
        with open(fn) as f:
            for line in f:
                v = [int(x) for x in line.split()]
                rows.append((k, v[0], v[1:]))
    base = {}
    for t in range(max(0, nu - 60), nu + 1):
        sel = [r for r in rows if r[1] >= t]
        mins = []
        for d in range(5):
            o = [r[2][d] for r in sel]
            o = [10**9 if x < 0 else x for x in o]
            mins.append(min(o) if o else None)
        base[t] = {TD[d]: (None if mins[d] is None else (">TT" if mins[d] == 10**9 else mins[d])) for d in range(5)}
    res["base_test"] = base
    res["TT"] = int(TT)
    with open(os.path.join(outdir, "summary.json"), "w") as f:
        json.dump(res, f, indent=1)
    print(f"{model} S={smask} D={D} p={prime}: dim={dim} (h0 {h0}) nu={nu} nu/D={nu/D:.2f} "
          f"dimcount={pred} ({pred/D:.2f}) fullrow={full_row} hidden={res['hidden_total']} t={el:.0f}s")
    print("  base test at nu:", base[nu], " at nu-5:", base.get(nu - 5))


if __name__ == "__main__":
    main()
