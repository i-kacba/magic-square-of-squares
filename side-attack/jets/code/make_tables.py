#!/usr/bin/env python3
"""Build the compact result tables from run directories written by run.py, run2p.py and runq.py.

usage: python3 make_tables.py OUTDIR RUNROOT [RUNROOT ...]
A RUNROOT is a directory containing <model>/p<k>/D<D>/summary.json (run.py), X2p/... (run2p.py)
or p<k>/<name>/D<D>/summary.json (runq.py).  Writes OUTDIR/profiles.tsv, base_test.tsv,
twist_pairs.tsv and multipoint.tsv.  Only numbers are kept (no commands, no paths).
"""
import glob, json, math, os, sys

CUTS = {0, 73, 161, 140, 100, 45, 197, 232}          # the eight cuts (REPORT.md §7.1), as line masks
NOT_ADMISSIBLE = {"q3", "c753_rat", "c753_worst", "c7532_worst"}  # use a 3-adic Q(sqrt-2) pair (§7.2)
PRIMES = {67108859: "p1", 67108837: "p2", 67108777: "q1", 67108753: "q2"}
EMB = {"V": ("V", "-"), "Y": ("Y", "normal"), "X": ("X", "normal"), "YA": ("Y", "radical"), "XA": ("X", "radical")}

def prime_of(d):
    if "prime" in d:
        return int(d["prime"])
    w = d["cmd"].split()
    return int(w[8]) if len(w) > 8 else 0

def main():
    out = sys.argv[1]; roots = sys.argv[2:]
    os.makedirs(out, exist_ok=True)
    prof, base, pairs, multi = [], [], [], []
    for root in roots:
        for f in sorted(glob.glob(os.path.join(root, "*", "p*", "D*", "summary.json"))):
            parts = f.split(os.sep)
            model, ptag, dtag = parts[-4], parts[-3], parts[-2]
            if not dtag[1:].isdigit():
                continue
            d = json.load(open(f)); D = int(dtag[1:])
            if model in EMB:
                surf, emb = EMB[model]
                piv = d["pivots_total"]; nu = d["nu"]; cap = d["dim_cap_m"]
                pv = list(piv)
                while pv and pv[-1] == 0:
                    pv.pop()
                top = ",".join(str(cap.get(str(t), "")) for t in (nu, nu - 1, nu - 2))
                prof.append((surf, emb, D, prime_of(d), d["dim"], nu, d["nu_dimcount"], top, ",".join(map(str, pv))))
                bt = d["base_test"]; ts = sorted(int(t) for t in bt)
                def first(key):
                    ok = [t for t in ts if all(bt[str(s)][key] == ">TT" for s in ts if s >= t)]
                    return min(ok) if ok else "-"
                exc = []
                for t in ts:
                    order = min(s for s in range(t, len(piv)) if piv[s] > 0)
                    for k in ("a=b", "a=2b", "2a=b"):
                        if bt[str(t)][k] != order:
                            exc.append(f"{k}@t={t}:{bt[str(t)][k]}")
                base.append((surf, emb, D, prime_of(d), f"{ts[0]}..{ts[-1]}", first("a=0"), first("b=0"),
                             "same order as the system" if not exc else ";".join(exc)))
            elif model == "X2p":
                flip = ptag  # directory layout X2p/p1/F<mask>/D<D>
        for f in sorted(glob.glob(os.path.join(root, "X2p", "p*", "F*", "D*", "summary.json"))):
            parts = f.split(os.sep); d = json.load(open(f))
            m = int(parts[-3][1:])
            if d["dim"] != {1: 121, 2: 1943}.get(int(parts[-2][1:]), d["dim"]):
                continue  # flip set not Klein-invariant: the symmetry split of jets2p does not apply
            adm = "yes" if (m in CUTS or (255 ^ m) in CUTS) else "no"
            pairs.append((m, int(parts[-2][1:]), prime_of(d), d["dim"], d["nu"], adm))
        for f in sorted(glob.glob(os.path.join(root, "q*", "*", "D*", "summary.json"))) + \
                 sorted(glob.glob(os.path.join(root, "p[12]", "*", "D*", "summary.json"))):
            d = json.load(open(f))
            if "points" not in d or d["hidden"]:
                continue
            cont = sorted(k for k, v in d["base_test"][str(d["nu"])].items() if v == ">TT")
            multi.append((d["name"], d["D"], d["prime"], len(d["points"]), " ".join(d["points"]), d["rank"],
                          d["nu"], d["nu_dimcount"], "no" if d["name"] in NOT_ADMISSIBLE else "yes", ",".join(cont)))
    def w(name, header, rows):
        with open(os.path.join(out, name), "w") as fo:
            fo.write("\t".join(header) + "\n")
            for r in sorted(set(rows), key=lambda r: tuple(str(x).zfill(12) for x in r)):
                fo.write("\t".join(map(str, r)) + "\n")
    w("profiles.tsv", ["surface", "embedding", "D", "prime", "dim", "nu", "dimcount", "kernel_at_nu,nu-1,nu-2", "pivots_by_degree"], prof)
    w("base_test.tsv", ["surface", "embedding", "D", "prime", "t_window", "a=0_contained_from", "b=0_contained_from", "six_other_branches"], base)
    w("twist_pairs.tsv", ["flip_mask(bit L = line L: r-,r0,r+,c-,c0,c+,d1,d2)", "D", "prime", "dim", "nu_two_points", "admissible_twist"], pairs)
    w("multipoint.tsv", ["system", "D", "prime", "points", "points(eta:spins)", "dim", "nu", "dimcount", "admissible_for_eight_primitive", "contained_at_nu"], multi)
    print("profiles", len(prof), "base", len(base), "pairs", len(pairs), "multipoint", len(multi))

if __name__ == "__main__":
    main()
