"""Summaries of the analysed zoo (JSONL from analyze.py).

usage: python3 summarize.py zoo.jsonl [--exhaustive N_tri N_line]
Prints markdown tables: counts by degree/sign/source, growth with max entry, the theorem
conclusions (holds / fails, with extremal members), marked ranks, phase ranks.
"""
import sys, json, math
from collections import Counter, defaultdict

rows = [json.loads(l) for l in open(sys.argv[1])]
args = sys.argv[2:]
Ntri = Nline = None
if "--exhaustive" in args:
    i = args.index("--exhaustive"); Ntri, Nline = int(args[i + 1]), int(args[i + 2])

for r in rows:
    r["maxabs"] = max(abs(c) for c in r["cells"])
    r["nsq"] = r["nsquares_scaled"]

def tab(header, data):
    print("| " + " | ".join(header) + " |")
    print("|" + "---|" * len(header))
    for d in data:
        print("| " + " | ".join(str(x) for x in d) + " |")
    print()

print(f"Members: {len(rows)}\n")
c = Counter((r["degree"], r["positive"], r["nsq"]) for r in rows)
tab(["degree", "positive", "max cells in one class", "members"], [(k[0], k[1], k[2], v) for k, v in sorted(c.items())])

if Ntri:
    print(f"Growth (exhaustive part: max|entry| <= {Nline}; non-collinear classes also to {Ntri})\n")
    data = []
    for N in [10**2, 10**3, 10**4, 10**5, 10**6, Nline, 10**7, Ntri]:
        sel = [r for r in rows if r["maxabs"] <= N]
        data.append((f"{N:.2e}", sum(1 for r in sel if r["degree"] <= 4), sum(1 for r in sel if r["degree"] <= 4 and r["positive"]),
                     sum(1 for r in sel if r["degree"] == 8), sum(1 for r in sel if r["degree"] == 8 and r["positive"]),
                     sum(1 for r in sel if r["degree"] == 8 and r["positive"] and r["nsq"] >= 6)))
    tab(["max abs entry N (complete for all classes up to %d; above that complete only when some 3-cell class is non-collinear)" % Nline, "deg<=4 all", "deg<=4 positive", "deg 8 all", "deg 8 positive", "deg 8 positive with >=6 squares"], data)

pos = [r for r in rows if r["positive"]]
print("Theorem conclusions on positive members (the rational statements read literally)\n")
keys = [("Z1_e7_lt_11ab2", "e^7 < 11(ab)^2"), ("Z2_e_lt_u4", "e < u^4"), ("Z3_ab_lt_e4_4", "ab < e^4/4"),
        ("Z4_steps_ge_T", "both steps >= T(e) ~ 2 sqrt2 e^1.5"), ("F_ge_1_rational_conclusion", "-F >= 1 (mixed difference)"),
        ("A2_24_divides_steps", "24 | a, b"), ("A3_rat_all_split", "all primes of m are 1 mod 4")]
data = []
for k, name in keys:
    for grp, sel in (("<=5 squares", [r for r in pos if r["nsq"] <= 5]), (">=6 squares", [r for r in pos if r["nsq"] >= 6])):
        cnt = Counter(r.get(k) for r in sel)
        data.append((name, grp, cnt.get(True, 0), cnt.get(False, 0)))
for grp, sel in (("<=5 squares", [r for r in pos if r["nsq"] <= 5]), (">=6 squares", [r for r in pos if r["nsq"] >= 6])):
    data.append(("all nine cells prime to 6", grp, sum(1 for r in sel if r["A1_cells_div_by_2_or_3"] == 0), sum(1 for r in sel if r["A1_cells_div_by_2_or_3"] > 0)))
    data.append((">= 3 primes 1 mod 4 in m", grp, sum(1 for r in sel if r["A3_rat_split_count"] >= 3), sum(1 for r in sel if r["A3_rat_split_count"] < 3)))
    data.append((">= 3 prime ideals of K over m split in K(i)", grp, sum(1 for r in sel if r["A3_ideal_split_in_Ki"] >= 3), sum(1 for r in sel if r["A3_ideal_split_in_Ki"] < 3)))
    data.append((">= 6 rational primes divide the roots", grp, sum(1 for r in sel if r["A4_rat_primes_of_roots"] >= 6), sum(1 for r in sel if r["A4_rat_primes_of_roots"] < 6)))
    data.append(("centre floor e >= 65", grp, sum(1 for r in sel if r["m"] >= 4225), sum(1 for r in sel if r["m"] < 4225)))
tab(["conclusion", "members", "holds", "fails"], data)

print("Marked ranks (rank over K of the three marks on E_D, E_S; sorted pair)\n")
c = Counter((tuple(sorted((r["marks"]["D"]["rank"], r["marks"]["S"]["rank"]))), r["positive"], r["degree"]) for r in rows)
tab(["ranks", "positive", "degree", "members"], [(k[0], k[1], k[2], v) for k, v in sorted(c.items())])

ph = [r for r in rows if "phase_rank" in r]
if ph:
    print("Gaussian phase rank (computed subset)\n")
    c = Counter((r["phase_rank"], r["degree"], r["positive"]) for r in ph)
    tab(["phase rank", "degree", "positive", "members"], [(k[0], k[1], k[2], v) for k, v in sorted(c.items())])

print("Extremal members (positive): exponent quantities\n")
def ex(r):
    e = math.sqrt(r["m"])
    offs = [abs(r["S"]), abs(r["D"]), abs(r["S"]) + abs(r["D"]), abs(abs(r["S"]) - abs(r["D"]))]
    return {"step_exp": math.log(min(abs(r["S"]), abs(r["D"]))) / math.log(e) if e > 1 else None,
            "u_exp": math.log(math.sqrt(r["u2"])) / math.log(e) if e > 1 else None,
            "ab_exp": math.log(abs(r["S"] * r["D"])) / math.log(e) if e > 1 else None}
data = []
for r in pos:
    if r["m"] <= 1:
        continue
    q = ex(r); r.update(q)
for name, key, rev in (("smallest min-step exponent log|step|/log e (rational full boards: >= 1.5)", "step_exp", False),
                       ("smallest u exponent log u/log e (rational: > 1/4)", "u_exp", False),
                       ("smallest ab exponent log|ab|/log e (rational: > 3.5 - log(11)/(2 log e))", "ab_exp", False)):
    for grp, sel in (("<=5 squares", [r for r in pos if r["nsq"] <= 5 and r.get(key) is not None]), (">=6 squares", [r for r in pos if r["nsq"] >= 6 and r.get(key) is not None])):
        best = sorted(sel, key=lambda r: r[key])[:3]
        for b in best:
            data.append((name, grp, f"{b[key]:.3f}", b["m"], b["S"], b["D"], b["degree"], b["nsq"]))
tab(["quantity", "members", "value", "m", "S", "D", "degree", "max class size"], data)
