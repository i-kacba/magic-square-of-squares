"""Markdown tables for REPORT section 4 from the analysed zoo.

usage: python3 tables.py zoo_exhaustive.jsonl zoo_heavy.jsonl sixcat30.jsonl sixcat_sample_heavy.jsonl
"""
import sys, json, math
from collections import Counter

ex = [json.loads(l) for l in open(sys.argv[1])]
heavy = {(r['m'], r['S'], r['D']): r for r in (json.loads(l) for l in open(sys.argv[2]))}
cat = [json.loads(l) for l in open(sys.argv[3])]
cath = [json.loads(l) for l in open(sys.argv[4])] if len(sys.argv) > 4 else []

def lvl(r):
    p = r['tag'].split()
    return p[1] if len(p) > 1 else '?'

for r in ex:
    r['maxabs'] = max(abs(c) for c in r['cells'])
    r['ph'] = heavy.get((r['m'], r['S'], r['D']), {}).get('phase_rank')

print("### 4.1 Degree ≤ 4 members with rational entries (exhaustive zoo)\n")
print("| m | S | D | squarefree parts (cells i,j = -1,0,1) | field K | positive | squares | phase rank | marks |")
print("|---|---|---|---|---|---|---|---|---|")
for r in sorted([r for r in ex if r['degree'] <= 4], key=lambda r: r['maxabs']):
    print(f"| {r['m']} | {r['S']} | {r['D']} | {r['sf']} | Q({', '.join('√' + str(g) for g in r['field_gens'])}) | {r['positive']} | {r['nsquares_scaled']} | {r['ph']} | ({r['marks']['D']['rank']},{r['marks']['S']['rank']}) |")
print()

print("### 4.2 Counts\n")
c = Counter((r['degree'], r['positive'], lvl(r)) for r in ex)
print("| degree | positive | exhaustiveness of its range | members |\n|---|---|---|---|")
for k, v in sorted(c.items()):
    print(f"| {k[0]} | {k[1]} | {k[2]} | {v} |")
print()
print("Growth (members with max |entry| ≤ N; complete for N ≤ 8.39·10⁶, complete for non-collinear dominant class above):\n")
print("| N | degree ≤ 4 (positive) | degree 8 (positive) | degree 8 positive with ≥ 6 squares |\n|---|---|---|---|")
for N in [10**3, 10**4, 10**5, 10**6, 8388608, 10**7, 67108864]:
    sel = [r for r in ex if r['maxabs'] <= N]
    a = sum(1 for r in sel if r['degree'] <= 4); ap = sum(1 for r in sel if r['degree'] <= 4 and r['positive'])
    b = sum(1 for r in sel if r['degree'] == 8); bp = sum(1 for r in sel if r['degree'] == 8 and r['positive'])
    b6 = sum(1 for r in sel if r['degree'] == 8 and r['positive'] and r['nsquares_scaled'] >= 6)
    print(f"| {N:.3g} | {a} ({ap}) | {b} ({bp}) | {b6} |")
print()

print("### 4.3 Theorem conclusions on positive members\n")
def stats(rows, name):
    out = []
    keys = [("Z0 e ≥ 65", lambda r: r['m'] >= 4225), ("Z1 e⁷ < 11(ab)²", lambda r: r['Z1_e7_lt_11ab2']),
            ("Z2 e < u⁴", lambda r: r['Z2_e_lt_u4']), ("Z3 ab < e⁴/4", lambda r: r['Z3_ab_lt_e4_4']),
            ("Z4 steps ≥ T(e)", lambda r: r['Z4_steps_ge_T']), ("Z5 −F ≥ 1", lambda r: r.get('F_ge_1_rational_conclusion')),
            ("A1 cells prime to 6", lambda r: r['A1_cells_div_by_2_or_3'] == 0), ("A2 24 divides a, b", lambda r: r['A2_24_divides_steps']),
            ("A3 rational: ≥ 3 primes, all 1 mod 4", lambda r: r['A3_rat_all_split'] and r['A3_rat_split_count'] >= 3),
            ("A3 ideal: ≥ 3 primes of K over m split in K(i)", lambda r: r['A3_ideal_split_in_Ki'] >= 3),
            ("A4 rational: ≥ 6 primes in the roots", lambda r: r['A4_rat_primes_of_roots'] >= 6),
            ("M not (≤2, ≤2)", lambda r: max(r['marks']['D']['rank'], r['marks']['S']['rank']) >= 3),
            ("M each axis ≥ 2", lambda r: min(r['marks']['D']['rank'], r['marks']['S']['rank']) >= 2)]
    for k, f in keys:
        v = [f(r) for r in rows]
        out.append((k, name, sum(1 for x in v if x), sum(1 for x in v if x is False)))
    return out
pos = [r for r in ex if r['positive']]
rows = stats([r for r in pos if r['nsquares_scaled'] <= 5], "exhaustive zoo, ≤ 5 squares") + \
       stats([r for r in pos if r['nsquares_scaled'] >= 6], "exhaustive zoo, ≥ 6 squares") + \
       stats([r for r in cat if r['positive']], "six-square catalogue")
print("| conclusion | members | holds | fails |\n|---|---|---|---|")
for k, n, h, f in sorted(rows, key=lambda x: x[0]):
    print(f"| {k} | {n} | {h} | {f} |")
print()
print("Phase rank (computed subsets):\n")
print("| subset | rank 1 | rank 2 | rank 3 | rank 4 |\n|---|---|---|---|---|")
for name, rows_ in (("exhaustive zoo, degree ≤ 4 or positive with max entry ≤ 10⁶", [h for h in heavy.values()]),
                    ("six-square catalogue, random 1 500", cath)):
    c = Counter(r.get('phase_rank') for r in rows_)
    print(f"| {name} | {c.get(1,0)} | {c.get(2,0)} | {c.get(3,0)} | {c.get(4,0)} |")
print()
r2 = [h for h in list(heavy.values()) + cath if h.get('phase_rank') is not None and h['phase_rank'] <= 2]
print("Members with phase rank ≤ 2 and whether √3 ∈ K:", Counter((h['phase_rank'], (3 in h['field_gens'] or any(g % 3 == 0 and g // 3 in h['field_gens'] for g in h['field_gens'])), tuple(sorted(h['field_gens']))[:3] if len(r2) < 12 else None) for h in r2))
print()
print("Marked ranks:\n")
c = Counter((tuple(sorted((r['marks']['D']['rank'], r['marks']['S']['rank']))), 'exhaustive') for r in ex) + Counter((tuple(sorted((r['marks']['D']['rank'], r['marks']['S']['rank']))), 'catalogue') for r in cat)
print("| marked ranks | source | members |\n|---|---|---|")
for k, v in sorted(c.items()):
    print(f"| {k[0]} | {k[1]} | {v} |")
print()

print("### 4.4 Extremal positive members (most violated size conclusions)\n")
print("| quantity | value | m | S | D | squares | degree | source |\n|---|---|---|---|---|---|---|---|")
allpos = [dict(r, src='exhaustive') for r in pos] + [dict(r, src='catalogue') for r in cat if r['positive']]
for r in allpos:
    e = math.sqrt(r['m'])
    r['stepexp'] = math.log(min(abs(r['S']), abs(r['D']))) / math.log(e) if e > 1 else 9
    r['uexp'] = math.log(math.sqrt(r['u2'])) / math.log(e) if e > 1 else 9
for name, key, fmt in (("log(e⁷/(11 a²b²))", 'Z1_log', '{:.2f}'), ("log(e/u⁴)", 'Z2_log', '{:.2f}')):
    for r in sorted(allpos, key=lambda r: -r[key])[:3]:
        print(f"| {name} | {fmt.format(r[key])} | {r['m']} | {r['S']} | {r['D']} | {r['nsquares_scaled']} | {r['degree']} | {r['src']} |")
for name, key in (("min-step exponent log|step|/log e (rational: ≥ 1.5)", 'stepexp'), ("smallest-root exponent log u/log e (rational: > 1/4)", 'uexp')):
    for grp in ('≤5', '≥6'):
        sel = [r for r in allpos if (r['nsquares_scaled'] <= 5) == (grp == '≤5')]
        for r in sorted(sel, key=lambda r: r[key])[:2]:
            print(f"| {name}, {grp} squares | {r[key]:.3f} | {r['m']} | {r['S']} | {r['D']} | {r['nsquares_scaled']} | {r['degree']} | {r['src']} |")
for r in sorted([r for r in allpos if r.get('F_real') is not None], key=lambda r: -r['F_real'])[:3]:
    print(f"| −F (rational: ≥ 1) | {-r['F_real']:.4f} | {r['m']} | {r['S']} | {r['D']} | {r['nsquares_scaled']} | {r['degree']} | {r['src']} |")
