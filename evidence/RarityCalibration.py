"""Aggregate archived observations. No search program is imported or rerun."""

import ast
import csv
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt, lcm
from pathlib import Path
import re
import sys


HERE = Path(__file__).resolve().parent
LINES = ((0,1,2), (3,4,5), (6,7,8), (0,3,6), (1,4,7), (2,5,8), (0,4,8), (2,4,6))
DIR = ((1,1), (1,-1), (-1,1), (-1,-1))
EDGES = ("++", "+-", "-+", "--")


def square(value):
    v = Q(value)
    return v > 0 and isqrt(v.numerator)**2 == v.numerator and isqrt(v.denominator)**2 == v.denominator


def board(m, a, b):
    return (m+a, m-a-b, m+b, m-a+b, m, m+a-b, m-b, m+a+b, m-a)


def certify(values):
    assert min(values) > 0 and len(set(values)) == 9
    assert {sum(values[i] for i in line) for line in LINES} == {3*values[4]}
    return sum(map(square, values))


def orbit(m, a, b):
    return tuple(sorted((abs(Q(a)/m), abs(Q(b)/m))))


def band(height):
    return len(str(height))-1


def physical(arithmetic):
    a, b, c, d, e, f, g, h, i = (v for row in arithmetic for v in row)
    return (h, a, f, c, e, g, d, i, b)


def graph_census():
    cases, observations = {}, defaultdict(list)
    for start in (0,24,48,56):
        for line in (HERE/f"WitnessPairedCircleGraphScan{start}.log").read_text().splitlines():
            if line.startswith("CASE "):
                idx, family, n, counts = re.fullmatch(r"CASE (\d+) (\w+) candidates (\d+) counts (.*)", line).groups()
                assert int(idx) not in cases
                cases[int(idx)] = (family, int(n), Counter(ast.literal_eval(counts)))
            elif line.startswith("HIT "):
                _, idx, _, p, q, a, b, hits, origin = ast.literal_eval(line[4:])
                a, b = Q(a), Q(b)
                values = board(Q(1), a, b)
                score = certify(values)
                checked = tuple(i for i, (s,t) in enumerate(DIR) if square(1+s*a+t*b))
                assert hits == checked and score == 5+len(hits)
                e = lcm(*(isqrt(v.denominator) for v in values if square(v)))
                assert all((v*e*e).denominator == 1 for v in values)
                observations[idx].append((p, q, a, b, e, hits, origin, score))
    assert set(cases) == set(range(72))
    return cases, observations


def seed_rows():
    for line in (HERE/"witness/seed_complement_census.log").read_text().splitlines():
        if line.startswith("SEED "):
            e, a, b, family, score, _, pairs = ast.literal_eval(line[5:])
            m = e*e
            assert certify(board(m,a,b)) == score
            assert len(pairs) == sum(square(m+d) and square(m-d) for d in (a,b,a+b,a-b))
            yield family, e, a, b, score, len(pairs)


def two_rows():
    log = (HERE/"WitnessCoreTwoRows.Recycle.log").read_text().splitlines()
    for line in log:
        if line.startswith("AP REUSE "):
            bound, cap, raw = re.search(r"AP REUSE (\d+) core cap (\S+).*?(\{[^}]+\})", line).groups()
            counts = ast.literal_eval(raw)
            assert counts["two rows reconstructed"] == sum(n for k,n in counts.items() if k.startswith(("nonpositive","positive")))
            yield bound, cap, counts


def two_row_records():
    groups = defaultdict(list)
    pending = []
    for line in (HERE/"WitnessCoreTwoRows.Recycle.log").read_text().splitlines():
        if line.startswith("RECYCLED RECONSTRUCTION "):
            # The reconstruction begins with three opening parentheses.
            raw = ast.literal_eval(line[line.index("((("):])
            pending.append(raw[1])
        elif line.startswith("AP REUSE") and "core cap None" not in line:
            cap = int(re.search(r"core cap (\d+)", line)[1])
            groups[cap] = pending
            pending = []
    assert not pending
    return groups


def cross_ratios():
    cases = (
        ("WitnessCoreCrossRatio.Search.log", Q(10295, 8119), -Q(4896, 21025), Q(401016, 525625), False),
        ("WitnessCoreCrossRatioBremner.Search.log", Q(1955, 15293), Q(41496, 180625), Q(5544, 7225), True),
    )
    for path, ratio, a, b, parametrizes_b in cases:
        line = next(line for line in (HERE/path).read_text().splitlines() if line.startswith("SECTION "))
        logged_ratio, height, raw = re.search(r"SECTION (\S+) height (\d+) (\{[^}]+\})", line).groups()
        assert Q(logged_ratio) == ratio
        counts = ast.literal_eval(raw)
        n = counts["positive distinct"]
        repeats = sum(counts.get(f"{k} squares", 0) for k in range(4, 10))
        assert repeats == 4 and counts["3 squares"] + repeats == n
        records = line.partition(" extra square parameters ")[2]
        points = re.findall(r"\(Fraction\((-?\d+), (\d+)\), Fraction\((-?\d+), (\d+)\)\)", records)
        assert [(Q(int(u),int(v)),Q(int(w),int(z))) for u,v,w,z in points] == [(a,b)]*repeats
        assert ratio**2*(1-a)*(1-b) == 1-a-b
        assert certify(board(1,a,b)) == (7 if parametrizes_b else 6)
        c1, c2 = (1+a-b)/(1-b), (1-a+b)/(1-a)
        assert square(c1) and square(c2) == parametrizes_b
        if parametrizes_b:
            assert counts["both companion squares"] == repeats
            margin1, margin2, joint = (repeats,repeats), (repeats,n), repeats
        else:
            margin1, margin2, joint = (repeats,n), (0,0), 0
        yield ratio, height, counts, repeats, margin1, margin2, joint


def controls():
    quartic = (529,17,729,625,425,225,121,833,321)
    assert certify(quartic) == 5
    for name, classes in (("Q", (1,)), ("Q_sqrt17", (1,17)),
                          ("Q_sqrt321", (1,321)), ("Q_sqrt17_sqrt321", (1,17,321,5457))):
        hits = tuple(i+1 for i,value in enumerate(quartic) if any(square(Q(value,c)) for c in classes))
        yield "quartic_board", name, len(hits), 8, hits
    roots = (58,127,46,97,74,82,94,2,113)
    values = tuple(r*r for r in roots)
    assert len(set(values)) == 9
    assert [sum(values[i] for i in line) for line in LINES] == [21609]*7 + [16428]
    yield "Sallows", "Q", 9, 7, tuple(range(1,10))


def review_sections():
    name = None
    sections = defaultdict(list)
    for line in (HERE/"RarityCalibrationReview.txt").read_text().splitlines():
        if line.startswith("["):
            name = line[1:line.index("]")]
        elif name:
            sections[name].append(line)
    return sections


def shape_census(lines):
    rows = Counter()
    examples = []
    for line in lines:
        if line.startswith("  non-squares "):
            mask, count = line.removeprefix("  non-squares ").split(": ")
            rows[mask] = int(count)
        elif line.startswith("  examples: "):
            examples = ast.literal_eval(line.removeprefix("  examples: "))
    return rows, examples


def review_board(e, a, b):
    return tuple(e*e+i*a+j*b for j in (1,0,-1) for i in (-1,0,1))


def review_shape_bounds(rows, examples):
    collision_masks = {"ANS", "CNS", "AEaW", "CEaW"}
    sample = Counter()
    examples_by_key = {(e,a,b):mask for e,a,b,mask in examples}
    for e,a,b,_ in examples:
        examples_by_key.setdefault((e,b,a),None)
    for (e,a,b),logged_mask in examples_by_key.items():
        values = review_board(e,a,b)
        labels = ("B","N","A","W","E","Ea","C","S","D")
        mask = "".join(sorted(label for label,value in zip(labels, values) if not square(value)))
        assert mask in rows and (logged_mask is None or logged_mask == mask)
        sample[mask, min(values)>0 and len(set(values))==9] += 1
    for mask, n in rows.items():
        score = 9-len(re.findall(r"Ea|[A-Z]", mask))
        lower = n if "C" not in mask and mask not in collision_masks else sample[mask, True]
        yield mask, score, n, lower, n-sample[mask, False]


def aggregate():
    write = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n").writerow
    write(("source", "stratum", "metric", "value"))
    def emit(source, stratum, **metrics):
        for metric, value in metrics.items():
            write((source, stratum, metric, value))

    cases, observations = graph_census()
    for group in ("all", "three", "tangent", "rotation"):
        totals, margins, joint = Counter(), Counter(), Counter()
        shapes, height, parameter = set(), Counter(), Counter()
        expectation = Q(0)
        for idx,(family,n,counts) in sorted(cases.items()):
            assert sum(counts.values())==n
            data = observations[idx]
            assert Counter(row[-1]-5 for row in data) == Counter({k:v for k,v in counts.items() if isinstance(k,int) and k>0})
            if group not in ("all",family):
                continue
            totals.update(counts)
            per_graph = Counter(i for *_,hits,_,_ in data for i in hits)
            num = sum(counts[k] for k in range(5))
            expectation += sum(Q(per_graph[i]*per_graph[j],num) for i,j in combinations(range(4),2))
            if group == "all":
                emit("circle_graph", f"graph_{idx}", family=family, n=num,
                     **{f"hit_{label}":per_graph[i] for i,label in enumerate(EDGES)})
            margins.update(per_graph)
            for p,q,a,b,e,hits,_,_ in data:
                shapes.add(orbit(1,a,b))
                height[band(e)] += 1
                parameter["inside_box" if max(abs(p),q)<=24 else "outside_box"] += 1
                joint.update(combinations(hits,2))
        n = sum(totals[k] for k in range(5))
        emit("circle_graph", group, n=n, attempted=sum(totals.values()), dropped=totals["degenerate or nonpositive"],
             anchor=totals["selected seed orbit"], **{f"squares_{k+5}":totals[k] for k in range(5)},
             **{f"hit_{label}":margins[i] for i,label in enumerate(EDGES)},
             **{f"joint_{EDGES[i]}_{EDGES[j]}":joint[i,j] for i,j in combinations(range(4),2)},
             hit_orbits=len(shapes), expected_pair_joints_pooled=float(sum(Q(margins[i]*margins[j],n) for i,j in combinations(range(4),2))),
             expected_pair_joints_by_graph=float(expectation), **parameter)
        if parameter:
            emit("circle_graph", group, inside_box_hits=parameter["inside_box"], outside_box_hits=parameter["outside_box"])
        for power,count in sorted(height.items()):
            emit("circle_graph", f"{group}_e_decade_{power}", logged_positive_hits=count)

    seed = tuple(seed_rows())
    assert len(seed)==60 and len({orbit(e*e,a,b) for _,e,a,b,_,_ in seed})==60
    for family, total in (("pencil",46), ("tangent",52), ("Bremner",1)):
        subset = [(e,s,k) for f,e,_,_,s,k in seed if f==family]
        emit("seed_catalogue", family, n=total, archived=len(subset), unarchived=total-len(subset),
             squares_6=total if family!="Bremner" else 0, squares_7=int(family=="Bremner"), squares_8=0, squares_9=0)
        for power in sorted({band(e) for e,_,_ in subset}):
            k = Counter(p for e,_,p in subset if band(e)==power)
            emit("seed_catalogue", f"{family}_e_decade_{power}", archived=sum(k.values()), pair0=k[0], pair1=k[1], pair2=k[2])

    bremner = ((23**2,373**2,527**2),(205**2,425**2,565**2),(289**2,222121,360721))
    assert certify(physical(bremner))==7
    assert [square(v) for v in bremner[2]]==[True,False,False]
    records = two_row_records()
    for bound,cap,counts in two_rows():
        n = counts["two rows reconstructed"]-counts["nonpositive third row"]
        histogram = {f"squares_{k}":counts.get(f"positive grid with {k} squares",0) for k in range(6,10)}
        assert sum(histogram.values())==n and histogram["squares_8"]==histogram["squares_9"]==0
        if cap!="None":
            positives = [grid for grid in records[int(cap)] if min(grid[2])>0]
            assert len(positives)==n and all(certify(physical(grid))==6 for grid in positives)
        emit("two_rows", f"M{bound}_core{cap}", n=n, ordered=counts["two rows reconstructed"],
             nonpositive=counts["nonpositive third row"], hit_left=histogram["squares_7"],
             hit_middle=0, hit_right=0, any_pair_joint=0, **histogram)

    for ratio,height,counts,repeats,first,second,joint in cross_ratios():
        emit("cross_ratio", str(ratio), parameter_height=height, attempted=counts["primitive finite parameters"],
             n=counts["positive distinct"], hit_orbits=1, occurrences_in_hit_orbit=repeats,
             first_lo=first[0], first_hi=first[1], second_lo=second[0], second_hi=second[1], joint=joint,
             **{f"squares_{k}":counts.get(f"{k} squares",0) for k in (3,6,7,8,9)})

    for name,field,score,line_count,cells in controls():
        emit("control", f"{name}_{field}", squares=score, equal_lines=line_count, square_cells=",".join(map(str,cells)))

    rev = review_sections()
    exact_pairs, window_counts = {}, {}
    for line in rev["offset-stats"]:
        match = re.fullmatch(r"\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+([\d.]+)\s+([\d.]+)",line)
        if match:
            hi,centers,pairs,hit,mean,model = match.groups()
            assert int(hit)==0
            exact_pairs[int(hi)] = int(pairs)
            emit("offset_exact",f"e_upper_{min(int(hi),2_000_000)}", centers=centers, pairs=pairs,
                 sum_hits=0, difference_hits=0, joint=0, nonzero_matches=round(float(mean)*120), model_per_bin=model)
    assert len(exact_pairs) == 14
    emit("offset_exact", "all", pairs=sum(exact_pairs.values()), sum_hits=0, difference_hits=0, joint=0)
    for line in rev["offset-kappa"]:
        match = re.fullmatch(r"\s+(\d+)\s+(\d+)\s+([\d.]+)\s+([\d.]+) \|\s+(\d+)\s+([\d.]+)\s+([\d.]+) \|\s+([\d.]+)\s+([\d.e+-]+)",line)
        if match:
            hi,s,model_s,k_s,j,model_j,k_j,ex_s,ex_j = match.groups()
            hi = int(hi)
            window_counts[hi] = (int(s),int(j))
            emit("offset_windows",f"e_upper_{min(int(hi),3_000_000)}", sum_matches=s, joint_matches=j,
                 difference_matches="unrecorded", pair_denominator=exact_pairs.get(hi,"unrecorded") if hi<=2_000_000 else "unrecorded",
                 sum_model=model_s, joint_model=model_j, kappa_sum=k_s, kappa_joint=k_j,
                 exact_sum_model=ex_s, exact_joint_model=ex_j)
    assert len(window_counts) == 15
    emit("offset_windows", "all", sum_matches=sum(s for s,_ in window_counts.values()),
         joint_matches=sum(j for _,j in window_counts.values()), difference_matches="unrecorded",
         pair_denominator="unrecorded")

    for cap in (6000,20000):
        counts, examples = shape_census(rev[f"near-{cap}"])
        totals = {score:[0,0,0] for score in range(6,10)}
        for mask,score,n,lo,hi in review_shape_bounds(counts,examples):
            emit("review_shapes", f"e_lt_eq_{cap}_{mask}", score=score, recorded=n, legal_lo=lo, legal_hi=hi)
            sums = totals[score]
            sums[0] += n
            sums[1] += lo
            sums[2] += hi
        for score,(n,lo,hi) in totals.items():
            if cap==20000 and score==6:
                continue  # This archived run selected at least seven square cells.
            emit("review_shapes", f"e_lt_eq_{cap}_score_{score}", recorded=n, legal_lo=lo, legal_hi=hi)


if __name__ == "__main__":
    aggregate()

