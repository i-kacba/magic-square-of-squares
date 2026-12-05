"""Exact content bounds for one genuinely intermediate cubed-prime index."""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from math import isqrt, lcm, prod

from ThreePrimeContentCensus import cone_certificate, det, meets, pareto

WIDTHS = (6, 2, 2)
FLOORS = tuple((tuple(-int(i == j) for j in range(3)), Fraction(1, 5), f"floor {i}")
               for i in range(3))


def flip_rows(row):
    return min(row, tuple(2 - a for a in row))


def normalized_profiles(stars):
    """Enumerate physical signature candidates up to the allowed symmetries.

    Common column conjugation makes every extreme in the cubed row zero,
    and replaces a 4 or 5 in its unique interior slot by a 2 or 1. Within
    its pair, exchange columns to put that slot first. The remaining pair
    can still be exchanged. Each lower row can be complemented by changing
    its Gaussian generator, and the two simple primes can be exchanged.
    Equal columns would give equal absolute offsets on the distinct board.
    """
    lower = [r for r in product(range(3), repeat=4) if r.count(1) <= 1]
    result = set()
    for j in (0, 2):
        rem = (2, 3) if j == 0 else (0, 1)
        for t in (1, 2):
            first = tuple(t if i == j else 0 for i in range(4))
            for q, r in combinations_with_replacement(lower, 2):
                if q.count(1) + r.count(1) != stars:
                    continue
                if len(set(zip(first, q, r))) != 4:
                    continue
                swap = list(range(4))
                swap[rem[0]], swap[rem[1]] = rem[1], rem[0]
                a = tuple(sorted(map(flip_rows, (q, r))))
                b = tuple(sorted(flip_rows(tuple(row[i] for i in swap)) for row in (q, r)))
                result.add((first, *min(a, b)))
    return sorted(result)


def content_bounds(W):
    for o in range(4):
        kept = tuple(j for j in range(4) if j != o)
        for mask in range(8):
            orient = tuple(tuple(W[i][j] if not (mask >> k & 1) else WIDTHS[i] - W[i][j]
                                 for k, j in enumerate(kept)) for i in range(3))
            maximum = tuple(max(min(row), WIDTHS[i] - max(row)) for i, row in enumerate(orient))
            bound = tuple(2 * m - n for m, n in zip(maximum, WIDTHS))
            if any(x > 0 for x in bound):
                yield bound, Fraction(2 if o < 2 else 3), ("content", o, mask, maximum,
                    tuple(int(min(row) < WIDTHS[i] - max(row)) for i, row in enumerate(orient)))


def corner_bounds(W):
    for i, row in enumerate(W):
        for j in (0, 1):
            if 0 < row[j] < WIDTHS[i] and all(row[k] in (0, WIDTHS[i]) for k in range(4) if k != j):
                yield tuple(2 * WIDTHS[i] + 8 if k == i else -2 * WIDTHS[k] for k in range(3)), Fraction(4), ("corner", i, j)


def axis_bounds(W):
    for o in range(4):
        kept = tuple(j for j in range(4) if j != o)
        for mask in range(8):
            cols = [tuple(W[i][j] if not (mask >> k & 1) else WIDTHS[i] - W[i][j]
                          for i in range(3)) for k, j in enumerate(kept)]
            for a, b, k in permutations(range(3)):
                A, B, K = cols[a], cols[b], cols[k]
                diff = [i for i in range(3) if A[i] != B[i]]
                if len(diff) != 1:
                    continue
                gamma, = diff
                n = A[gamma] - B[gamma]
                if n <= 0:
                    continue
                i_weight = 2 if o < 2 and a == 0 else 1
                j_weight = 2 if o < 2 and b == 0 else 1
                if n > 1 and (i_weight, j_weight) != (1, 1):
                    continue
                for beta in range(3):
                    if beta == gamma or A[beta] not in (0, WIDTHS[beta]) or not 0 < K[beta] < WIDTHS[beta]:
                        continue
                    if n == 1:
                        power = 2 if (i_weight, j_weight) == (1, 1) else 1
                        yield tuple(power if i == beta else -1 if i == gamma else 0 for i in range(3)), Fraction(1), ("level2", o, mask, a, b, k, beta, gamma, n)
                    if (i_weight, j_weight) == (1, 1):
                        yield tuple(4 if i == beta else -n if i == gamma else 0 for i in range(3)), Fraction(2), ("axis", o, mask, a, b, k, beta, gamma, n)


def least_upper_bounds(bounds):
    # For each unit vector, enumerate minimal positive linear representations
    # among the rows. Cramer's rule keeps every proposed upper bound exact.
    best = [None] * 3
    for size in (1, 2, 3):
        for rows in combinations((*bounds, *FLOORS), size):
            for coords in combinations(range(3), size):
                M = [[r[0][i] for r in rows] for i in coords]
                d = det(M)
                if not d:
                    continue
                for axis in coords:
                    vector = [int(i == axis) for i in coords]
                    w = [Fraction(det([r[:j] + [v] + r[j+1:] for r, v in zip(M, vector)]), d)
                         for j in range(size)]
                    if not all(c > 0 for c in w):
                        continue
                    if any(sum(c * r[0][i] for c, r in zip(w, rows)) != int(i == axis)
                           for i in range(3)):
                        continue
                    e = lcm(*(c.denominator for c in w))
                    p = [int(c * e) for c in w]
                    C = prod(r[1] ** m for r, m in zip(rows, p))
                    old = best[axis]
                    if old is None or C ** old[1] < old[0] ** e:
                        best[axis] = C, e, tuple((r[2], m) for r, m in zip(rows, p))
    return best


def strict_upper(C, e):
    lo, hi = 0, max(1, C.numerator)
    while hi - lo > 1:
        k = (lo + hi) // 2
        if k ** e * C.denominator < C.numerator:
            lo = k
        else:
            hi = k
    return lo


def bounded_candidates(uppers, bounds):
    def primes(B):
        return [p for p in range(5, B + 1, 4)
                if all(p % d for d in range(3, isqrt(p) + 1, 2))]
    return [t for t in product(*(primes(B) for B in uppers))
            if len(set(t)) == 3 and all(meets(t, b) for b in bounds)]


def main():
    for stars in (2, 1):
        profiles = normalized_profiles(stars)
        print(f"lower stars={stars}, canonical profiles={len(profiles)}", flush=True)
        counts = {}
        for W in profiles:
            label = "/".join("".join(map(str, row)) for row in W)
            base = pareto(tuple(dict.fromkeys(content_bounds(W))))
            corners = tuple(corner_bounds(W))
            axes = pareto(tuple(dict.fromkeys(axis_bounds(W))))
            bounds = pareto((*base, *corners, *axes))
            certificate = cone_certificate(base)
            if certificate:
                kind, evidence = "content", certificate
            elif (certificate := cone_certificate((*base, *corners))):
                kind, evidence = "corner", certificate
            elif (certificate := cone_certificate(bounds)):
                kind, evidence = "axis", certificate
            else:
                uppers = least_upper_bounds(bounds)
                U = [strict_upper(b[0], b[1]) if b else None for b in uppers]
                if all(u is not None for u in U):
                    kind, evidence = "bounded", (U, bounded_candidates(U, bounds), uppers)
                else:
                    kind, evidence = "open", (U, bounds)
            counts[kind] = counts.get(kind, 0) + 1
            print(label, kind, evidence, flush=True)
        print(counts, flush=True)


def lean_rows(lines, classification, prove=True):
    """Emit the selected certificates for replay in Lean's kernel."""
    from ast import literal_eval

    def vector(items):
        return "![" + ",".join("true" if item else "false" for item in items) + "]"

    corner = classification == "corner"
    axis = classification == "axis"
    row_type = {"content": "Row", "corner": "CornerRow", "axis": "AxisRow"}[classification]
    module = "ThreePrimeCubedContent" + ("Axis" if axis else "Corner" if corner else "") + "Certificate"
    stem = "axis" if axis else "corner" if corner else "direct"
    rows_name = stem + "Rows"
    count = 77 if axis else 75 if corner else 168
    method = "in the kernel" if prove else "by evaluation"
    print(f"""import {module}

/-! Common-content exclusions with certificates replayed {method}.
Rows are generated by ThreePrimeCubedContentCensus.py. -/
namespace ThreePrimeResidual.CubedContent
open StageTwo MagicSquareCenter Physical
""")
    rows = []
    for line in lines:
        fields = line.rstrip().split(" ", 2)
        if len(fields) != 3 or fields[1] != classification:
            continue
        label = fields[0].split("/")
        p, q, r = map(int, label)
        terms = []
        # The certificate checker supplies the three floors itself.
        for term, weight, _, _ in literal_eval(fields[2]):
            if isinstance(term, str):
                continue
            if term[0] == "corner":
                _, i, j = term
                atom = f"(.corner {i} {'true' if j else 'false'})"
            elif term[0] in ("axis", "level2"):
                sharp = term[0] == "axis"
                _, deleted, mask, i, j, k, beta, gamma, n = term
                alpha = 3 - beta - gamma
                kept = [l for l in range(4) if l != deleted]
                flips = tuple(mask >> l & 1 for l in range(3))

                def index(l, row):
                    a = int(label[row][kept[l]])
                    return WIDTHS[row] - a if flips[l] else a

                weighted = deleted < 2 and (i == 0 or j == 0)
                if weighted and j == 0:
                    i, j = j, i
                flip_c = index(i, gamma) < index(j, gamma)

                def c_index(l):
                    a = index(l, gamma)
                    return WIDTHS[gamma] - a if flip_c else a

                if sharp and c_index(i) != WIDTHS[gamma]:
                    i, j = j, i
                    flip_c = not flip_c
                common_side = c_index(i) == WIDTHS[gamma]
                assert c_index(i) - c_index(j) == n
                assert common_side or c_index(j) == 0
                assert index(i, alpha) == index(j, alpha) in (0, WIDTHS[alpha])
                assert index(i, beta) == index(j, beta) in (0, WIDTHS[beta])
                assert 0 < index(k, beta) < WIDTHS[beta]
                order = list(permutations(range(3))).index((alpha, beta, gamma))
                sides = (index(i, alpha) == 0, index(i, beta) == 0, flip_c)
                w = WIDTHS[gamma] - n
                flags = ", ".join("true" if bit else "false" for bit in (common_side, weighted, sharp))
                atom = f"(.axis ⟨{deleted}, {vector(flips)}, {i}, {j}, {k}, {order}, {vector(sides)}, {w}, {n}, {flags}⟩)"
            else:
                kind, omit, mask, (u, v, w), sides = term
                assert kind == "content"
                flips = vector(mask >> i & 1 for i in range(3))
                atom = f"⟨{omit}, {flips}, {vector(sides)}, {u}, {v}, {w}⟩"
                if corner or axis:
                    atom = f"(.content {atom})"
            terms.append(f"[{atom}]" if weight == 1 else f"List.replicate {weight} {atom}")
        rows.append(f"  ⟨{p}, {q}, {r}, {' ++ '.join(terms)}⟩,")
    names = []
    chunk = 8 if axis or corner else 20
    for k in range(0, len(rows), chunk):
        name = f"rows{k // chunk}"
        names.append(name)
        print(f"private def {name} : List {row_type} := [\n" + "\n".join(rows[k:k+chunk]) + "\n]")
        if not prove:
            continue
        print("set_option maxHeartbeats 4000000 in\nset_option maxRecDepth 8192 in")
        print(f"private theorem {name}_checked : {name}.all {row_type}.checked = true := by")
        if axis or corner:
            print(f"  simp only [{name},List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]")
            print("  repeat' apply And.intro")
            print("  all_goals decide +kernel\n")
        else:
            print("  decide +kernel\n")
    print(f"def {rows_name} : List {row_type} := " + " ++ ".join(names))
    checked = f"{stem}_rows_checked"
    if prove:
        print(f"\ntheorem {checked} : {rows_name}.all {row_type}.checked = true := by")
        print(f"  simp [{rows_name}," + ",".join(f"{n}_checked" for n in names) + "]")
    else:
        print(f"\n#eval {rows_name}.all {row_type}.checked")
        print("end ThreePrimeResidual.CubedContent")
        return
    if axis or corner:
        print(f"\ntheorem {stem}_count : {rows_name}.length = {count} := rfl")
    else:
        print(f"""
set_option maxRecDepth 8192 in
theorem {stem}_count :
    {rows_name}.length = {count} ∧ ({rows_name}.map (fun row => (row.p,row.q,row.r))).Nodup := by
  decide +kernel""")
    print(f"""

/-- The listed rows are excluded for actual words on a board with eight magic lines. -/
theorem {stem}_square_excluded {{row : {row_type}}} (listed : row ∈ {rows_name})
    (D : PrimeWords) {{g : Fin 3 → Fin 3 → ℤ}} {{s : ℤ}} (lines : Lines g s)
    (distinct : g.Injective2)
    (fit : Fits (words D row.indices) (g 0 0 - g 1 1) (g 0 2 - g 1 1)) : False :=
  excluded_of_lines (row.excluded (List.all_eq_true.mp {stem}_rows_checked row listed) D)
    lines distinct fit

#print axioms {stem}_square_excluded""")
    if prove:
        print(f"#print axioms {checked}")
    if not corner and not axis:
        print("""
/-- One complete two-star row, including its identification as a checked row. -/
theorem control_0010_0001_0100 :
    ∃ row ∈ directRows, row.indices = profile 10 1 100 ∧ row.checked = true := by
  let row : Row := ⟨10,1,100,[⟨2, ![false,false,false], ![true,true,true], 6,1,1⟩]⟩
  have mem : row ∈ directRows := by
    exact List.mem_append_left _ (List.mem_cons_self ..)
  exact ⟨row,mem,rfl,List.all_eq_true.mp direct_rows_checked row mem⟩

#print axioms control_0010_0001_0100""")
    print("end ThreePrimeResidual.CubedContent")


if __name__ == "__main__":
    from sys import argv

    if len(argv) in (3, 4) and argv[1] in ("--lean", "--lean-corners", "--lean-axes"):
        with open(argv[2], encoding="utf-8") as lines:
            lean_rows(lines, {"--lean": "content", "--lean-corners": "corner", "--lean-axes": "axis"}[argv[1]],
                      prove="--evaluate" not in argv[3:])
    else:
        main()
