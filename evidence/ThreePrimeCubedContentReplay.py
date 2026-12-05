"""Replay the existing cubed-profile certificates in small Lean modules."""
from pathlib import Path
import re
import sys

PREFIX = "ThreePrimeCubedContent"
TYPES = {"corner": "Corner", "axis": "Axis"}
CONTROL = {"corner": (10, 102, 120), "axis": (10, 12, 120)}
COUNTS = {"corner": 74, "axis": 76}


def parse_rows(source):
    result = []
    for line in source.read_text(encoding="utf-8").splitlines():
        match = re.match(r"  ⟨(\d+), (\d+), (\d+), (.+)⟩,$", line)
        if not match:
            continue
        p, q, r, terms = match.groups()
        key = tuple(map(int, (p, q, r)))
        result.append((key, terms))
    return result


def rows(kind):
    result = [row for row in parse_rows(Path(f"{PREFIX}{TYPES[kind]}Rows.lean"))
              if row[0] != CONTROL[kind]]
    assert len(result) == len({row[0] for row in result}) == COUNTS[kind]
    return result


def emit(kind, start, end):
    cls = TYPES[kind]
    table = rows(kind)[start:end]
    assert len(table) == end - start
    print(f"""import {PREFIX}{cls}Certificate

/-! Kernel replay of the existing {kind} certificates {start} through {end - 1}. -/
namespace ThreePrimeResidual.CubedContent
""")
    for n, ((p, q, r), terms) in enumerate(table, start):
        name = f"replay{cls}{n}"
        print(f"""def {name} : {cls}Row := ⟨{p}, {q}, {r}, {terms}⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem {name}_checked : {name}.checked = true := by decide +kernel
""")
    names = [f"replay{cls}{n}" for n in range(start, end)]
    name = f"replay{cls}Batch{start}"
    print(f"def {name} : List {cls}Row := [" + ", ".join(names) + "]")
    print(f"theorem {name}_checked : {name}.all {cls}Row.checked = true := by")
    print(f"  simp only [{name},List.all_cons,List.all_nil," +
          ", ".join(f"{n}_checked" for n in names) + ",Bool.and_self]")
    print(f"\n#print axioms {name}_checked")
    print("end ThreePrimeResidual.CubedContent")


def emit_catalogue(parts):
    side = {kind: sorted(start for tag, start, _ in parts if tag == kind) for kind in TYPES}
    for kind in TYPES:
        covered = sorted(i for tag, lo, hi in parts if tag == kind for i in range(lo, hi))
        assert covered == list(range(COUNTS[kind]))
    for kind, starts in side.items():
        for start in starts:
            print(f"import {PREFIX}Replay{TYPES[kind]}{start}")
    print(f"""import {PREFIX}Rows
import {PREFIX}Bounded
import {PREFIX}CornerControl
import {PREFIX}AxisControl

/-! The exact residual list of the cubed-profile census. -/
namespace ThreePrimeResidual.CubedContent
open StageTwo Physical MagicSquareCenter
abbrev ProfileCode := ℕ × ℕ × ℕ

def ProfileCode.indices (code : ProfileCode) :=
  profile code.1 code.2.1 code.2.2
""")
    for kind, starts in side.items():
        cls = TYPES[kind]
        batches = [f"replay{cls}Batch{start}" for start in starts]
        print(f"def replay{cls}Rows : List {cls}Row := " + " ++ ".join(batches))
        print(f"""theorem replay{cls}Rows_checked : replay{cls}Rows.all {cls}Row.checked = true := by
  simp only [replay{cls}Rows,List.all_append,Bool.and_self,""" +
              ",".join(f"{batch}_checked" for batch in batches) + "]\n")
    print("""
def newExcludedCodes : List ProfileCode :=
  replayCornerRows.map (fun row => (row.p,row.q,row.r)) ++
    replayAxisRows.map (fun row => (row.p,row.q,row.r))

set_option maxRecDepth 8192 in
theorem new_excluded_count : newExcludedCodes.length = 150 := rfl

/-- Each checked certificate is applied to the four opposite pairs of the
original board via the eight-line layout theorem. -/
theorem new_square_excluded {code : ProfileCode} (listed : code ∈ newExcludedCodes)
    (D : PrimeWords) {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} (lines : Lines g s)
    (distinct : g.Injective2)
    (fit : Fits (words D code.indices) (g 0 0 - g 1 1) (g 0 2 - g 1 1)) : False := by
  rcases List.mem_append.mp listed with m|m
  · obtain ⟨row,hm,rfl⟩ := List.mem_map.mp m
    exact excluded_of_lines (row.excluded
      (List.all_eq_true.mp replayCornerRows_checked row hm) D) lines distinct fit
  · obtain ⟨row,hm,rfl⟩ := List.mem_map.mp m
    exact excluded_of_lines (row.excluded
      (List.all_eq_true.mp replayAxisRows_checked row hm) D) lines distinct fit

def previousSpecialCodes : List ProfileCode :=
  [(20,120,221),(20,201,202),(10,102,120),(10,12,120)]
""")
    records = census_records()
    remain = [key for key, result in records.items() if result == "open"]
    direct = [row[0] for row in parse_rows(Path(f"{PREFIX}Rows.lean"))]
    special = [(20, 120, 221), (20, 201, 202), *CONTROL.values()]
    union = [row[0] for kind in TYPES for row in rows(kind)] + direct + special + remain
    assert len(remain) == len(set(remain)) == 74
    assert len(union) == len(set(union)) == len(records) and set(union) == set(records)
    print("def remainingCodes : List ProfileCode := [")
    for n in range(0, len(remain), 5):
        print("  " + ", ".join(str(t) for t in remain[n:n+5]) + ",")
    print("""]
theorem remaining_count : remainingCodes.length = 74 := rfl

/-- The 396 representative labels in the original census, grouped by the
certificates which exclude them and the unresolved labels. -/
def censusCodes : List ProfileCode :=
  newExcludedCodes ++ (directRows.map (fun row => (row.p,row.q,row.r)) ++
    (previousSpecialCodes ++ remainingCodes))

theorem census_count : censusCodes.length = 396 := by
  have direct := direct_count.1
  norm_num [censusCodes,new_excluded_count,direct,previousSpecialCodes,remaining_count]

/-- A realized profile in the recorded census must occur on the residual list. -/
theorem remaining_of_census {code : ProfileCode} (listed : code ∈ censusCodes)
    (D : PrimeWords) {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} (lines : Lines g s)
    (distinct : g.Injective2)
    (fit : Fits (words D code.indices) (g 0 0 - g 1 1) (g 0 2 - g 1 1)) :
    code ∈ remainingCodes := by
  rcases List.mem_append.mp listed with new|rest
  · exact (new_square_excluded new D lines distinct fit).elim
  rcases List.mem_append.mp rest with direct|rest
  · obtain ⟨row,hm,rfl⟩ := List.mem_map.mp direct
    exact (direct_square_excluded hm D lines distinct fit).elim
  rcases List.mem_append.mp rest with special|residual
  · simp only [previousSpecialCodes,List.mem_cons,List.mem_nil_iff,or_false] at special
    rcases special with rfl|rfl|rfl|rfl
    · exact (square_excluded_0020_0120_0221 D lines distinct fit).elim
    · exact (square_excluded_0020_0201_0202 D lines distinct fit).elim
    · exact (square_excluded_0010_0102_0120 D lines distinct fit).elim
    · exact (square_excluded_0010_0012_0120 D lines distinct fit).elim
  · exact residual

#print axioms new_square_excluded
#print axioms remaining_of_census
end ThreePrimeResidual.CubedContent""")

def census_records():
    records = {}
    with Path(f"logs/{PREFIX}Census.py.log").open(encoding="utf-8") as log:
        for line in log:
            fields = line.rstrip().split(" ", 2)
            if len(fields) == 3 and re.fullmatch(r"\d{4}/\d{4}/\d{4}", fields[0]):
                key = tuple(map(int, fields[0].split("/")))
                assert key not in records
                records[key] = fields[1]
    assert len(records) == 396
    return records


if __name__ == "__main__":
    if sys.argv[1] == "catalogue":
        emit_catalogue([(kind, int(start), int(end))
                        for kind, start, end in (s.split(":") for s in sys.argv[2:])])
    else:
        kind, start, end = sys.argv[1:]
        emit(kind, int(start), int(end))
