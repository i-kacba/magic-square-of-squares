import Mathlib.Data.List.Nodup
import Mathlib.Tactic

/-! A finite independent census of the intermediate weighted p²qr signatures.
Orient the four columns so the nonzero p-indices are negative. A lower
row is a four-digit base-three numeral: 0 is -1, 1 is zero, 2 is +1.
Its negative therefore has code 80-x. Both representations of the
other two prime blocks, and both corner/edge orders, are admitted. -/
namespace ThreePrimeResidual.Audit

def digit (x j : ℕ) := x / (3^(3-j)) % 3
def orient (x : ℕ) := min x (80-x)

def swapCorner (x : ℕ) :=
  27 * digit x 1 + 9 * digit x 0 + 3 * digit x 2 + digit x 3

def swapEdge (x : ℕ) :=
  27 * digit x 0 + 9 * digit x 1 + 3 * digit x 3 + digit x 2

def rowShape (x : ℕ) : Bool :=
  ((List.range 4).countP (fun j => digit x j == 1)) ≤ 1

/-- Relative to the full oriented first row, a remaining row frustrates a
three-column relation exactly when both signs occur away from the omission. -/
def mixed (x omitted : ℕ) : Bool :=
  ((List.range 4).any fun j => j != omitted && digit x j == 0) &&
  ((List.range 4).any fun j => j != omitted && digit x j == 2)

/-- The marked column has a different first-row magnitude from the others.
On the remaining three, projective collision is equality of both lower entries. -/
def admissible (marker x y : ℕ) : Bool :=
  rowShape x && rowShape y &&
  ((List.range 4).all fun i => (List.range i).all fun j =>
    i == marker || j == marker || digit x i != digit x j || digit y i != digit y j) &&
  ((List.range 4).all fun j => mixed x j || mixed y j)

private def pairCode (m x y : ℕ) :=
  41 * (41*m + min (orient x) (orient y)) + max (orient x) (orient y)

/-- With the marker at 0 or 2, the unmarked pair is free to swap. -/
def orbitCode (m x y : ℕ) :=
  let swap := if m=0 then swapEdge else swapCorner
  min (pairCode m x y) (pairCode m (swap x) (swap y))

/-- Pinned names and their independently normalized orbit keys. -/
def catalogue : List (ℕ × String) := [
  (49,"I0:0000/0011/00*0"),
  (61,"I0:0000/0110/00*0"),
  (88,"I0:0000/0001/0010"),
  (89,"I0:0000/0010/00*1"),
  (90,"I0:0000/0001/0011"),
  (97,"I0:0000/0001/0*10"),
  (99,"I0:0000/0001/0*11"),
  (100,"I0:0000/0001/0100"),
  (101,"I0:0000/0010/01*0"),
  (102,"I0:0000/0001/0101"),
  (103,"I0:0000/0001/01*0"),
  (105,"I0:0000/0001/01*1"),
  (115,"I0:0000/0001/*010"),
  (117,"I0:0000/0001/*011"),
  (212,"I0:0000/00*1/001*"),
  (213,"I0:0000/0011/00*1"),
  (220,"I0:0000/0*10/00*1"),
  (222,"I0:0000/0*11/00*1"),
  (223,"I0:0000/0100/00*1"),
  (224,"I0:0000/00*1/010*"),
  (225,"I0:0000/0101/00*1"),
  (226,"I0:0000/00*1/01*0"),
  (228,"I0:0000/00*1/01*1"),
  (229,"I0:0000/0110/00*1"),
  (230,"I0:0000/00*1/011*"),
  (231,"I0:0000/0111/00*1"),
  (238,"I0:0000/*010/00*1"),
  (240,"I0:0000/*011/00*1"),
  (339,"I0:0000/0011/0*01"),
  (347,"I0:0000/0011/01*0"),
  (348,"I0:0000/0011/0101"),
  (351,"I0:0000/0011/01*1"),
  (357,"I0:0000/0011/*001"),
  (389,"I0:0000/0101/0*00"),
  (466,"I0:0000/0*01/0*10"),
  (468,"I0:0000/0*01/0*11"),
  (469,"I0:0000/0100/0*01"),
  (470,"I0:0000/0*10/01*0"),
  (471,"I0:0000/0101/0*01"),
  (472,"I0:0000/0*01/01*0"),
  (474,"I0:0000/0*01/01*1"),
  (475,"I0:0000/0101/0*10"),
  (476,"I0:0000/0*10/01*1"),
  (477,"I0:0000/0111/0*01"),
  (484,"I0:0000/*001/0*10"),
  (486,"I0:0000/*011/0*01"),
  (716,"I0:0000/0*11/01*0"),
  (717,"I0:0000/0101/0*11"),
  (726,"I0:0000/*001/0*11"),
  (758,"I0:0000/0100/0101"),
  (761,"I0:0000/0100/01*1"),
  (767,"I0:0000/0100/*001"),
  (799,"I0:0000/0110/01*0"),
  (802,"I0:0000/01*0/011*"),
  (803,"I0:0000/0101/01*0"),
  (804,"I0:0000/01*0/01*1"),
  (805,"I0:0000/0111/01*0"),
  (808,"I0:0000/*010/01*0"),
  (812,"I0:0000/*001/01*0"),
  (844,"I0:0000/0101/0110"),
  (845,"I0:0000/0110/01*1"),
  (849,"I0:0000/0101/*001"),
  (855,"I0:0000/0101/*011"),
  (972,"I0:0000/*001/01*1"),
  (978,"I0:0000/*011/01*1"),
  (1222,"I0:0000/*001/*010"),
  (1224,"I0:0000/*001/*011"),
  (1742,"I2:0000/0101/000*"),
  (1778,"I2:0000/0001/*010"),
  (1780,"I2:0000/0001/*011"),
  (1781,"I2:0000/0001/0100"),
  (1782,"I2:0000/0001/010*"),
  (1783,"I2:0000/0001/0101"),
  (1784,"I2:0000/0001/01*0"),
  (1901,"I2:0000/*010/00*1"),
  (1903,"I2:0000/*011/00*1"),
  (1904,"I2:0000/0100/00*1"),
  (1905,"I2:0000/00*1/010*"),
  (1906,"I2:0000/0101/00*1"),
  (1907,"I2:0000/00*1/01*0"),
  (1938,"I2:0000/0010/*001"),
  (1944,"I2:0000/0010/*011"),
  (1946,"I2:0000/0010/010*"),
  (1979,"I2:0000/*001/001*"),
  (1985,"I2:0000/*011/001*"),
  (1986,"I2:0000/0100/001*"),
  (1987,"I2:0000/001*/010*"),
  (1988,"I2:0000/0101/001*"),
  (1989,"I2:0000/01*0/001*"),
  (2018,"I2:0000/0011/*000"),
  (2020,"I2:0000/0011/*001"),
  (2024,"I2:0000/0011/*010"),
  (2026,"I2:0000/0011/*011"),
  (2027,"I2:0000/0011/0100"),
  (2028,"I2:0000/0011/010*"),
  (2029,"I2:0000/0011/0101"),
  (2030,"I2:0000/0011/01*0"),
  (2070,"I2:0000/0110/*000"),
  (2147,"I2:0000/*001/*010"),
  (2149,"I2:0000/*001/*011"),
  (2150,"I2:0000/0111/*001"),
  (2151,"I2:0000/*001/011*"),
  (2152,"I2:0000/0110/*001"),
  (2153,"I2:0000/*001/01*1"),
  (2155,"I2:0000/*001/01*0"),
  (2156,"I2:0000/0101/*001"),
  (2157,"I2:0000/*001/010*"),
  (2158,"I2:0000/0100/*001"),
  (2165,"I2:0000/*001/0*10"),
  (2167,"I2:0000/*001/0*11"),
  (2313,"I2:0000/*010/*011"),
  (2315,"I2:0000/*010/011*"),
  (2316,"I2:0000/0110/*010"),
  (2319,"I2:0000/*010/01*0"),
  (2321,"I2:0000/*010/010*"),
  (2322,"I2:0000/0100/*010"),
  (2331,"I2:0000/*010/0*11"),
  (2396,"I2:0000/0111/*011"),
  (2397,"I2:0000/*011/011*"),
  (2398,"I2:0000/0110/*011"),
  (2399,"I2:0000/*011/01*1"),
  (2402,"I2:0000/0101/*011"),
  (2413,"I2:0000/*011/0*11"),
  (2439,"I2:0000/0100/0101"),
  (2442,"I2:0000/0100/01*1"),
  (2444,"I2:0000/0100/011*"),
  (2445,"I2:0000/0100/0111"),
  (2480,"I2:0000/0101/010*"),
  (2483,"I2:0000/01*0/011*"),
  (2484,"I2:0000/0101/011*"),
  (2485,"I2:0000/010*/011*"),
  (2522,"I2:0000/0101/01*0"),
  (2525,"I2:0000/0101/0110"),
  (2565,"I2:0000/01*0/01*1")]

def codes := catalogue.map Prod.fst

theorem catalogue_distinct : codes.length = 134 ∧ codes.Nodup := by decide +kernel

/-- A compact two-sided table; only legal ternary rows with x≤y≤40
need to be checked after independent row switches. -/
private def checkRow (m x : ℕ) : Bool :=
  (List.range 41).all fun y =>
    x>y || admissible (2*m) x y == codes.contains (orbitCode m x y)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem table :
    (List.range 2).all (fun m => (List.range 41).all (checkRow m)) = true := by
  decide +kernel

theorem census (m x y : ℕ) (hm : m < 2) (hxy : x≤y) (hy : y≤40) :
    admissible (2*m) x y = true ↔ orbitCode m x y ∈ codes := by
  have B := List.all_eq_true.mp table m (List.mem_range.mpr hm)
  have C := List.all_eq_true.mp B x (List.mem_range.mpr (by omega))
  have D := List.all_eq_true.mp C y (List.mem_range.mpr (by omega))
  have E : admissible (2*m) x y = decide (orbitCode m x y ∈ codes) := by
    simpa [show ¬x>y by omega] using D
  simp [E]

/-- Move marker 1 to 0 or 3 to 2, then orient and sort the lower rows. -/
def initialRows (marker : Fin 4) (q r : Fin 81) : ℕ × ℕ :=
  let swap := match marker.val with | 1 => swapCorner | 3 => swapEdge | _ => id
  let a := orient (swap q.val)
  let b := orient (swap r.val)
  (min a b,max a b)

theorem normalized_census (marker : Fin 4) (q r : Fin 81) :
    let m := marker.val / 2
    let xy := initialRows marker q r
    admissible (2*m) xy.1 xy.2 = true ↔ orbitCode m xy.1 xy.2 ∈ codes := by
  dsimp only
  apply census
  · omega
  · unfold initialRows
    exact (min_le_left ..).trans (le_max_left ..)
  · have bounded (z : ℕ) : orient z≤40 := by unfold orient; omega
    exact max_le (bounded _) (bounded _)

#print axioms catalogue_distinct
#print axioms normalized_census
end ThreePrimeResidual.Audit
