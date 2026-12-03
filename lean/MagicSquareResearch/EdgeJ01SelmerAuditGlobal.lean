import Mathlib.Data.Rat.Sqrt
import Mathlib.Data.ZMod.Basic

/-! Kernel data for the global part of the full 2-descent on the 01 quotient.

The descent algebra of `W² = Z(Z²-22411620)(Z²-22176000)` is
`ℚ × ℚ(√105) × ℚ(√385)` with `S = {2,3,5,7,11,17}`. For the two quadratic
fields this file checks that the S-generators of `EdgeOtherJacobiansFullTwo`
are integral S-units, computes their valuation vectors at all primes above `S`
(split primes through independent `p`-adic roots), and shows that these
vectors span a lattice of index 2. With the mod-5 obstruction to an element of
norm `±2`, this is the exact valuation lattice of the S-units. It also checks
the unit inputs and the local 2-torsion dimensions. -/

namespace MagicSquares.Witness.EdgeSieve.EdgeJ01SelmerAudit

/-- `(c,d)` stands for `c + d√D`. -/
abbrev Q2 := ℚ × ℚ

def vZ (p : ℕ) : ℤ → ℕ → ℕ
  | _, 0 => 0
  | n, k+1 => if n ≠ 0 ∧ n % (p : ℤ) = 0 then vZ p (n / (p : ℤ)) k + 1 else 0

def vQ (p : ℕ) (q : ℚ) : ℤ := (vZ p q.num 300 : ℤ) - (vZ p (q.den : ℤ) 300 : ℤ)

def sPrimes : List ℕ := [2,3,5,7,11,17]

def stripS (n : ℤ) : ℤ := sPrimes.foldl (fun (m : ℤ) (p : ℕ) => m / (p : ℤ)^(vZ p m 300)) n

def isSUnit (q : ℚ) : Bool := q != 0 && (stripS q.num).natAbs == 1 && stripS (q.den : ℤ) == 1

def nrm (D : ℕ) (u : Q2) : ℚ := u.1^2 - (D : ℚ)*u.2^2

/-- `2c,2d` are integers of equal parity, i.e. `c+d√D ∈ ℤ[(1+√D)/2]` for `D ≡ 1 mod 4`. -/
def integral (u : Q2) : Bool :=
  (2*u.1).den == 1 && (2*u.2).den == 1 && ((2*u.1).num - (2*u.2).num) % 2 == 0

/-- A prime above `p`: split with `√D ↦ r (mod p^k)`, ramified, or inert. -/
inductive Col where
  | split (p : ℕ) (r : ℤ) (k : ℕ)
  | ram (p : ℕ)
  | inert (p : ℕ)

def colVal (D : ℕ) (u : Q2) : Col → ℤ
  | .split p r _ => vQ p (u.1 + u.2*(r : ℚ))
  | .ram p => vQ p (nrm D u)
  | .inert p => vQ p (nrm D u) / 2

/-- Precision and decomposition checks. At a split prime the true root `ρ` satisfies
`v(ρ-r) ≥ k` (odd `p`) or `≥ k-1` (`p=2`), so `v(c+dρ)=v(c+dr)` under the margin. -/
def colSafe (D : ℕ) (u : Q2) : Col → Bool
  | .split p r k => ((r^2 - (D : ℤ)) % (p : ℤ)^k == 0) && (r % (p : ℤ) != 0) &&
      (if p == 2 then D % 8 == 1 else true) &&
      (u.2 == 0 || (u.1 + u.2*(r : ℚ) != 0 &&
        decide (vQ p (u.1 + u.2*(r : ℚ)) + 1 ≤ vQ p u.2 + (k : ℤ) - (if p == 2 then 1 else 0))))
  | .ram p => p != 2 && D % p == 0 && D % (p*p) != 0
  | .inert p => p != 2 && D % p != 0 &&
      ((D : ℤ)^((p-1)/2) % (p : ℤ) == (p : ℤ) - 1) && vQ p (nrm D u) % 2 == 0

def r105 : ℤ := 49082247769453
def r385 : ℤ := 40853554182337
def r385three : ℤ := 97695002022034

def cols105 : List Col :=
  [.split 2 r105 48, .split 2 (-r105) 48, .ram 3, .ram 5, .ram 7, .inert 11, .inert 17]
def cols385 : List Col :=
  [.split 2 r385 48, .split 2 (-r385) 48, .split 3 r385three 30, .split 3 (-r385three) 30,
   .ram 5, .ram 7, .ram 11, .inert 17]

/-- The S-generators listed in `EdgeOtherJacobiansFullTwo` (besides `-1` and the unit). -/
def gens105 : List Q2 := [(-11/2,-1/2),(2,0),(9/2,-1/2),(-10,-1),(7/2,1/2),(11,0),(17,0)]
def gens385 : List Q2 :=
  [(59/2,3/2),(2,0),(569/2,29/2),(-19/2,1/2),(255/2,-13/2),(21/2,1/2),(726,37),(17,0)]

def valTable (D : ℕ) (cols : List Col) (gens : List Q2) : List (List ℤ) :=
  gens.map (fun u => cols.map (colVal D u))

def table105 : List (List ℤ) :=
  [[2,0,0,0,0,0,0],[1,1,0,0,0,0,0],[1,0,1,0,0,0,0],[0,0,0,1,0,0,0],
   [1,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]]
def table385 : List (List ℤ) :=
  [[0,2,0,0,0,0,0,0],[1,1,0,0,0,0,0,0],[0,1,0,1,0,0,0,0],[0,1,1,0,0,0,0,0],
   [0,1,0,0,1,0,0,0],[0,1,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]]

/-- Determinant by exact elimination over `ℚ`, moving the first usable pivot to the top. -/
def detAux : ℕ → List (List ℚ) → ℚ
  | 0, _ => 1
  | _+1, [] => 1
  | n+1, rows =>
    match rows.findIdx? (fun r => r.headD 0 != 0) with
    | none => 0
    | some i =>
      let piv := rows.getD i []
      let a := piv.headD 0
      let sgn : ℚ := if i % 2 == 0 then 1 else -1
      let red := (rows.eraseIdx i).map (fun r =>
        (List.zipWith (fun x y => x - (r.headD 0 / a)*y) r piv).tail)
      sgn * a * detAux n red

def det (m : List (List ℤ)) : ℚ := detAux m.length (m.map (·.map (fun z => (z : ℚ))))

theorem generators_are_integral_S_units :
    (gens105 ++ gens385).all integral = true ∧
    gens105.all (fun u => isSUnit (nrm 105 u)) = true ∧
    gens385.all (fun u => isSUnit (nrm 385 u)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
theorem valuation_tables :
    gens105.all (fun u => cols105.all (colSafe 105 u)) = true ∧
    gens385.all (fun u => cols385.all (colSafe 385 u)) = true ∧
    valTable 105 cols105 gens105 = table105 ∧
    valTable 385 cols385 gens385 = table385 := by
  decide +kernel

theorem index_two : det table105 = 2 ∧ det table385 = 2 := by
  decide +kernel

/-- An integral element of norm `±2` would give `u²-Dv² = ±8` with `5 ∣ D`. -/
theorem no_norm_two :
    105 % 5 = 0 ∧ 385 % 5 = 0 ∧ ∀ u : ZMod 5, u^2 ≠ 8 ∧ u^2 ≠ -8 := by
  decide +kernel

/-- Unit inputs: norm one, and neither `(a±1)/2` is a rational square. -/
theorem unit_inputs :
    (41 : ℤ)^2 - 105*4^2 = 1 ∧ (95831 : ℤ)^2 - 385*4884^2 = 1 ∧
    ¬ IsSquare (20 : ℚ) ∧ ¬ IsSquare (21 : ℚ) ∧
    ¬ IsSquare (47915 : ℚ) ∧ ¬ IsSquare (47916 : ℚ) := by
  decide +kernel

/-- `D` is a square in `ℚ_p` (for `D` with `p²∤D`). -/
def sqQp (p : ℕ) (D : ℕ) : Bool :=
  if D % p == 0 then false
  else if p == 2 then D % 8 == 1
  else (D : ℤ)^((p-1)/2) % (p : ℤ) == 1

/-- Number of factors of `Z(Z²-462²·105)(Z²-240²·385)` over `ℚ_p`, minus one, plus `2[p=2]`. -/
def localDim (p : ℕ) : ℕ :=
  (1 + (if sqQp p 105 then 2 else 1) + (if sqQp p 385 then 2 else 1)) - 1 + (if p == 2 then 2 else 0)

theorem local_dimensions :
    sPrimes.map localDim = [6,3,2,2,2,2] ∧
    ((22411620 : ℤ) = 462^2*105 ∧ (22176000 : ℤ) = 240^2*385) := by
  decide +kernel

#print axioms generators_are_integral_S_units
#print axioms valuation_tables
#print axioms index_two
#print axioms no_norm_two
#print axioms unit_inputs
#print axioms local_dimensions

end MagicSquares.Witness.EdgeSieve.EdgeJ01SelmerAudit
