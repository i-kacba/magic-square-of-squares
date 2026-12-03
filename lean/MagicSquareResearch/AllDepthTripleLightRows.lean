import MagicSquareResearch.AllDepthDoublePair
import MagicSquareResearch.SquareOrthant

/-! The six row types of a signed 1:1:1:2 normal at arbitrary depth. -/
namespace MagicSquareCenter.AllDepthTripleLight

open ThreePrimeResidual GaussianWords GlobalQuartet PhaseRelations
open MagicSquareSupportTorus (ExtremalRow)

def coefficient (heavy : Fin 4) (sign : Fin 4 → Bool) (j : Fin 4) : ℤ :=
  (if j = heavy then 2 else 1) * signInt (sign j)

def columnSign (heavy : Fin 4) (sign : Fin 4 → Bool) (j : Fin 4) : Bool :=
  if j = heavy then !(sign j) else sign j

/-- After orienting the heavy entry positively, a light tag marks either
the zero light entry or the unique negative light entry. -/
def pattern (heavy tag : Fin 4) (half : Bool) (j : Fin 4) : ℚ :=
  if j = heavy then (if half then 1 / 2 else 1)
  else if j = tag then (if half then -1 else 0) else 1

def linearCoeff (heavy j : Fin 4) : ℚ := if j = heavy then -2 else 1

private def forcedRow (heavy exception : Fin 4) (sg : Fin 4 → Bool) (j : Fin 4) : ℚ :=
  if j = exception then
    -(∑ l ∈ Finset.univ.erase exception, linearCoeff heavy l * (signInt (sg l) : ℚ)) /
      linearCoeff heavy exception
  else (signInt (sg j) : ℚ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem table :
    ∀ (heavy exception : Fin 4) (sg : Fin 4 → Bool), |forcedRow heavy exception sg exception| ≤ 1 →
      ∃ (tag : Fin 4) (half orient : Bool), tag ≠ heavy ∧
        ∀ j, (signInt orient : ℚ) * forcedRow heavy exception sg j = pattern heavy tag half j := by
  decide +kernel

/-- The direction equation fills the only entry not already known to be
a sign. Its bound leaves just three zero-light and three half-heavy types. -/
theorem row_pattern (heavy : Fin 4) (w : Fin 4 → ℚ) (extreme : ExtremalRow w)
    (dot : (∑ j, linearCoeff heavy j * w j) = 0) :
    ∃ (tag : Fin 4) (half orient : Bool), tag ≠ heavy ∧
      ∀ j, (signInt orient : ℚ) * w j = pattern heavy tag half j := by
  classical
  obtain ⟨B, exception, ends⟩ := extreme
  let sg (j : Fin 4) : Bool := decide (w j = 1)
  have pick (j : Fin 4) (ne : j ≠ exception) : (signInt (sg j) : ℚ) = w j := by
    have H : |w j| = |(1 : ℚ)| := by simpa only [abs_one] using ends j ne
    rcases abs_eq_abs.mp H with H | H
    · simp [sg, signInt, H]
    · norm_num [sg, signInt, H]
  have sumEq : (∑ l ∈ Finset.univ.erase exception, linearCoeff heavy l * (signInt (sg l) : ℚ)) =
      ∑ l ∈ Finset.univ.erase exception, linearCoeff heavy l * w l := by
    apply Finset.sum_congr rfl
    intro l mem
    rw [pick l (Finset.mem_erase.mp mem).1]
  have nonzero : linearCoeff heavy exception ≠ 0 := by
    unfold linearCoeff
    split <;> norm_num
  have E : w = forcedRow heavy exception sg := by
    funext j
    by_cases same : j = exception
    · subst j
      rw [forcedRow, if_pos rfl, sumEq]
      apply (eq_div_iff nonzero).mpr
      rw [←Finset.sum_erase_add (s := Finset.univ)
        (fun l => linearCoeff heavy l * w l) (Finset.mem_univ exception)] at dot
      linear_combination dot
    · simp only [forcedRow, if_neg same, pick j same]
  rw [E]
  exact table heavy exception sg (E ▸ B exception)

private theorem abs_signed (r s : Bool) (w : ℚ) :
    |(signInt r : ℚ) * (signInt s : ℚ) * w| = |w| := by
  cases r <;> cases s <;> simp [signInt]

theorem half_depth {k j : ℕ} (hk : 0 < k) (half : |weight k j| = 1 / 2) :
    ∃ a : ℕ, 0 < a ∧ k = 2 * a ∧ (j = a ∨ j = 3 * a) := by
  have right : |(1 : ℚ) / 2| = 1 / 2 := by norm_num
  rw [←right] at half
  have K : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  rcases abs_eq_abs.mp half with p | n
  · have E := (div_eq_iff K).mp p
    have B : (2 : ℚ) * (j : ℚ) = 3 * (k : ℚ) := by linarith
    have L : 2 * j = 3 * k := by exact_mod_cast B
    exact ⟨k / 2, by omega, by omega, Or.inr (by omega)⟩
  · have E := (div_eq_iff K).mp n
    have B : (2 : ℚ) * (j : ℚ) = (k : ℚ) := by linarith
    have L : 2 * j = k := by exact_mod_cast B
    exact ⟨k / 2, by omega, by omega, Or.inl (by omega)⟩

private theorem coeff_eq (heavy : Fin 4) (sg : Fin 4 → Bool) (j : Fin 4) :
    linearCoeff heavy j * (signInt (columnSign heavy sg j) : ℚ) = (coefficient heavy sg j : ℚ) := by
  by_cases same : j = heavy
  · subst j
    cases b : sg heavy <;> norm_num [linearCoeff, columnSign, coefficient, signInt, b]
  · norm_num [linearCoeff, columnSign, coefficient, same]

/-- At each prime of a primitive board the actual row is one of the six
types, up to row orientation and the signs of the original normal. -/
theorem physical_rows {e : ℕ} {a b : ℤ} (he : 0 < e)
    (prim : Primitive (grid ((e : ℤ)^2) a b))
    (sq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i) = (i : ℕ)) (bound : ∀ i j, idx i j ≤ 2 * e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)| = |directions a b j|)
    (heavy : Fin 4) (sg : Fin 4 → Bool)
    (K : (fun j => (coefficient heavy sg j : ℚ)) ∈ LinearMap.ker (valuationMatrix e idx).mulVecLin) :
    ∃ (tag : e.primeFactors → Fin 4) (half r : e.primeFactors → Bool),
      (∀ i, tag i ≠ heavy) ∧
      (∀ i j, (signInt (r i) : ℚ) * (signInt (columnSign heavy sg j) : ℚ) *
        weight (e.factorization i) (idx i j) = pattern heavy (tag i) (half i) j) ∧
      ∀ i, half i = true →
        ∃ d : ℕ, 0 < d ∧ e.factorization i = 2 * d ∧ (idx i heavy = d ∨ idx i heavy = 3 * d) := by
  let R (i : e.primeFactors) (j : Fin 4) := weight (e.factorization i) (idx i j)
  let W (i : e.primeFactors) (j : Fin 4) := (signInt (columnSign heavy sg j) : ℚ) * R i j
  have bounded (i) : ExtremalRow (W i) := by
    obtain ⟨cap, exception, ends⟩ := row_extremal he prim sq π idx norm bound fit i
    have abs_eq (j) : |W i j| = |R i j| := by
      have C : (signInt true : ℚ) = 1 := by decide
      change |(signInt (columnSign heavy sg j) : ℚ) * R i j| = |R i j|
      simpa only [C, one_mul] using abs_signed true (columnSign heavy sg j) (R i j)
    exact ⟨fun j => (abs_eq j).trans_le (cap j), exception, fun j ne => (abs_eq j).trans (ends j ne)⟩
  have dot (i) : (∑ j, linearCoeff heavy j * W i j) = 0 := by
    have E := congrFun (LinearMap.mem_ker.mp K) i
    change (∑ j, R i j * (coefficient heavy sg j : ℚ)) = 0 at E
    rw [←E]
    apply Finset.sum_congr rfl
    intro j _
    change linearCoeff heavy j * ((signInt (columnSign heavy sg j) : ℚ) * R i j) =
      R i j * (coefficient heavy sg j : ℚ)
    rw [←mul_assoc, coeff_eq, mul_comm]
  choose tag half r ne shape using fun i => row_pattern heavy (W i) (bounded i) (dot i)
  have row (i j) : (signInt (r i) : ℚ) * (signInt (columnSign heavy sg j) : ℚ) *
      R i j = pattern heavy (tag i) (half i) j := by
    simpa only [W, mul_assoc] using shape i j
  refine ⟨tag, half, r, ne, row, fun i h => ?_⟩
  have E := congrArg abs (row i heavy)
  rw [abs_signed, pattern, if_pos rfl, h] at E
  exact half_depth (BinaryDepthPhase.depth_pos he i) (by norm_num at E ⊢; exact E)

#print axioms row_pattern
#print axioms half_depth
#print axioms physical_rows

end MagicSquareCenter.AllDepthTripleLight
