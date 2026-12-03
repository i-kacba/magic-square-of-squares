import MagicSquareResearch.WitnessEdgeSieve
import MagicSquareResearch.Descent195Classes
import MagicSquareResearch.WitnessOneDescent

/-! Local certificates linking the three signed tests to one global Kummer class. -/

namespace MagicSquares.Witness.EdgeSieve

open MagicSquareDescent195
open OneDescent (descentForm)

private def squareMask (p : ℕ) : ℕ :=
  match p with
  | 19 => 199411
  | 29 => 332473075
  | 81 => 690823977437607959799443
  | _ => 0

def squareResidue {p : ℕ} (a : ZMod p) : Bool := (squareMask p).testBit a.val

private theorem squares_in_masks :
    (∀ a : ZMod 19, squareResidue (a * a) = true) ∧
    (∀ a : ZMod 29, squareResidue (a * a) = true) ∧
    (∀ a : ZMod 81, squareResidue (a * a) = true) := by
  decide +kernel

abbrev leftClass : Tuple := ![2, 13, 37, 962]
abbrev rightClass : Tuple := ![539682, 1887, 143, 2]

private def localTests {p : ℕ} (c : Tuple) (m n y : ZMod p) : Prop :=
  (m ≠ 0 ∨ n ≠ 0) ∧ y ^ 2 = cubic m n ∧
  (∀ i, squareResidue ((c i : ZMod p) * factors m n i) = true) ∧
  squareResidue (testA m n y) = true ∧ squareResidue (testA m n (-y)) = true ∧
  squareResidue (testB m n y) = true ∧ squareResidue (testB m n (-y)) = true ∧
  squareResidue (testC m n y) = true ∧ squareResidue (testC m n (-y)) = true

private def kummerTests {p : ℕ} (m n d : ZMod p) : Prop :=
  d ≠ 0 ∧ squareResidue (d * (m * n)) = true ∧
    squareResidue (d * ((m + 51*n) * (m + 4851*n))) = true

private instance {p : ℕ} (c : Tuple) (m n y : ZMod p) :
    Decidable (localTests c m n y) := by
  unfold localTests
  infer_instance

private instance {p : ℕ} (m n d : ZMod p) : Decidable (kummerTests m n d) := by
  unfold kummerTests
  infer_instance

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 15000 in
private theorem table19 :
    (∀ m n y : ZMod 19, localTests leftClass m n y →
      ∀ d : ZMod 19, kummerTests m n d → squareResidue d = true) ∧
    (∀ m n y : ZMod 19, localTests rightClass m n y →
      ∀ d : ZMod 19, kummerTests m n d → squareResidue d = false) := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 15000 in
private theorem table29 :
    (∀ m n y : ZMod 29, localTests leftClass m n y →
      ∀ d : ZMod 29, kummerTests m n d → squareResidue d = false) ∧
    (∀ m n y : ZMod 29, localTests rightClass m n y →
      ∀ d : ZMod 29, kummerTests m n d → squareResidue d = true) := by
  decide +kernel

private abbrev badChart (d : ℕ) : Prop :=
  (∀ t : ZMod 81, squareResidue (descentForm (4902 : ZMod 81) (247401 / d : ℕ) (d : ℕ) t 1) = false) ∧
  (∀ t : ZMod 81, squareResidue (descentForm (4902 : ZMod 81) (247401 / d : ℕ) (d : ℕ) 1 t) = false)

set_option maxHeartbeats 3000000 in
private theorem table81 : ∀ d ∈ (3927 : ℕ).divisors,
    squareResidue (d : ZMod 19) = squareResidue (d : ZMod 29) ∨ badChart d := by
  decide +kernel

private theorem noQuartic81 (d : ℕ) (h : badChart d) :
    ¬ Quartic (d : ℤ) 4902 (247401 / (d : ℤ)) := by
  rintro ⟨r, s, w, cp, eq⟩
  let R := ZMod (3^4)
  have he : (w : R)^2 =
      descentForm (4902 : R) (247401 / (d : ℕ) : ℕ) (d : ℕ) (r : R) s := by
    have hdiv : (247401 : ℤ) / (d : ℤ) = ((247401 / d : ℕ) : ℤ) := by
      exact (Int.natCast_ediv 247401 d).symm
    rw [hdiv] at eq
    have hc := congrArg (Int.castRingHom R) eq
    simp only [map_add, map_mul, map_pow, map_ofNat] at hc
    exact hc
  have unit_of (z : ℤ) (hz : ¬3 ∣ z.natAbs) : IsUnit (z : R) := by
    have h₀ := (ZMod.isUnit_natCast_iff_not_dvd_pow (by decide : Nat.Prime 3)
      (by decide : 0 < (4 : ℕ)) (a := z.natAbs)).mpr hz
    have h₁ : IsUnit ((|z| : ℤ) : R) := by rwa [← Int.natCast_natAbs, Int.cast_natCast]
    by_cases hz' : 0 ≤ z
    · rwa [abs_of_nonneg hz'] at h₁
    · rw [abs_of_neg (lt_of_not_ge hz'), Int.cast_neg] at h₁
      simpa [R] using h₁.neg
  have chart (u : R) : ((w : R)*u^2)^2 =
      descentForm (4902 : R) (247401 / (d : ℕ) : ℕ) (d : ℕ) ((r : R)*u) ((s : R)*u) := by
    unfold descentForm at he ⊢
    linear_combination u^4*he
  have inv (z : R) (hz : IsUnit z) : ∃ u : R, z*u = 1 := by
    refine ⟨↑hz.unit⁻¹, ?_⟩
    calc
      _ = (↑hz.unit : R) * ↑hz.unit⁻¹ := congrArg (fun w : R => w * ↑hz.unit⁻¹) hz.unit_spec.symm
      _ = 1 := by simp
  have check (a : R) : squareResidue (a^2) = true := by
    simpa only [pow_two] using squares_in_masks.2.2 a
  by_cases hs : 3 ∣ s.natAbs
  · have hr : ¬3 ∣ r.natAbs := by
      intro hr
      have cop := Int.isCoprime_iff_nat_coprime.mp cp
      exact (by decide : ¬ (3 : ℕ) ∣ 1) (cop.gcd_eq_one ▸ Nat.dvd_gcd hr hs)
    obtain ⟨u, hu⟩ := inv _ (unit_of r hr)
    have hEq := chart u
    rw [hu] at hEq
    exact Bool.false_ne_true ((h.2 _).symm.trans (hEq ▸ check _))
  · obtain ⟨u, hu⟩ := inv _ (unit_of s hs)
    have hEq := chart u
    rw [hu] at hEq
    exact Bool.false_ne_true ((h.1 _).symm.trans (hEq ▸ check _))

theorem kummer_same_character {d : ℤ} (pos : 0 < d) (hs : Squarefree d) (hd : d ∣ 247401)
    (hq : Quartic d 4902 (247401 / d)) :
    squareResidue (d : ZMod 19) = squareResidue (d : ZMod 29) := by
  have hd' : d ∣ 3927 := (hs.dvd_pow_iff_dvd (by decide : (3 : ℕ) ≠ 0)).mp
    (hd.trans (by decide : (247401 : ℤ) ∣ 3927^3))
  lift d to ℕ using pos.le
  have hmem : d ∈ (3927 : ℕ).divisors :=
    Nat.mem_divisors.mpr ⟨by exact_mod_cast hd', by decide⟩
  rcases table81 d hmem with he | he
  · simpa using he
  · exact (noQuartic81 d he hq).elim

private theorem not_both_zero {p : ℕ} [NeZero p] (hp : 1 < p) {m n : ℤ}
    (cp : IsCoprime m n) : (m : ZMod p) ≠ 0 ∨ (n : ZMod p) ≠ 0 := by
  by_contra! h
  obtain ⟨a, b, e⟩ := cp
  have he := congrArg (fun z : ℤ => (z : ZMod p)) e
  push_cast at he
  rw [h.1, h.2, mul_zero, mul_zero, add_zero] at he
  let : Fact (1 < p) := ⟨hp⟩
  have := ZMod.nontrivial p
  exact zero_ne_one he

private theorem local_data {p : ℕ} [NeZero p]
    (hp : 1 < p) (hmask : ∀ a : ZMod p, squareResidue (a * a) = true)
    {c k : Tuple} {m n y d : ℤ} (cp : IsCoprime m n)
    (hf : ∀ i, factors m n i = (c i : ℤ)*(k i : ℤ)^2)
    (hr : Residual m n y) (hs : Residual m n (-y))
    (hd : (d : ZMod p) ≠ 0)
    (hK : IsSquare (d * (m * n)) ∧ IsSquare (d * ((m + 51*n) * (m + 4851*n)))) :
    localTests c (m : ZMod p) n y ∧ kummerTests (m : ZMod p) n d := by
  have sq {a : ℤ} (h : IsSquare a) : squareResidue (a : ZMod p) = true := by
    obtain ⟨b, rfl⟩ := h
    simpa only [Int.cast_mul] using hmask b
  have fac (i : Fin 4) : IsSquare ((c i : ℤ) * factors m n i) := by
    rw [hf]
    exact ⟨(c i : ℤ) * (k i : ℤ), by ring⟩
  have hc : (y : ZMod p)^2 = cubic (m : ZMod p) n := by
    simpa [cubic] using congrArg (fun z : ℤ => (z : ZMod p)) hr.1
  refine ⟨⟨not_both_zero hp cp, hc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hd, ?_, ?_⟩
  · intro i
    have he := sq (fac i)
    fin_cases i <;> simpa [factors] using he
  · simpa [testA] using sq hr.2.1
  · simpa [testA] using sq hs.2.1
  · simpa [testB] using sq hr.2.2.1
  · simpa [testB] using sq hs.2.2.1
  · simpa [testC] using sq hr.2.2.2
  · simpa [testC] using sq hs.2.2.2
  · simpa using sq hK.1
  · simpa using sq hK.2

theorem conflicting_characters {c k : Tuple} {m n y d : ℤ}
    (hc : c = leftClass ∨ c = rightClass) (cp : IsCoprime m n)
    (hf : ∀ i, factors m n i = (c i : ℤ)*(k i : ℤ)^2)
    (hr : Residual m n y) (hs : Residual m n (-y)) (hd : d ∣ 247401)
    (hK : IsSquare (d * (m * n)) ∧ IsSquare (d * ((m + 51*n) * (m + 4851*n)))) :
    squareResidue (d : ZMod 19) ≠ squareResidue (d : ZMod 29) := by
  have hu {p : ℕ} [NeZero p] (hp : ¬ (p : ℤ) ∣ 247401) : (d : ZMod p) ≠ 0 :=
    fun h => hp (((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp h).trans hd)
  obtain ⟨L19, K19⟩ := local_data (by decide : 1 < 19) squares_in_masks.1 cp hf hr hs
    (hu (by decide)) hK
  obtain ⟨L29, K29⟩ := local_data (by decide : 1 < 29) squares_in_masks.2.1 cp hf hr hs
    (hu (by decide)) hK
  rcases hc with rfl | rfl
  · rw [table19.1 _ _ _ L19 _ K19, table29.1 _ _ _ L29 _ K29]
    decide
  · rw [table19.2 _ _ _ L19 _ K19, table29.2 _ _ _ L29 _ K29]
    decide

#print axioms kummer_same_character
#print axioms conflicting_characters

end MagicSquares.Witness.EdgeSieve
