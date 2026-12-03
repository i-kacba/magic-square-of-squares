import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! A primitive of a bounded 7-adic differential with unit constant coefficient. -/

namespace MagicSquareCenter.MixedChabautyDisk

local instance primeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "Q₇" => ℚ_[7]

open Filter

noncomputable def tailTerm (c : ℕ → Q₇) (q : Q₇) (n : ℕ) : Q₇ :=
  c (n+1) * q^(n+2) * ((n+2 : ℕ) : Q₇)⁻¹

noncomputable def primitive (c : ℕ → Q₇) (q : Q₇) : Q₇ :=
  c 0 * q + ∑' n, tailTerm c q n

private theorem inverse_nat_norm_le (j : ℕ) (hj : j≠0) :
    ‖(j:Q₇)⁻¹‖ ≤ (j:ℝ) := by
  have j0 : (j:Q₇)≠0 := by exact_mod_cast hj
  rw [norm_inv,Padic.norm_eq_zpow_neg_valuation j0,Padic.valuation_natCast,
    zpow_neg,inv_inv,zpow_natCast]
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hj)
    (pow_padicValNat_dvd (p:=7) (n:=j))

private theorem shift_le_pow_three (n : ℕ) : n+3 ≤ 3^(n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    omega

private theorem inverse_shift_norm_le (n : ℕ) :
    ‖((n+2:ℕ):Q₇)⁻¹‖ ≤ (3:ℝ)^n := by
  cases n with
  | zero =>
    have H : ‖(2:Q₇)‖=1 := by
      simpa only [Nat.cast_ofNat] using (Padic.norm_natCast_eq_one_iff (p:=7) (n:=2)).mpr (by decide)
    change ‖(2:Q₇)⁻¹‖ ≤ (3:ℝ)^0
    simp [norm_inv,H]
  | succ n =>
    calc
      _ ≤ ((n.succ+2:ℕ):ℝ) := inverse_nat_norm_le _ (by omega)
      _ ≤ _ := by exact_mod_cast shift_le_pow_three n

/-- A geometric majorant, uniform over the disk `‖q‖ ≤ 1/7`. -/
theorem tail_term_norm_le {c : ℕ → Q₇} (hc : ∀ n, ‖c n‖≤1) {q : Q₇}
    (hq : ‖q‖≤(1:ℝ)/7) (n : ℕ) :
    ‖tailTerm c q n‖ ≤ ‖q‖^2 * ((3:ℝ)/7)^n := by
  rw [tailTerm,norm_mul,norm_mul,norm_pow]
  calc
    _ ≤ 1*‖q‖^(n+2)*(3:ℝ)^n :=
      mul_le_mul (mul_le_mul_of_nonneg_right (hc _) (by positivity))
        (inverse_shift_norm_le n) (norm_nonneg _) (by positivity)
    _ = ‖q‖^2 * (3*‖q‖)^n := by rw [one_mul,pow_add,mul_pow]; ring
    _ ≤ _ := by
      gcongr
      linarith only [hq]

theorem tail_summable {c : ℕ → Q₇} (hc : ∀ n, ‖c n‖≤1) {q : Q₇}
    (hq : ‖q‖≤(1:ℝ)/7) : Summable (tailTerm c q) :=
  ((summable_geometric_of_lt_one (show (0:ℝ)≤3/7 by norm_num) (by norm_num)).mul_left
    (‖q‖^2)).of_norm_bounded (tail_term_norm_le hc hq)

/-- The ultrametric inequality bounds the whole tail by the square of the
parameter norm, with no factor for the number of terms. -/
theorem tail_norm_le {c : ℕ → Q₇} (hc : ∀ n, ‖c n‖≤1) {q : Q₇}
    (hq : ‖q‖≤(1:ℝ)/7) :
    ‖∑' n, tailTerm c q n‖ ≤ ‖q‖^2 := by
  have term (n : ℕ) : ‖tailTerm c q n‖≤‖q‖^2 := by
    refine (tail_term_norm_le hc hq n).trans ?_
    have H : ((3:ℝ)/7)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left H (sq_nonneg ‖q‖)
  have sums (s : Finset ℕ) : ‖∑ n ∈ s, tailTerm c q n‖≤‖q‖^2 := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx]
      exact (Padic.nonarchimedean _ _).trans (max_le (term x) ih)
  exact le_of_tendsto ((tail_summable hc hq).hasSum.norm) (Eventually.of_forall sums)

/-- A unit linear term dominates the tail on the entire maximal-ideal disk. -/
theorem primitive_norm {c : ℕ → Q₇} (hc : ∀ n, ‖c n‖≤1) (hu : ‖c 0‖=1)
    {q : Q₇} (hq : ‖q‖≤(1:ℝ)/7) :
    ‖primitive c q‖=‖q‖ := by
  rcases eq_or_ne q 0 with rfl|nonzero
  · simp [primitive,tailTerm]
  have front : ‖c 0*q‖=‖q‖ := by rw [norm_mul,hu,one_mul]
  have smaller : ‖∑' n, tailTerm c q n‖ < ‖c 0*q‖ := by
    rw [front]
    refine (tail_norm_le hc hq).trans_lt ?_
    have P := norm_pos_iff.mpr nonzero
    nlinarith only [mul_lt_mul_of_pos_left (show ‖q‖<1 by linarith only [hq]) P]
  rw [primitive,Padic.add_eq_max_of_ne (ne_of_gt smaller),max_eq_left smaller.le,front]

theorem primitive_eq_zero_iff {c : ℕ → Q₇} (hc : ∀ n, ‖c n‖≤1) (hu : ‖c 0‖=1)
    {q : Q₇} (hq : ‖q‖≤(1:ℝ)/7) : primitive c q=0 ↔ q=0 := by
  rw [← norm_eq_zero,primitive_norm hc hu hq,norm_eq_zero]

theorem primitive_eq_zero_iff_seven_mul {c : ℕ → Q₇}
    (hc : ∀ n, ‖c n‖≤1) (hu : ‖c 0‖=1) (z : ℤ_[7]) :
    primitive c (7*(z:Q₇))=0 ↔ z=0 := by
  have zle : ‖(z:Q₇)‖≤1 := z.property
  have seven : ‖(7:Q₇)‖=(1:ℝ)/7 := by
    simpa only [Nat.cast_ofNat,one_div] using (Padic.norm_p (p:=7))
  have small : ‖(7:Q₇)*(z:Q₇)‖≤(1:ℝ)/7 := by
    rw [norm_mul,seven]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left zle (show (0:ℝ)≤1/7 by norm_num)
  rw [primitive_eq_zero_iff hc hu small]
  simp

#print axioms tail_summable
#print axioms tail_norm_le
#print axioms primitive_norm
#print axioms primitive_eq_zero_iff_seven_mul

end MagicSquareCenter.MixedChabautyDisk
