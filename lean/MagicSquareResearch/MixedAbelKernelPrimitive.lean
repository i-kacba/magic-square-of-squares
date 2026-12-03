import MagicSquareResearch.MixedCantorLog
import MagicSquareResearch.MixedChabautyDisk
import Mathlib.Topology.MetricSpace.Contracting

/-! A normalized primitive on the entire residue disk, with a contracting tail. -/
namespace MagicSquareCenter.MixedAbelKernel

open Filter Topology MixedCantorLog MixedChabautyDisk
open scoped PowerSeries
noncomputable section

local instance primeSevenAtPrimitive : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "Z₇" => ℤ_[7]
local notation "Q₇" => ℚ_[7]

private theorem norm_seven : ‖(7:Q₇)‖=(1:ℝ)/7 := by
  simpa only [Nat.cast_ofNat,one_div] using (Padic.norm_p (p:=7))

private theorem sum_bound {f : ℕ → Q₇} (hf : Summable f) {r : ℝ} (rn : 0≤r)
    (bound : ∀ n, ‖f n‖≤r) : ‖∑' n, f n‖≤r := by
  have H (s : Finset ℕ) : ‖∑ n ∈ s, f n‖≤r := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa
    | insert n s h ih =>
      rw [Finset.sum_insert h]
      exact (Padic.nonarchimedean _ _).trans (max_le (bound n) ih)
  exact le_of_tendsto hf.hasSum.norm (Eventually.of_forall H)

private theorem power_difference {x y : Q₇} (hx : ‖x‖≤1) (hy : ‖y‖≤1) (n : ℕ) :
    ‖x^n-y^n‖≤‖x-y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show x^(n+1)-y^(n+1)=x^n*(x-y)+(x^n-y^n)*y by ring]
    apply (Padic.nonarchimedean _ _).trans
    apply max_le
    · rw [norm_mul,norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hy).trans ih

def tailCoefficient (W : Z₇⟦X⟧) (n : ℕ) : Q₇ :=
  tailTerm (coefficients W) 7 n / 7

theorem tail_coefficient_bound (W : Z₇⟦X⟧) (n : ℕ) :
    ‖tailCoefficient W n‖≤(1:ℝ)/7*((3:ℝ)/7)^n := by
  have H := tail_term_norm_le (fun k => (PowerSeries.coeff k W).property)
    (q:=(7:Q₇)) (by rw [norm_seven]) n
  change ‖tailTerm (coefficients W) 7 n‖≤_ at H
  rw [tailCoefficient,norm_div,norm_seven]
  refine (div_le_div_of_nonneg_right H (by norm_num)).trans_eq ?_
  rw [norm_seven]
  ring

private def tailFunction (W : Z₇⟦X⟧) (r : Z₇) (n : ℕ) : Q₇ :=
  tailCoefficient W n * (r:Q₇)^(n+2)

private theorem tail_function_summable (W : Z₇⟦X⟧) (r : Z₇) :
    Summable (tailFunction W r) := by
  apply ((summable_geometric_of_lt_one (show (0:ℝ)≤3/7 by norm_num) (by norm_num)).mul_left
    ((1:ℝ)/7)).of_norm_bounded
  intro n
  rw [tailFunction,norm_mul,norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) r.property)).trans
    (tail_coefficient_bound W n)

private theorem coefficient_uniform (W : Z₇⟦X⟧) (n : ℕ) :
    ‖tailCoefficient W n‖≤(1:ℝ)/7 :=
  (tail_coefficient_bound W n).trans
    (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num)))

def remainder (W : Z₇⟦X⟧) (r : Z₇) : Z₇ :=
  ⟨∑' n, tailFunction W r n,
    (sum_bound (tail_function_summable W r) (show (0:ℝ)≤1/7 by norm_num) fun n => by
      rw [tailFunction,norm_mul,norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) r.property)).trans
        (coefficient_uniform W n)).trans (by norm_num)⟩

theorem remainder_zero_residue (W : Z₇⟦X⟧) (r : Z₇) :
    residue7 (remainder W r)=0 := by
  apply (residue_eq_zero_iff_small _).mpr
  change ‖∑' n, tailFunction W r n‖<1
  apply lt_of_le_of_lt (sum_bound (tail_function_summable W r) (show (0:ℝ)≤1/7 by norm_num) _) (by norm_num)
  intro n
  rw [tailFunction,norm_mul,norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) r.property)).trans
    (coefficient_uniform W n)

theorem remainder_lipschitz (W : Z₇⟦X⟧) (r s : Z₇) :
    ‖remainder W r-remainder W s‖≤(1:ℝ)/7*‖r-s‖ := by
  change ‖(∑' n, tailFunction W r n)-(∑' n, tailFunction W s n)‖≤
    (1:ℝ)/7*‖(r:Q₇)-(s:Q₇)‖
  rw [←(tail_function_summable W r).tsum_sub (tail_function_summable W s)]
  apply sum_bound ((tail_function_summable W r).sub (tail_function_summable W s)) (by positivity)
  intro n
  simp only [tailFunction,←mul_sub,norm_mul]
  exact mul_le_mul (coefficient_uniform W n) (power_difference r.property s.property _) (norm_nonneg _) (by norm_num)

def primitiveDivSeven (W : Z₇⟦X⟧) (r : Z₇) : Z₇ :=
  W.constantCoeff*r + remainder W r

theorem primitiveDivSeven_residue (W : Z₇⟦X⟧) (r : Z₇) :
    residue7 (primitiveDivSeven W r)=residue7 W.constantCoeff*residue7 r := by
  rw [primitiveDivSeven,map_add,map_mul,remainder_zero_residue,add_zero]

theorem primitiveDivSeven_coe (W : Z₇⟦X⟧) (r : Z₇) :
    (primitiveDivSeven W r : Q₇)=primitive (coefficients W) (7*(r:Q₇))/7 := by
  have H (n : ℕ) :
      tailFunction W r n = tailTerm (coefficients W) (7*(r:Q₇)) n/7 := by
    simp only [tailFunction,tailCoefficient,tailTerm,mul_pow,div_eq_mul_inv]
    ring
  have E : (((W.constantCoeff*r : Z₇):Q₇))=
      coefficients W 0 * (7*(r:Q₇))/7 := by
    rw [coefficients,PowerSeries.coeff_zero_eq_constantCoeff_apply,PadicInt.coe_mul]
    ring
  change ((W.constantCoeff*r : Z₇):Q₇)+(∑' n, tailFunction W r n)=_
  rw [primitive,add_div,E]
  simp only [H,tsum_div_const]

#print axioms primitiveDivSeven_coe
#print axioms primitiveDivSeven_residue
#print axioms remainder_lipschitz
end
end MagicSquareCenter.MixedAbelKernel
