import MagicSquareResearch.MixedAbelResidue
import Mathlib.Algebra.Polynomial.Taylor

/-! Boundary and centered expansions of a pole of arbitrary order on a
seven-adic disk. The regular numerator may have infinitely many coefficients. -/
namespace MagicSquareCenter.MixedAbelDiskPole
open Filter Topology
open scoped PowerSeries
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "Q₇" => ℚ_[7]

/-- With U = 1/z, the outer expansion of (z-q)^(-d-1) is
U^(d+1) times this power series. -/
def outerPole (q : Q₇) (d : ℕ) : Q₇⟦X⟧ :=
  PowerSeries.rescale q (PowerSeries.invOneSubPow Q₇ (d+1)).val

theorem outerPole_inverse (q : Q₇) (d : ℕ) :
    outerPole q d*(1-PowerSeries.C q*PowerSeries.X)^(d+1)=1 := by
  have E := congrArg (PowerSeries.rescale q)
    (PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one Q₇ d)
  simpa only [map_mul,map_pow,map_one,map_sub,PowerSeries.rescale_X,outerPole,
    PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose] using E

theorem outerPole_coeff (q : Q₇) (d n : ℕ) :
    (outerPole q d).coeff n=q^n*((d+n).choose d : Q₇) := by
  simp [outerPole,PowerSeries.coeff_rescale,PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]

/-- Coefficient of z^-1 in the product of the disk numerator and the
outer expansion of the pole, after removing its U^(d+1) factor. -/
def outerResidue (c : ℕ → Q₇) (q : Q₇) (d : ℕ) : Q₇ :=
  ∑' n, c (d+n)*(outerPole q d).coeff n

private theorem residue_hasSum (c : ℕ → Q₇) {M : ℝ} (hc : ∀ n, ‖c n‖≤M)
    {q : Q₇} (small : ‖q‖<1) (d : ℕ) :
    HasSum (fun n => c (d+n)*(outerPole q d).coeff n) (outerResidue c q d) := by
  apply Summable.hasSum
  apply ((summable_geometric_of_lt_one (norm_nonneg q) small).mul_left M).of_norm_bounded
  intro n
  have I : ‖(((d+n).choose d : ℕ) : Q₇)‖≤1 := by
    simpa only [Int.cast_natCast] using Padic.norm_int_le_one (((d+n).choose d : ℕ) : ℤ)
  rw [outerPole_coeff,norm_mul,norm_mul,norm_pow]
  have factor : ‖q‖^n*‖(((d+n).choose d : ℕ) : Q₇)‖≤‖q‖^n :=
    mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) I
  exact mul_le_mul (hc _) factor (by positivity) ((norm_nonneg (c (d+n))).trans (hc _))

open Polynomial

/-- Truncate the numerator at degree d+N-1, retaining every lower term. -/
def numerator (c : ℕ → Q₇) (d N : ℕ) : Q₇[X] :=
  (∑ i ∈ Finset.range d, monomial i (c i)) +
    ∑ n ∈ Finset.range N, monomial (d+n) (c (d+n))

theorem taylor_residue (c : ℕ → Q₇) (q : Q₇) (d N : ℕ) :
    ((numerator c d N).taylor q).coeff d =
      ∑ n ∈ Finset.range N, c (d+n)*(outerPole q d).coeff n := by
  rw [taylor_coeff]
  simp only [numerator,map_add,map_sum,hasseDeriv_monomial,eval_add,
    eval_finsetSum,eval_monomial]
  have low : (∑ i ∈ Finset.range d, ((i.choose d : ℕ) : Q₇)*c i*q^(i-d))=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi)]
  rw [low,zero_add]
  apply Finset.sum_congr rfl
  intro n _
  rw [outerPole_coeff,Nat.add_sub_cancel_left]
  ring

/-- The annular residue equals the limit of the local residues at q.
For a polynomial numerator the local residue is exactly the d-th
Taylor coefficient in the parameter z-q. -/
theorem local_residues_tendsto (c : ℕ → Q₇) {M : ℝ} (hc : ∀ n, ‖c n‖≤M)
    {q : Q₇} (small : ‖q‖<1) (d : ℕ) :
    Tendsto (fun N => ((numerator c d N).taylor q).coeff d) atTop
      (𝓝 (outerResidue c q d)) := by
  simpa only [taylor_residue] using (residue_hasSum c hc small d).tendsto_sum_nat

#print axioms outerPole_inverse
#print axioms local_residues_tendsto
end
end MagicSquareCenter.MixedAbelDiskPole
