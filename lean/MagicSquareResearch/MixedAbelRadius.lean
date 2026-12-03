import MagicSquareResearch.MixedChabautyDiskSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A rational function with small Gauss coefficients and an exponentially
decaying Laurent tail is uniformly small on an interior circle. -/
namespace MagicSquareCenter.MixedAbelBoundary
open Filter Topology
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "Q₇" => ℚ_[7]

/-- The nonnegative and negative Laurent coefficients are bounded by 1/7
on the outer boundary. Only the latter require a decay hypothesis. -/
theorem interior_radius (pos neg : ℕ → Q₇) {ρ M : ℝ} (p₀ : 0<ρ) (p₁ : ρ<1)
    (ps : ∀ n, ‖pos n‖≤(1:ℝ)/7) (ns : ∀ n, ‖neg n‖≤(1:ℝ)/7)
    (decay : ∀ n, ‖neg n‖≤M*ρ^n) :
    ∃ r : ℝ, 0<r ∧ r<1 ∧
      (∀ n, ‖pos n‖*r^n≤1/2) ∧ (∀ n, ‖neg n‖≤(1/2)*r^n) := by
  have limit : Tendsto (fun k : ℕ => ((2:ℝ)/7)^k*(2*M)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ)≤2/7) (by norm_num : (2:ℝ)/7<1)).mul_const (2*M)
  obtain ⟨k,hk⟩ := (limit.eventually_lt_const (by norm_num : (0:ℝ)<1)).exists
  have prod : ((2:ℝ)/7)^k*(1/2)^k=(1/7)^k := by rw [←mul_pow]; norm_num
  have small : ((1:ℝ)/7)^k*M≤(1/2)^(k+1) := by
    calc
      _ = (((2:ℝ)/7)^k*(2*M))*(1/2)^(k+1) := by rw [pow_succ,←prod]; ring
      _ ≤ 1*(1/2)^(k+1) := mul_le_mul_of_nonneg_right hk.le (by positivity)
      _ = _ := one_mul _
  let r := ρ^(((k+1:ℕ):ℝ)⁻¹)
  have rp : 0<r := Real.rpow_pos_of_pos p₀ _
  have rs : r<1 := Real.rpow_lt_one p₀.le p₁ (by positivity)
  have root : r^(k+1)=ρ := Real.rpow_inv_natCast_pow p₀.le (Nat.succ_ne_zero k)
  refine ⟨r,rp,rs,?_,?_⟩
  · intro n
    exact (mul_le_mul (ps n) (pow_le_one₀ rp.le rs.le) (pow_nonneg rp.le _) (by norm_num)).trans (by norm_num)
  · intro n
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (Nat.succ_ne_zero k)).mp
    calc
      ‖neg n‖^(k+1) = ‖neg n‖^k*‖neg n‖ := pow_succ _ _
      _ ≤ ((1:ℝ)/7)^k*(M*ρ^n) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (ns n) k) (decay n) (norm_nonneg _) (by positivity)
      _ = (((1:ℝ)/7)^k*M)*ρ^n := (mul_assoc ..).symm
      _ ≤ (1/2)^(k+1)*ρ^n := mul_le_mul_of_nonneg_right small (pow_nonneg p₀.le _)
      _ = ((1/2)*r^n)^(k+1) := by rw [mul_pow,pow_right_comm,root]

#print axioms interior_radius
end
end MagicSquareCenter.MixedAbelBoundary
