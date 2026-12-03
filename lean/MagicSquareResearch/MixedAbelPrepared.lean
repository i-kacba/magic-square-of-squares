import MagicSquareResearch.MixedAbelRadius
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Mathlib.RingTheory.PowerSeries.Inverse

/-! The negative Laurent tail of a prepared seven-adic disk denominator. -/
namespace MagicSquareCenter.MixedAbelPrepared
open Polynomial
open scoped PowerSeries
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]

private theorem sum_bound {ι : Type*} (s : Finset ι) (f : ι → O)
    {M : ℝ} (pos : 0≤M) (bound : ∀ i ∈ s, ‖f i‖≤M) : ‖∑ i ∈ s,f i‖≤M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (PadicInt.nonarchimedean _ _).trans (max_le (bound j (Finset.mem_insert_self ..))
      (ih (fun i hi => bound i (Finset.mem_insert_of_mem hi))))

/-- Inverting a normalized series preserves the geometric bound on its
coefficients. The induction uses only the ultrametric inequality. -/
theorem inverse_decay (V : O⟦X⟧) {ρ : ℝ} (pos : 0≤ρ) (coeff : ∀ n, ‖V.coeff n‖≤ρ^n) :
    ∀ n, ‖(V.invOfUnit 1).coeff n‖≤ρ^n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [PowerSeries.coeff_invOfUnit]
    split_ifs with z
    · simp [z]
    · simp only [inv_one,Units.val_one,neg_one_mul,norm_neg]
      apply sum_bound _ _ (pow_nonneg pos n)
      intro i hi
      have ei := Finset.mem_antidiagonal.mp hi
      split_ifs with lt
      · rw [norm_mul,←ei,pow_add]
        exact mul_le_mul (coeff _) (ih _ lt) (norm_nonneg _) (pow_nonneg pos _)
      · simpa using pow_nonneg pos n

private theorem weak_coefficient {P : O[X]} (D : P.IsDistinguishedAt (IsLocalRing.maximalIdeal O))
    {i : ℕ} (hi : i<P.natDegree) : ‖P.coeff i‖≤(1:ℝ)/7 := by
  have sm : ‖P.coeff i‖<1 := by
    simpa only [IsLocalRing.mem_maximalIdeal,PadicInt.mem_nonunits] using D.mem hi
  have H := (PadicInt.norm_lt_pow_iff_norm_le_pow_sub_one (P.coeff i) 0).mp
    (by simpa using sm)
  norm_num at H ⊢
  exact H

/-- Write a regular denominator with nonzero reduction as P times a
bounded unit. The reciprocal polynomial gives an explicit exterior
expansion of 1/P in z^-1 after taking out z^(-deg P). -/
theorem prepared_inverse (b : O⟦X⟧) (nonzero : b.map (IsLocalRing.residue O)≠0) :
    ∃ (P : O[X]) (u : O⟦X⟧ˣ) (v : O⟦X⟧) (ρ : ℝ),
      P.IsDistinguishedAt (IsLocalRing.maximalIdeal O) ∧ b=(P:O⟦X⟧)*(u:O⟦X⟧) ∧
      (P.reverse:O⟦X⟧)*v=1 ∧ 0<ρ ∧ ρ<1 ∧ ∀ n, ‖v.coeff n‖≤ρ^n := by
  obtain ⟨P,U,D⟩ := PowerSeries.exists_isWeierstrassFactorization nonzero
  obtain ⟨u,hu⟩ := D.isUnit
  let V : O⟦X⟧ := P.reverse
  let ρ := ((1:ℝ)/7)^(((P.natDegree+1:ℕ):ℝ)⁻¹)
  have rp : 0<ρ := Real.rpow_pos_of_pos (by norm_num) _
  have rs : ρ<1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have root : ρ^(P.natDegree+1)=(1:ℝ)/7 :=
    Real.rpow_inv_natCast_pow (by norm_num) (Nat.succ_ne_zero _)
  have one : V.constantCoeff=(1:O⟦X⟧ˣ).val.constantCoeff := by
    simp [V,Polynomial.constantCoeff_coe,D.isDistinguishedAt.monic.leadingCoeff]
  have C : V.constantCoeff=(1:Oˣ) := by simpa using one
  refine ⟨P,u,V.invOfUnit 1,ρ,D.isDistinguishedAt,hu ▸ D.eq_mul,
    PowerSeries.mul_invOfUnit _ _ C,rp,rs,inverse_decay V rp.le ?_⟩
  intro n
  change ‖PowerSeries.coeff n (P.reverse:O⟦X⟧)‖≤ρ^n
  rw [Polynomial.coeff_coe]
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [D.isDistinguishedAt.monic.leadingCoeff]
  by_cases le : n≤P.natDegree
  · rw [coeff_reverse,revAt_le le]
    exact (weak_coefficient D.isDistinguishedAt (by omega)).trans
      (root ▸ pow_le_pow_of_le_one rp.le rs.le (Nat.le_succ_of_le le))
  · rw [coeff_eq_zero_of_natDegree_lt (P.reverse_natDegree_le.trans_lt (lt_of_not_ge le)),norm_zero]
    exact pow_nonneg rp.le _

#print axioms inverse_decay
#print axioms prepared_inverse
end
end MagicSquareCenter.MixedAbelPrepared
