import MagicSquareResearch.EdgeOtherJacobiansDisks
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Analysis.SpecificLimits.Normed

/-! Unit leading terms in the two ordinary collision disks at 43. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01SquareDisk

open Filter
open EdgeOtherJacobians

noncomputable section

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local notation "O" => ℤ_[43]
local notation "K" => ℚ_[43]
local notation "residue" => PadicInt.toZMod (p := 43)

private def tail (c : ℕ → O) (q : K) (n : ℕ) : K :=
  (c (n+1):K)*q^(n+2)*((n+2 : ℕ):K)⁻¹

def primitive (c : ℕ → O) (q : K) : K := (c 0:K)*q + ∑' n, tail c q n

private theorem inverse_bound (n : ℕ) :
    ‖((n+2:ℕ):K)⁻¹‖ ≤ (3:ℝ)^n := by
  cases n with
  | zero =>
    have H : ‖(2:K)‖=1 := by
      simpa only [Nat.cast_ofNat] using (Padic.norm_natCast_eq_one_iff (p:=43) (n:=2)).mpr (by decide)
    simp [norm_inv,H]
  | succ n =>
    have nz : ((n.succ+2:ℕ):K)≠0 := by exact_mod_cast (show n.succ+2 ≠ 0 by omega)
    have h : ‖((n.succ+2:ℕ):K)⁻¹‖ ≤ ((n.succ+2:ℕ):ℝ) := by
      rw [norm_inv,Padic.norm_eq_zpow_neg_valuation nz,Padic.valuation_natCast,
        zpow_neg,inv_inv,zpow_natCast]
      exact_mod_cast Nat.le_of_dvd (by omega : 0 < n.succ+2)
        (pow_padicValNat_dvd (p:=43) (n:=n.succ+2))
    have step (i : ℕ) : i+3 ≤ 3^(i+1) := by
      induction i with
      | zero => decide
      | succ i ih => rw [pow_succ]; omega
    exact h.trans (by exact_mod_cast step n)

private theorem tail_bound (c : ℕ → O) {q : K} (small : ‖q‖ ≤ (1:ℝ)/43) (n : ℕ) :
    ‖tail c q n‖ ≤ ‖q‖^2 * ((3:ℝ)/43)^n := by
  rw [tail,norm_mul,norm_mul,norm_pow]
  calc
    _ ≤ 1*‖q‖^(n+2)*(3:ℝ)^n :=
      mul_le_mul (mul_le_mul_of_nonneg_right (c (n+1)).property (by positivity))
        (inverse_bound n) (norm_nonneg _) (by positivity)
    _ = ‖q‖^2*(3*‖q‖)^n := by rw [one_mul,pow_add,mul_pow]; ring
    _ ≤ _ := by
      gcongr
      linarith only [small]

theorem primitive_error (c : ℕ → O) {q : K} (small : ‖q‖ ≤ (1:ℝ)/43) :
    ‖primitive c q-(c 0:K)*q‖ ≤ ‖q‖^2 := by
  have summable : Summable (tail c q) :=
    ((summable_geometric_of_lt_one (show (0:ℝ)≤3/43 by norm_num) (by norm_num)).mul_left
      (‖q‖^2)).of_norm_bounded (tail_bound c small)
  have terms (i : ℕ) : ‖tail c q i‖≤‖q‖^2 := by
    refine (tail_bound c small i).trans ?_
    have h : ((3:ℝ)/43)^i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h (sq_nonneg ‖q‖)
  have sums (s : Finset ℕ) : ‖∑ n ∈ s, tail c q n‖ ≤ ‖q‖^2 := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx]
      exact (Padic.nonarchimedean _ _).trans (max_le (terms x) ih)
  simpa only [primitive,add_sub_cancel_left] using
    le_of_tendsto (summable.hasSum.norm) (Eventually.of_forall sums)

def parameter (n d : ℤ) : K := ((n:K)/(d:K))^2-1

theorem parameter_small {n d : ℤ} (hd : (d : ZMod 43) ≠ 0)
    (hx : (n : ZMod 43)^2=(d : ZMod 43)^2) :
    ‖parameter n d‖ ≤ (1:ℝ)/43 := by
  have normD : ‖(d:K)‖=1 := by
    apply le_antisymm (Padic.norm_int_le_one _) (le_of_not_gt ?_)
    intro small
    have d0 := (Padic.norm_intCast_lt_one_iff (p:=43)).mp small
    exact hd ((ZMod.intCast_zmod_eq_zero_iff_dvd d 43).mpr d0)
  have dn : (d:K) ≠ 0 := by
    intro e
    rw [e,norm_zero] at normD
    norm_num at normD
  have hdvd : (43:ℤ) ∣ n^2-d^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (n^2-d^2) 43).mp
    simpa only [Int.cast_sub,Int.cast_pow] using sub_eq_zero.mpr hx
  have hsmall := (Padic.norm_intCast_lt_one_iff (p:=43)).mpr hdvd
  have eq : parameter n d = ((n^2-d^2:ℤ):K)/(d:K)^2 := by
    push_cast
    unfold parameter
    field_simp [dn]
  have lt1 : ‖parameter n d‖ < 1 := by
    rw [eq,norm_div,norm_pow,normD,one_pow,div_one]
    exact hsmall
  have h := (Padic.norm_le_pow_iff_norm_lt_pow_add_one (p:=43) (parameter n d) (-1)).mpr
    (by simpa using lt1)
  simpa [one_div] using h

private theorem isUnit_of_residue {z : O} (h : residue z ≠ 0) : IsUnit z := by
  have eq : residue z = 0 ↔ ‖z‖ < 1 := by
    rw [←RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton,PadicInt.norm_lt_one_iff_dvd]
  exact PadicInt.isUnit_iff.mpr (le_antisymm z.property (le_of_not_gt (fun hz => h (eq.mpr hz))))

/-- The order-one differential coefficients agree and are units because the
two forms are dx/(2y) and x dx/(2y), centered at x=1. The period relation
has coefficients from the normalized logarithm of the anchor displacement. -/
theorem parameter_zero_of_periods {q : K} (small : ‖q‖ ≤ (1:ℝ)/43)
    (c₀ c₁ : ℕ → O) (same : c₀ 0=c₁ 0) (unit : IsUnit (c₀ 0))
    {L₀ L₁ : O} (l₀ : residue L₀=36) (l₁ : residue L₁=14)
    {m k : ℤ} (nonzero : m ≠ 0)
    (e₀ : (m:K)*primitive c₀ q=(k:K)*(L₀:K))
    (e₁ : (m:K)*primitive c₁ q=(k:K)*(L₁:K)) : q=0 := by
  let front : K := ((L₁-L₀)*c₀ 0 : O)*q
  let error : K := (L₁:K)*(primitive c₀ q-(c₀ 0:K)*q) -
    (L₀:K)*(primitive c₁ q-(c₁ 0:K)*q)
  have subUnit : IsUnit (L₁-L₀) := by
    apply isUnit_of_residue
    rw [map_sub,l₀,l₁]
    decide +kernel
  have first : ‖front‖=‖q‖ := by
    change ‖((((L₁-L₀)*c₀ 0 : O):K)*q)‖=‖q‖
    have H : ‖(((L₁-L₀)*c₀ 0 : O):K)‖=1 :=
      PadicInt.isUnit_iff.mp (subUnit.mul unit)
    rw [norm_mul,H,one_mul]
  have rest : ‖error‖≤‖q‖^2 := by
    dsimp only [error]
    rw [sub_eq_add_neg]
    apply (Padic.nonarchimedean _ _).trans
    rw [norm_neg,norm_mul,norm_mul]
    exact max_le
      (mul_le_of_le_one_left (norm_nonneg _) L₁.property |>.trans (primitive_error c₀ small))
      (mul_le_of_le_one_left (norm_nonneg _) L₀.property |>.trans (primitive_error c₁ small))
  have det : (L₁:K)*primitive c₀ q-(L₀:K)*primitive c₁ q=0 := by
    apply mul_left_cancel₀ (Int.cast_ne_zero.mpr nonzero : (m:K) ≠ 0)
    rw [mul_zero]
    linear_combination (L₁:K)*e₀-(L₀:K)*e₁
  have sum : front+error=0 := by
    dsimp only [front,error]
    rw [PadicInt.coe_mul,PadicInt.coe_sub,←same]
    linear_combination det
  by_contra hn
  have strict : ‖error‖ < ‖front‖ := by
    rw [first]
    have qp := norm_pos_iff.mpr hn
    have q1 : ‖q‖<1 := by linarith only [small]
    exact rest.trans_lt (by simpa only [pow_two,mul_one] using mul_lt_mul_of_pos_left q1 qp)
  have H : ‖front+error‖=‖q‖ := by
    rw [Padic.add_eq_max_of_ne (ne_of_gt strict),max_eq_left strict.le,first]
  rw [sum,norm_zero] at H
  exact hn (norm_eq_zero.mp H.symm)

/-- The remaining global input is an exact period relation for both forms
and the normalized anchor. The analytic implication applies to every point
in the two 43-adic disks. -/
def DiskPeriods43 : Prop :=
  ∀ n d : ℤ, ∀ Y : ℚ, (d : ZMod 43) ≠ 0 →
    (n : ZMod 43)^2=(d : ZMod 43)^2 →
    Y^2=EdgeGenusTwo.quintic (EdgeGenusTwo.models 0) (((n:ℚ)/(d:ℚ))^2) →
    ∃ (c₀ c₁ : ℕ → O) (L₀ L₁ : O) (m k : ℤ),
      c₀ 0=c₁ 0 ∧ IsUnit (c₀ 0) ∧ residue L₀=36 ∧ residue L₁=14 ∧ m≠0 ∧
        (m:K)*primitive c₀ (parameter n d)=(k:K)*(L₀:K) ∧
        (m:K)*primitive c₁ (parameter n d)=(k:K)*(L₁:K)

theorem disk_of_periods (periods : DiskPeriods43) : DiskUniqueness01 := by
  intro n d Y hd hx hy
  obtain ⟨c₀,c₁,L₀,L₁,m,k,same,unit,l₀,l₁,hn,e₀,e₁⟩ := periods n d Y hd hx hy
  have zero := parameter_zero_of_periods (parameter_small hd hx) c₀ c₁ same unit l₀ l₁ hn e₀ e₁
  have eq : ((n:K)/(d:K))^2=1 := sub_eq_zero.mp zero
  exact_mod_cast eq

#print axioms parameter_small
#print axioms primitive_error
#print axioms parameter_zero_of_periods
#print axioms disk_of_periods

end
end MagicSquares.Witness.EdgeSieve.Edge01SquareDisk

