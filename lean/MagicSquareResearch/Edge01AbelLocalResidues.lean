import MagicSquareResearch.Edge01AbelExactAnchor
import Mathlib.Analysis.Normed.Group.Tannery

/-! Signed polar moments at 43 and their limits against the actual primitives. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel

open Filter Topology Edge01SquareDisk
noncomputable section

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local notation "O" => ℤ_[43]
local notation "K" => ℚ_[43]

def signedMoment (s : List (ℤ × K)) (n : ℕ) : K :=
  (s.map fun ⟨m,q⟩ => (m:K)*q^n).sum

private def integralCoefficient (F : Series) (n : ℕ) : K :=
  (PowerSeries.coeff n F:O)

private def inverseIndex (n : ℕ) : K := ((n+1:ℕ):K)⁻¹

private theorem inverseIndex_norm (n : ℕ) : ‖inverseIndex n‖≤(n+1:ℕ) := by
  have hn : n+1≠0 := Nat.succ_ne_zero n
  have nz : ((n+1:ℕ):K)≠0 := by exact_mod_cast hn
  rw [inverseIndex,norm_inv,Padic.norm_eq_zpow_neg_valuation nz,Padic.valuation_natCast,
    zpow_neg,inv_inv,zpow_natCast]
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
    (pow_padicValNat_dvd (p:=43) (n:=n+1))

private theorem major_summable {r : ℝ} (hr : 0≤r) (r₁ : r<1) (B : ℝ) :
    Summable (fun n : ℕ => (((n+1:ℕ):ℝ))*(B*r^n)) := by
  have nr : ‖r‖<1 := by simpa [Real.norm_eq_abs,abs_of_nonneg hr] using r₁
  have S₁ : Summable (fun n : ℕ => (n:ℝ)*r^n) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 nr
  apply ((S₁.add (summable_geometric_of_lt_one hr r₁)).mul_left B).congr
  intro n
  simp only [Nat.cast_add,Nat.cast_one]
  ring

private theorem pair_bound (F : Series) {x : K} {M : ℝ} (hx : ‖x‖≤M) (n : ℕ) :
    ‖integralCoefficient F n*inverseIndex n*x‖≤((n+1:ℕ):ℝ)*M := by
  rw [norm_mul,norm_mul]
  have C : ‖integralCoefficient F n‖≤1 := (PowerSeries.coeff n F).property
  have main := mul_le_mul (mul_le_mul C (inverseIndex_norm n) (norm_nonneg _) zero_le_one)
    hx (norm_nonneg _) (by positivity : 0≤1*((n+1:ℕ):ℝ))
  rwa [one_mul] at main

private theorem hasSum_period (F : Series) {q : K} (small : ‖q‖<1) :
    HasSum (fun n => integralCoefficient F n*inverseIndex n*q^(n+1)) (period F q) := by
  let c := fun n => integralCoefficient F n*inverseIndex n*q^(n+1)
  have summable : Summable c := (major_summable (norm_nonneg q) small ‖q‖).of_norm_bounded
    (fun n => by
      apply pair_bound
      rw [norm_pow,pow_succ'])
  have eq : ∑' n, c n = period F q := by
    rw [summable.tsum_eq_zero_add]
    unfold period primitive
    congr 1
    · simp [c,integralCoefficient,inverseIndex]
    · apply tsum_congr
      intro n
      change integralCoefficient F (n+1)*inverseIndex (n+1)*q^(n+1+1)=_
      change _=integralCoefficient F (n+1)*q^(n+2)*inverseIndex (n+1)
      ring
  exact eq ▸ summable.hasSum

private theorem hasSum_moment (F : Series) (s : List (ℤ × K))
    (small : ∀ a ∈ s, ‖a.2‖<1) :
    HasSum (fun n => integralCoefficient F n*inverseIndex n*signedMoment s (n+1))
      ((s.map fun a => (a.1:K)*period F a.2).sum) := by
  induction s with
  | nil => simp [signedMoment]
  | cons a s ih =>
    have H := ((hasSum_period F (small a (List.mem_cons_self ..))).mul_left (a.1:K)).add
      (ih (fun b hb => small b (List.mem_cons_of_mem _ hb)))
    have E (n : ℕ) :
        integralCoefficient F n*inverseIndex n*signedMoment (a::s) (n+1)=
          (a.1:K)*(integralCoefficient F n*inverseIndex n*a.2^(n+1))+
            integralCoefficient F n*inverseIndex n*signedMoment s (n+1) := by
      simp only [signedMoment,List.map_cons,List.sum_cons]
      ring
    rw [show (fun n => integralCoefficient F n*inverseIndex n*signedMoment (a::s) (n+1))=_
      from funext E,List.map_cons,List.sum_cons]
    exact H

/-- The factor 1/(n+1) is harmless at any radius below one. This passes
from the actual logarithmic derivative coefficients to the signed
periods, allowing any number of poles and coinciding endpoints. -/
theorem signed_period_limit (F : Series) (s : List (ℤ × K)) (small : ∀ a ∈ s, ‖a.2‖<1)
    (logarithm err : ℕ → ℕ → K) {r B : ℝ} (hr : 0≤r) (r₁ : r<1)
    (derivative : ∀ j n, -((n+1:ℕ):K)*logarithm j n=signedMoment s (n+1)-err j n)
    (bound : ∀ j n, ‖err j n‖≤B*r^n)
    (limit : ∀ n, Tendsto (fun j => err j n) atTop (𝓝 0)) :
    Tendsto (fun j => ∑' n, integralCoefficient F n*logarithm j n) atTop
      (𝓝 (-((s.map fun a => (a.1:K)*period F a.2).sum))) := by
  let e := fun j n => integralCoefficient F n*inverseIndex n*err j n
  have errBound (j n) : ‖e j n‖≤((n+1:ℕ):ℝ)*(B*r^n) := pair_bound F (bound j n) n
  have errSummable (j) : Summable (e j) := (major_summable hr r₁ B).of_norm_bounded (errBound j)
  have errLimit : Tendsto (fun j => ∑' n, e j n) atTop (𝓝 0) := by
    have H := tendsto_tsum_of_dominated_convergence (major_summable hr r₁ B)
      (fun n => tendsto_const_nhds.mul (limit n)) (Eventually.of_forall errBound)
    simpa only [mul_zero,tsum_zero] using H
  have sums (j) := (hasSum_moment F s small).neg.add (errSummable j).hasSum
  have sEq (j) :
      ∑' n, integralCoefficient F n*logarithm j n =
        -((s.map fun a => (a.1:K)*period F a.2).sum)+(∑' n, e j n) := by
    rw [←(sums j).tsum_eq]
    apply tsum_congr
    intro n
    have nz : ((n+1:ℕ):K)≠0 := by exact_mod_cast Nat.succ_ne_zero n
    have H : logarithm j n = -inverseIndex n*(signedMoment s (n+1)-err j n) := by
      rw [←derivative j n,inverseIndex]
      field_simp [nz]
    rw [H]
    dsimp only [e,inverseIndex]
    ring
  simpa only [add_zero] using
    (tendsto_const_nhds.add errLimit).congr (fun j => (sEq j).symm)

#print axioms signed_period_limit

def ExactAnchor43.ordinaryPoles (A : ExactAnchor43) (q : K) (m k : ℤ) : List (ℤ × K) :=
  [(m,q),(-m,0),(-k,((A.x-1:O):K)),(k,0)]

def ExactAnchor43.branchPoles (A : ExactAnchor43) (k : ℤ) : List (ℤ × K) :=
  [(-k,(A.w:K)),(k,0)]

private theorem period_at_zero (F : Series) : period F 0=0 := by
  have H := primitive_error (fun n => PowerSeries.coeff n F) (q:= (0:K)) (by simp)
  have E : ‖period F 0‖≤0 := by simpa [period] using H
  exact norm_eq_zero.mp (le_antisymm E (norm_nonneg _))

private theorem small_of_red_zero {x : O} (h : reduce43 x=0) : ‖(x:K)‖<1 := by
  rw [←PadicInt.norm_def,PadicInt.norm_lt_one_iff_dvd,←Ideal.mem_span_singleton,
    ←PadicInt.maximalIdeal_eq_span_p,←PadicInt.ker_toZMod,RingHom.mem_ker]
  exact h

theorem ExactAnchor43.pole_parameters_small (A : ExactAnchor43) {q : K} (hq : ‖q‖<1)
    (m k : ℤ) :
    (∀ a ∈ A.ordinaryPoles q m k, ‖a.2‖<1) ∧ (∀ a ∈ A.branchPoles k, ‖a.2‖<1) := by
  have x₀ : reduce43 (A.x-1)=0 := by
    rw [map_sub,map_one,←residue_compatible,A.ordinary_x_residue]
    decide +kernel
  have w₀ : reduce43 A.w=0 := by
    rw [←residue_compatible,A.branch_y_residue]
    decide +kernel
  constructor
  · intro a ha
    simp only [ExactAnchor43.ordinaryPoles,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl
    · exact hq
    · simp
    · exact small_of_red_zero x₀
    · simp
  · intro a ha
    simp only [ExactAnchor43.branchPoles,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl
    · exact small_of_red_zero w₀
    · simp

/-- Substitution of either of the two exact local form pairs. -/
theorem ExactAnchor43.signed_periods (A : ExactAnchor43) (q : K) (m k : ℤ)
    (F G : Series) (L : O)
    (e : (L:K)=(period F ((A.x-1:O):K)+period G (A.w:K))/43) :
    -(((A.ordinaryPoles q m k).map fun a => (a.1:K)*period F a.2).sum) +
      -(((A.branchPoles k).map fun a => (a.1:K)*period G a.2).sum) =
      (k:K)*43*(L:K)-(m:K)*period F q := by
  have e' : 43*(L:K)=period F ((A.x-1:O):K)+period G (A.w:K) := by
    apply (eq_div_iff (by norm_num : (43:K)≠0)).mp at e
    simpa only [mul_comm] using e
  simp only [ExactAnchor43.ordinaryPoles,ExactAnchor43.branchPoles,List.map_cons,List.sum_cons,
    List.map_nil,List.sum_nil,period_at_zero,mul_zero,add_zero,zero_add,Int.cast_neg]
  linear_combination -(k:K)*e'

#print axioms ExactAnchor43.pole_parameters_small
#print axioms ExactAnchor43.signed_periods

end
end MagicSquares.Witness.EdgeSieve.Edge01Abel
