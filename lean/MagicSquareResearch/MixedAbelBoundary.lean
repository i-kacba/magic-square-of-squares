import MagicSquareResearch.MixedAbelResidue
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.RingTheory.Derivation.Basic

/-! Continuity and integration by parts for the local boundary residue
appearing in the principal-divisor criterion. -/
namespace MagicSquareCenter.MixedAbelBoundary
open Filter Topology
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "Q₇" => ℚ_[7]

/-- Pair the coefficient of degree n+1 of a normalized primitive with
the coefficient of degree -n-2 of a differential. -/
def boundary (c h : ℕ → Q₇) : Q₇ := ∑' n, c n*((n+1:ℕ):Q₇)⁻¹*h n

/-- If h(n) is the Laurent coefficient of degree -n-1 of H, then
the corresponding coefficient of dH is -(n+1)h(n). -/
theorem integration_by_parts (c h : ℕ → Q₇) :
    boundary c (fun n => -((n+1:ℕ):Q₇)*h n)= -(∑' n, c n*h n) := by
  unfold boundary
  rw [←tsum_neg]
  congr 1
  funext n
  have nz : ((n+1:ℕ):Q₇)≠0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp

private theorem inverse_bound (n : ℕ) : ‖((n+1:ℕ):Q₇)⁻¹‖≤((n+1:ℕ):ℝ) := by
  have hn : n+1≠0 := Nat.succ_ne_zero n
  have nz : ((n+1:ℕ):Q₇)≠0 := by exact_mod_cast hn
  rw [norm_inv,Padic.norm_eq_zpow_neg_valuation nz,Padic.valuation_natCast,
    zpow_neg,inv_inv,zpow_natCast]
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
    (pow_padicValNat_dvd (p:=7) (n:=n+1))

private theorem major_summable {r : ℝ} (hr : 0≤r) (r₁ : r<1) (M : ℝ) :
    Summable (fun n : ℕ => (((n+1:ℕ):ℝ))*(M*r^n)) := by
  have nr : ‖r‖<1 := by simpa [Real.norm_eq_abs,abs_of_nonneg hr] using r₁
  have S₁ : Summable (fun n : ℕ => (n:ℝ)*r^n) :=
    by simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 nr
  have S₂ := summable_geometric_of_lt_one hr r₁
  apply ((S₁.add S₂).mul_left M).congr
  intro n
  simp only [Nat.cast_add,Nat.cast_one]
  ring

private theorem term_bound {c h : ℕ → Q₇} {r M : ℝ} (hc : ∀ n, ‖c n‖≤1)
    (bound : ∀ n, ‖h n‖≤M*r^n) (n : ℕ) :
    ‖c n*((n+1:ℕ):Q₇)⁻¹*h n‖ ≤ (((n+1:ℕ):ℝ))*(M*r^n) := by
  rw [norm_mul,norm_mul]
  calc
    _ ≤ (1*(((n+1:ℕ):ℝ)))*(M*r^n) :=
      mul_le_mul (mul_le_mul (hc n) (inverse_bound n) (norm_nonneg _) zero_le_one)
        (bound n) (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- The factor 1/(n+1) from integration still allows passage to the
limit on any fixed annulus of outer radius strictly less than one. -/
theorem boundary_continuous (c : ℕ → Q₇) (hc : ∀ n, ‖c n‖≤1)
    (h : ℕ → ℕ → Q₇) (g : ℕ → Q₇) {r M : ℝ} (hr : 0≤r) (r₁ : r<1)
    (bound : ∀ j n, ‖h j n‖≤M*r^n) (limit : ∀ n, Tendsto (fun j => h j n) atTop (𝓝 (g n))) :
    Tendsto (fun j => boundary c (h j)) atTop (𝓝 (boundary c g)) := by
  apply tendsto_tsum_of_dominated_convergence (major_summable hr r₁ M)
  · intro n
    exact tendsto_const_nhds.mul (limit n)
  · exact Eventually.of_forall (fun j => term_bound hc (bound j))

open MixedAbelResidue in
private theorem moment_bound (s : List (ℤ × Q₇)) (small : ∀ p ∈ s, ‖p.2‖≤(1:ℝ)/7) (n : ℕ) :
    ‖moment s n‖≤((1:ℝ)/7)^n := by
  induction s with
  | nil => simp [moment]
  | cons p s ih =>
    change ‖(p.1:Q₇)*p.2^n+moment s n‖≤_
    apply (Padic.nonarchimedean _ _).trans
    apply max_le _ (ih (fun a ha => small a (List.mem_cons_of_mem _ ha)))
    rw [norm_mul,norm_pow]
    simpa only [one_mul] using mul_le_mul (Padic.norm_int_le_one p.1)
      (pow_le_pow_left₀ (norm_nonneg _) (small p (List.mem_cons_self ..)) n)
      (by positivity) zero_le_one

open MixedAbelResidue in
/-- The annular pairing with the polar part of df/f is the signed
sum of the integrals on the disk. -/
theorem boundary_poles (c : ℕ → Q₇) (hc : ∀ n, ‖c n‖≤1)
    (s : List (ℤ × Q₇)) (small : ∀ p ∈ s, ‖p.2‖≤(1:ℝ)/7) :
    boundary c (fun n => moment s (n+1)) =
      (s.map (fun p => (p.1:Q₇)*MixedChabautyDisk.primitive c p.2)).sum := by
  have B (n : ℕ) : ‖moment s (n+1)‖≤((1:ℝ)/7)*((1:ℝ)/7)^n := by
    simpa only [pow_succ'] using moment_bound s small (n+1)
  have S := (major_summable (by norm_num : (0:ℝ)≤1/7) (by norm_num : (1:ℝ)/7<1)
    ((1:ℝ)/7)).of_norm_bounded (term_bound hc B)
  unfold boundary
  rw [S.tsum_eq_zero_add]
  simpa only [polar_coeff,Nat.zero_add,Nat.cast_one,inv_one,mul_one,mul_right_comm]
    using primitive_residue c hc s small

open Polynomial

def logPartial : ℕ → ℚ[X]
  | 0 => 0
  | n+1 => logPartial n+C ((-1:ℚ)^n/((n+1:ℕ):ℚ))*X^(n+1)

/-- The finite rational approximants have an exact geometric error term. -/
theorem derivative_logPartial (n : ℕ) :
    (1+X)*(logPartial n).derivative=1-(-X)^n := by
  induction n with
  | zero => simp [logPartial]
  | succ n ih =>
    rw [logPartial,derivative_add,derivative_C_mul_X_pow,Nat.add_sub_cancel,
      div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero n),map_pow,
      show C (-1:ℚ)= -1 by simp,←mul_pow,neg_one_mul,mul_add,ih,pow_succ]
    ring

theorem differential_logPartial {K : Type*} [Field K] [Algebra ℚ K]
    (D : Derivation ℚ K K) (f : K) (n : ℕ) :
    f*D (aeval (f-1) (logPartial n))=(1-(-(f-1))^n)*D f := by
  have E := congrArg (aeval (f-1)) (derivative_logPartial n)
  simp only [map_mul,map_add,map_one,aeval_X,map_sub,map_pow,map_neg,add_sub_cancel] at E
  rw [D.map_aeval,smul_eq_mul,map_sub,D.map_one_eq_zero,sub_zero,←mul_assoc]
  have F : 1+(f-1)=f := by ring
  simpa only [F] using congrArg (fun z => z*D f) E

#print axioms derivative_logPartial
#print axioms differential_logPartial
#print axioms integration_by_parts
#print axioms boundary_continuous
#print axioms boundary_poles
end
end MagicSquareCenter.MixedAbelBoundary
