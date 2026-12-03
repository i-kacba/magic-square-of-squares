import MagicSquareResearch.MixedQuarticOrderField
import Mathlib.Analysis.Polynomial.Order

/-! The sign of the mixed Kummer evaluation at the least real branch root. -/
namespace MagicSquareCenter.MixedKummerReal

open Polynomial MixedQuarticOrder

noncomputable section

/-- This is the third global squareclass generator in the power basis. -/
def etaAt {F : Type*} [Field F] (x : F) : F :=
  (5*x^3-81*x^2+659*x+409)/64

private theorem quartic_neg (z : ℝ) :
    quartic (-z)=z^4+16*z^3+126*z^2-80*z+1 := by
  unfold quartic
  ring

private theorem quartic_decreasing_left {x y : ℝ} (h : x<y) (hy : y≤ -(1/2)) :
    quartic y<quartic x := by
  let u := -x
  let v := -y
  have v0 : 0≤v := by dsimp [v]; linarith
  have uv : v<u := by dsimp [u,v]; linarith
  have sum : 1≤u+v := by dsimp [u,v]; linarith
  have d2 : u-v≤u^2-v^2 := by
    calc
      u-v = (u-v)*1 := by ring
      _ ≤ (u-v)*(u+v) := mul_le_mul_of_nonneg_left sum (sub_nonneg.mpr uv.le)
      _ = u^2-v^2 := by ring
  have d3 := pow_le_pow_left₀ v0 uv.le 3
  have d4 := pow_le_pow_left₀ v0 uv.le 4
  have E (z : ℝ) : quartic z=(-z)^4+16*(-z)^3+126*(-z)^2-80*(-z)+1 := by
    simpa only [neg_neg] using quartic_neg (-z)
  rw [E y,E x]
  change v^4+16*v^3+126*v^2-80*v+1<u^4+16*u^3+126*u^2-80*u+1
  linarith only [d2,d3,d4,uv]

private theorem root_in_interval :
    ∃ x : ℝ, -(578/1000)<x ∧ x< -(577/1000) ∧ quartic x=0 := by
  have L : 0<quartic (-(578/1000):ℝ) := by norm_num [quartic]
  have R : quartic (-(577/1000):ℝ)<0 := by norm_num [quartic]
  have H : Continuous (quartic : ℝ → ℝ) := by unfold quartic; fun_prop
  obtain ⟨x,hx,h0⟩ :=
    intermediate_value_Icc' (a:=(-(578/1000):ℝ)) (b:=(-(577/1000):ℝ))
      (by norm_num) H.continuousOn ⟨R.le,L.le⟩
  refine ⟨x,lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_,h0⟩
  · intro E
    rw [←E] at h0
    exact L.ne' h0
  · intro E
    rw [E] at h0
    exact R.ne h0

/-- The least real root of the quartic, isolated by rational endpoints. -/
def t : ℝ := Classical.choose root_in_interval

theorem t_isolation : -(578/1000)<t ∧ t< -(577/1000) ∧ quartic t=0 :=
  Classical.choose_spec root_in_interval

theorem t_neg : t<0 := t_isolation.2.1.trans (by norm_num)

theorem quartic_pos_left {x : ℝ} (hx : x<t) : 0<quartic x := by
  have ht : t≤ -(1/2) := t_isolation.2.1.le.trans (by norm_num)
  simpa only [t_isolation.2.2] using quartic_decreasing_left hx ht

theorem t_le_of_root {x : ℝ} (hx : quartic x=0) : t≤x := by
  by_contra! h
  exact (quartic_pos_left h).ne' hx

theorem eta_at_t_pos : 0<etaAt t := by
  have nz : 0≤ -t := neg_nonneg.mpr t_neg.le
  have bound : -t≤(578/1000:ℝ) := by linarith only [t_isolation.1]
  have h2 := pow_le_pow_left₀ nz bound 2
  have h3 := pow_le_pow_left₀ nz bound 3
  unfold etaAt
  apply div_pos _ (by norm_num)
  nlinarith only [h2,h3,t_isolation.1]

theorem abscissa_ge_t {x y : ℝ} (eqn : y^2=x*quartic x) : t≤x := by
  by_contra! h
  have nx := h.trans t_neg
  have neg := mul_neg_of_neg_of_pos nx (quartic_pos_left h)
  rw [←eqn] at neg
  exact (not_lt_of_ge (sq_nonneg y)) neg

theorem abscissa_gt_t {x y : ℝ} (eqn : y^2=x*quartic x) (hy : y≠0) : t<x := by
  refine lt_of_le_of_ne (abscissa_ge_t eqn) ?_
  intro E
  rw [←E,t_isolation.2.2,mul_zero] at eqn
  exact (pow_ne_zero 2 hy) eqn

/-- The polynomial model has the same quartic as the branch field. -/
def curve (R : Type*) [CommRing R] : R[X] := X*MixedQuarticOrder.poly R

theorem curve_eval (x : ℝ) : (curve ℝ).eval x=x*quartic x := by
  simpa [curve,eval₂_id] using
    (congrArg (fun y : ℝ => x*y) (poly_eval₂ (RingHom.id ℝ) x))

/-- The value of the second descent coordinate is positive for any monic
Mumford polynomial avoiding `t`. This includes degree zero and quadratics
with no real roots. -/
theorem mumford_pos {u v : ℝ[X]} (monic : u.Monic)
    (divides : u ∣ curve ℝ-v^2) (avoid : u.eval t≠0) :
    0<(-1:ℝ)^u.natDegree*u.eval t := by
  obtain ⟨q,hq⟩ := divides
  have roots_right (x : ℝ) (root : u.IsRoot x) : t<x := by
    have H := congrArg (Polynomial.eval x) hq
    simp only [eval_sub,eval_pow,eval_mul,IsRoot.def.mp root,zero_mul,curve_eval] at H
    have eqn : (v.eval x)^2=x*quartic x := (sub_eq_zero.mp H).symm
    refine lt_of_le_of_ne (abscissa_ge_t eqn) ?_
    intro E
    exact avoid (by simpa only [E,IsRoot.def] using root)
  have hlc : 0≤u.leadingCoeff := by rw [monic.leadingCoeff]; norm_num
  simpa only [Int.cast_negOnePow_natCast] using
    (Polynomial.zero_lt_negOnePow_mul_eval_of_lt_roots_of_leadingCoeff_nonneg roots_right hlc)

#print axioms t_isolation
#print axioms t_le_of_root
#print axioms eta_at_t_pos
#print axioms abscissa_ge_t
#print axioms abscissa_gt_t
#print axioms mumford_pos

end
end MagicSquareCenter.MixedKummerReal
