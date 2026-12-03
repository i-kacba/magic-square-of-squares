import MagicSquareResearch.BinaryLastComposite
import MagicSquareResearch.BinaryLastCompositeTrace
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-! The exact class 17 lift into the two curves over the Gaussian rationals. -/
namespace ThreePrimeResidual.Physical.Binary.Last.Composite
open MagicSquareCenter

private abbrev K := QuadraticAlgebra ℚ (-1) 0

local instance : Fact (∀ r : ℚ, r^2 ≠ (-1)+0*r) :=
  ⟨fun r h => by nlinarith only [h,sq_nonneg r]⟩

private def embed : G →+* K where
  toFun z := ⟨(z.re:ℚ),(z.im:ℚ)⟩
  map_zero' := by ext <;> norm_num
  map_one' := by ext <;> norm_num [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_add' x y := by
    ext <;> simp [Zsqrtd.re_add,Zsqrtd.im_add]
  map_mul' x y := by
    ext <;> simp [Zsqrtd.re_mul,Zsqrtd.im_mul]

@[simp] private theorem embed_re (z : G) : (embed z).re = (z.re:ℚ) := rfl
@[simp] private theorem embed_im (z : G) : (embed z).im = (z.im:ℚ) := rfl

@[simp] private theorem embed_star (z : G) : embed (star z)=star (embed z) := by
  ext <;> simp

private def I : G := ⟨0,1⟩

private theorem scale_choice {j w : ℤ} (hj : j∣5) (hs : w=1 ∨ w= -1) :
    ∃ d : ℤ, (d=1 ∨ d= -5) ∧ ∃ η : G, η^2*(j:G)*(w:G)=(d:G)^3 := by
  have B : j.natAbs≤5 := Nat.le_of_dvd (by decide)
    (Int.natAbs_dvd_natAbs.mpr hj)
  have lo : -5≤j := by omega
  have hi : j≤5 := by omega
  have js : j=1 ∨ j= -1 ∨ j=5 ∨ j= -5 := by interval_cases j <;> norm_num at *
  rcases js with rfl|rfl|rfl|rfl <;> rcases hs with rfl|rfl
  · exact ⟨1,Or.inl rfl,1,by decide⟩
  · exact ⟨1,Or.inl rfl,I,by decide⟩
  · exact ⟨1,Or.inl rfl,I,by decide⟩
  · exact ⟨1,Or.inl rfl,1,by decide⟩
  · exact ⟨-5,Or.inr rfl,5*I,by decide⟩
  · exact ⟨-5,Or.inr rfl,5,by decide⟩
  · exact ⟨-5,Or.inr rfl,5,by decide⟩
  · exact ⟨-5,Or.inr rfl,5*I,by decide⟩

private theorem cubic_div (b : ℤ) {u : G} (U0 : embed u≠0) :
    let w : ℤ := if b=1 then -1 else 1
    let T := star (embed u)/embed u
    embed (cubic b u)/(embed u)^3 =
      (w:K)*(((w:K)*T)^3+((w:K)*T+1)^2) := by
  by_cases hb : b=1 <;>
    simp [cubic,hb,map_mul,map_add,map_pow,map_sub,map_ofNat] <;> field_simp [U0] <;> ring

private theorem phase_im {U : K} (hr : U.re≠0) (hi : U.im≠0) :
    (star U/U).im≠0 := by
  have U0 : U≠0 := fun h => hr (by simp [h])
  have N0 : U.norm≠0 := fun h => U0 (QuadraticAlgebra.norm_eq_zero_iff_eq_zero.mp h)
  have E : (star U/U).im = -2*U.re*U.im/U.norm := by
    change (star U * (U.norm⁻¹ • star U)).im = _
    simp [QuadraticAlgebra.im_mul,smul_eq_mul,div_eq_mul_inv]
    ring
  rw [E]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (by decide) hr) hi) N0

/-- An exact cubic lift yields a nonreal Gaussian-rational point with
abscissa norm d². Both sign rows and all signed scalars dividing 5 are covered. -/
theorem gaussian_curve {q z : G} {j b : ℤ} (hj : j∣5)
    (ur : (z^2).re≠0) (ui : (z^2).im≠0)
    (lift : (j:G)*q^4=cubic b (z^2)) :
    ∃ d a b c e : ℚ, (d=1 ∨ d= -5) ∧ b≠0 ∧ a^2+b^2=d^2 ∧
      c^2-e^2=a^3-3*a*b^2+d*((a+d)^2-b^2) ∧
      2*c*e=b*(3*a^2-b^2+2*d*(a+d)) := by
  let w : ℤ := if b=1 then -1 else 1
  have wc : w=1 ∨ w= -1 := by by_cases h : b=1 <;> simp [w,h]
  obtain ⟨d,D,η,Eη⟩ := scale_choice hj wc
  let U := embed (z^2)
  let T := star U/U
  let X := (d:K)*(w:K)*T
  let Y := embed η*(j:K)*(embed q)^2/(embed z)^3
  have Ur : U.re≠0 := by dsimp [U]; simpa using ur
  have Ui : U.im≠0 := by dsimp [U]; simpa using ui
  have U0 : U≠0 := fun h => Ur (by simp [h])
  have z0 : embed z≠0 := fun h => U0 (by simp [U,h])
  have D0 : (d:ℚ)≠0 := by rcases D with rfl|rfl <;> norm_num
  have W0 : (w:ℚ)≠0 := by rcases wc with h|h <;> rw [h] <;> norm_num
  have W2 : (w:ℚ)^2=1 := by rcases wc with h|h <;> rw [h] <;> norm_num
  have eta := congrArg embed Eη
  simp only [map_mul,map_pow,map_intCast] at eta
  have eq := congrArg embed lift
  simp only [map_mul,map_pow,map_intCast] at eq
  have L := cubic_div b U0
  change embed (cubic b (z^2))/U^3=(w:K)*(((w:K)*T)^3+((w:K)*T+1)^2) at L
  rw [←eq] at L
  have equation : Y^2=X^3+(d:K)*(X+(d:K))^2 := calc
    Y^2=(embed η)^2*(j:K)*((j:K)*(embed q)^4/U^3) := by
      simp only [Y,U,map_pow]
      field_simp [z0]
    _=(d:K)^3*(((w:K)*T)^3+((w:K)*T+1)^2) := by rw [L,←mul_assoc,eta]
    _=X^3+(d:K)*(X+(d:K))^2 := by dsimp [X]; ring
  have imX : X.im=(d:ℚ)*(w:ℚ)*T.im := by simp [X,QuadraticAlgebra.im_mul]
  have imX' : X.im≠0 := by rw [imX]; exact mul_ne_zero (mul_ne_zero D0 W0) (phase_im Ur Ui)
  have hN := congrArg (QuadraticAlgebra.norm : K →* ℚ) (div_mul_cancel₀ (star U) U0)
  change (T*U).norm=(star U).norm at hN
  simp only [map_mul,QuadraticAlgebra.norm_star] at hN
  have NT : T.norm=1 := mul_right_cancel₀
    (fun h => U0 (QuadraticAlgebra.norm_eq_zero_iff_eq_zero.mp h)) (by simpa using hN)
  have NX : X.norm=(d:ℚ)^2 := by simp [X,map_mul,W2,NT]
  have normX : X.re^2+X.im^2=(d:ℚ)^2 := by
    simpa [QuadraticAlgebra.norm_def,pow_two] using NX
  have rd : (d:ℚ)=1 ∨ (d:ℚ)= -5 := by rcases D with rfl|rfl <;> norm_num
  refine ⟨d,X.re,X.im,Y.re,Y.im,rd,imX',normX,?_,?_⟩
  · have re := congrArg QuadraticAlgebra.re equation
    simp [pow_succ,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] at re
    linear_combination re
  · have im := congrArg QuadraticAlgebra.im equation
    simp [pow_succ,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] at im
    linear_combination im

/-- Actual class 17 is excluded for arbitrary primitive coprime odd block
norms once the two indicated rational affine point classifications are given. -/
theorem excluded_of_rational_points (one : RationalOne) (five : RationalMinusFive)
    {A : Fin 3 → G} (B : Blocks A) {m x y : ℤ}
    (distinct : (grid m x y).Injective2) (fit : Fits (namedWord 17 A) x y) : False := by
  obtain ⟨H⟩ := obstruction B distinct fit
  obtain ⟨j,hj,lift⟩ := H.cubic_scale
  have axes := EFEComposite.pow_off_axes (B.primitive 2) (B.odd 2) (B.big 2) (show 0<2 by decide)
  obtain ⟨d,a,b,c,e,D,B0,N,R,J⟩ := gaussian_curve hj axes.1 axes.2 lift
  exact trace_obstruction one five D B0 N R J

#print axioms gaussian_curve
#print axioms excluded_of_rational_points
end ThreePrimeResidual.Physical.Binary.Last.Composite
