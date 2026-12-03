import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic

/-! Integral formal coordinates and differential coefficients at the two branch points. -/

namespace MagicSquareCenter.MixedChabautyDisk

open scoped PowerSeries Polynomial

/-- The affine equation is `y² = zeroPolynomial(x)`. -/
noncomputable def zeroPolynomial (R : Type*) [CommRing R] : R[X] :=
  (Polynomial.X^4-16*Polynomial.X^3+126*Polynomial.X^2+80*Polynomial.X+1)*Polynomial.X

/-- In coordinates `v=1/x`, `w=y/x³`, the equation is `w² = infinityPolynomial(v)`. -/
noncomputable def infinityPolynomial (R : Type*) [CommRing R] : R[X] :=
  (1-16*Polynomial.X+126*Polynomial.X^2+80*Polynomial.X^3+Polynomial.X^4)*Polynomial.X

/-- Reciprocal chart on the complement of the affine branch point. -/
theorem inverse_coordinate_equation {F : Type*} [Field F] {x y : F} (hx : x≠0)
    (h : y^2=x*(x^4-16*x^3+126*x^2+80*x+1)) :
    (y/x^3)^2=(infinityPolynomial F).eval x⁻¹ := by
  simp [infinityPolynomial]
  rw [div_pow,h]
  field_simp [hx]

/-- The factor from `dx = -dv/v²` transforms the differential to
`−(b+av) dv/(2w)` in the reciprocal chart. -/
theorem inverse_coordinate_form {F : Type*} [Field F] [CharZero F] (a b : F)
    {v w : F} (hv : v≠0) (hw : w≠0) :
    (a+b*v⁻¹)*(-(v⁻¹)^2)/(2*(w/v^3)) = -(b+a*v)/(2*w) := by
  field_simp [hv,hw]; ring

private theorem derivative_constant {R : Type*} [CommRing R]
    (G : R[X]) (h : G.coeff 1=1) :
    PowerSeries.constantCoeff (G.derivative:R⟦X⟧)=1 := by
  rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,Polynomial.coeff_coe,
    Polynomial.coeff_derivative]
  simpa using h

/-- In the parameter `q` on the formal chart `q²=G(x)`, with
`G(0)=0` and `G'(0)=1`, the regular pullback of
`(a+b*x) dx/(2q)` has integral coefficients and constant coefficient `a`. -/
theorem integral_form_chart {R : Type*} [CommRing R] (G : R[X])
    (h0 : G.coeff 0=0) (h1 : G.coeff 1=1) (a b : R) :
    ∃ x W : R⟦X⟧, x.constantCoeff=0 ∧
      Polynomial.aeval x G=(PowerSeries.X:R⟦X⟧)^2 ∧
      W.constantCoeff=a ∧
      W*(2*PowerSeries.X)=(PowerSeries.C a+PowerSeries.C b*x)*PowerSeries.derivative R x := by
  let g : R⟦X⟧ := G
  have g0 : g.constantCoeff=0 := by
    change PowerSeries.constantCoeff (G:R⟦X⟧)=0
    rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,Polynomial.coeff_coe,h0]
  have g1 : IsUnit (g.coeff 1) := by
    change IsUnit (PowerSeries.coeff 1 (G:R⟦X⟧))
    rw [Polynomial.coeff_coe,h1]
    exact isUnit_one
  let I := g.substInvOfIsUnit g1
  let t : R⟦X⟧ := PowerSeries.X^2
  let x : R⟦X⟧ := I.subst t
  have x0 : x.constantCoeff=0 := by
    change PowerSeries.constantCoeff (I.subst ((PowerSeries.X:R⟦X⟧)^2))=0
    rw [PowerSeries.constantCoeff_subst_X_pow (by decide : 2≠0)]
    simp [I]
  have hs : PowerSeries.HasSubst x := .of_constantCoeff_zero x0
  have ht : PowerSeries.HasSubst t := PowerSeries.HasSubst.X_pow (by decide : 2≠0)
  have HI : PowerSeries.HasSubst I := PowerSeries.HasSubst.substInvOfIsUnit _ _
  have E : g.subst x=t := by
    rw [show x=I.subst t from rfl,←PowerSeries.subst_comp_subst_apply HI ht,
      show g.subst I=PowerSeries.X from g.subst_substInvOfIsUnit_right g0 g1,
      PowerSeries.subst_X ht]
  let J : R⟦X⟧ := (G.derivative:R⟦X⟧).subst x
  have J0 : J.constantCoeff=1 := by
    let H : R⟦X⟧ := G.derivative
    have H0 : (H-1).constantCoeff=0 := by simp [H,derivative_constant G h1]
    have K : ((H-1).subst x).constantCoeff=0 :=
      PowerSeries.constantCoeff_subst_eq_zero x0 _ H0
    rw [PowerSeries.subst_sub hs] at K
    have O : (1:R⟦X⟧).subst x=1 := by
      rw [←PowerSeries.coe_substAlgHom hs,map_one]
    rw [O,map_sub,map_one,sub_eq_zero] at K
    exact K
  have DE : J*PowerSeries.derivative R x=2*PowerSeries.X := by
    have EN := congrArg (PowerSeries.derivative R) E
    rw [PowerSeries.derivative_subst hs] at EN
    change ((PowerSeries.derivative R (G:R⟦X⟧)).subst x)*PowerSeries.derivative R x =
      PowerSeries.derivative R (PowerSeries.X^2) at EN
    rw [PowerSeries.derivative_coe,PowerSeries.derivative_pow,PowerSeries.derivative_X] at EN
    simpa [J] using EN
  let W := (PowerSeries.C a+PowerSeries.C b*x)*(PowerSeries.invOfUnit J 1)
  have W0 : W.constantCoeff=a := by
    simp [W,x0]
  refine ⟨x,W,x0,?_,W0,?_⟩
  · rw [←PowerSeries.subst_coe hs]
    exact E
  · calc
      W*(2*PowerSeries.X) = W*(J*PowerSeries.derivative R x) := by rw [DE]
      _ = ((PowerSeries.C a+PowerSeries.C b*x)*(PowerSeries.invOfUnit J 1*J))*
            PowerSeries.derivative R x := by simp only [W,mul_assoc]
      _ = _ := by rw [PowerSeries.invOfUnit_mul _ _ (by simpa using J0),mul_one]

/-- At `(0,0)` the constant coefficient in parameter `y` is `a`. -/
theorem zero_chart {R : Type*} [CommRing R] (a b : R) :
    ∃ x W : R⟦X⟧, x.constantCoeff=0 ∧
      Polynomial.aeval x (zeroPolynomial R)=(PowerSeries.X:R⟦X⟧)^2 ∧
      W.constantCoeff=a ∧
      W*(2*PowerSeries.X)=(PowerSeries.C a+PowerSeries.C b*x)*PowerSeries.derivative R x := by
  apply integral_form_chart
  · simp [zeroPolynomial]
  · change ((Polynomial.X^4-16*Polynomial.X^3+126*Polynomial.X^2+80*Polynomial.X+1)*
        (Polynomial.X:R[X])).coeff (0+1)=1
    rw [Polynomial.coeff_mul_X]
    simp

/-- At infinity the constant coefficient in parameter `w=y/x³` is `−b`. -/
theorem infinity_chart {R : Type*} [CommRing R] (a b : R) :
    ∃ v W : R⟦X⟧, v.constantCoeff=0 ∧
      Polynomial.aeval v (infinityPolynomial R)=(PowerSeries.X:R⟦X⟧)^2 ∧
      W.constantCoeff= -b ∧
      W*(2*PowerSeries.X)=(PowerSeries.C (-b)+PowerSeries.C (-a)*v)*PowerSeries.derivative R v := by
  apply integral_form_chart
  · simp [infinityPolynomial]
  · change ((1-16*Polynomial.X+126*Polynomial.X^2+80*Polynomial.X^3+Polynomial.X^4)*
        (Polynomial.X:R[X])).coeff (0+1)=1
    rw [Polynomial.coeff_mul_X]
    simp

#print axioms inverse_coordinate_equation
#print axioms inverse_coordinate_form
#print axioms zero_chart
#print axioms infinity_chart

end MagicSquareCenter.MixedChabautyDisk
