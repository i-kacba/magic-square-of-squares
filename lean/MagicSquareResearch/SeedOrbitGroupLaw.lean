import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic

/-! Homogeneous abscissa identities in the mathlib group of rational points
of y² = x³ + kx. The identities also hold at infinity and at two-torsion. -/

namespace MagicSquareCoupledAbscissa.SeedOrbit

open WeierstrassCurve.Affine
open WeierstrassCurve.Affine.Point

def curve (k : ℚ) : WeierstrassCurve.Affine ℚ := ⟨0,0,0,k,0⟩

theorem curve_elliptic {k : ℚ} (hk : k≠0) : (curve k).IsElliptic := by
  constructor
  apply isUnit_iff_ne_zero.mpr
  have E : (curve k).Δ = -64*k^3 := by
    simp [curve,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈]
    ring
  rw [E]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ hk)

private theorem eqn {k x y : ℚ} (h : (curve k).Nonsingular x y) :
    y^2=x*(x^2+k) := by
  have E := ((curve k).equation_iff x y).mp h.1
  simp [curve] at E
  linear_combination E

private theorem neg_y (k x y : ℚ) : (curve k).negY x y = -y := by
  simp [negY,curve]

/-- Either ordinate of a rational seed gives a nonsingular point. -/
def seed {k : ℚ} (hk : k≠0) (y : ℚ) (hy : y^2=1+k) : (curve k).Point :=
  .some 1 y (by
    let _ := curve_elliptic hk
    apply (curve k).equation_iff_nonsingular.mp
    simpa [equation_iff,curve] using hy)

@[simp] theorem seed_xRep {k : ℚ} (hk : k≠0) (y : ℚ) (hy : y^2=1+k) :
    (seed hk y hy).xRep=![1,1] := rfl

private theorem tangent {k x y : ℚ} (E : y^2=x*(x^2+k)) (n : y≠0) :
    (x^2-k)^2=4*x*(x^2+k)*(((3*x^2+k)/(2*y))^2-x-x) := by
  calc (x^2-k)^2 = (3*x^2+k)^2-8*x*y^2 := by rw [E]; ring
       _ = _ := by
         rw [show 4*x*(x^2+k)=(2*y)^2 by linear_combination -4*E]
         field_simp [n]
         ring

theorem double_xRep (k : ℚ) (P : (curve k).Point) :
    (P.xRep 0^2-k*P.xRep 1^2)^2*(P+P).xRep 1 =
    4*P.xRep 0*P.xRep 1*(P.xRep 0^2+k*P.xRep 1^2)*(P+P).xRep 0 := by
  cases P with
  | zero => norm_num [← zero_def]
  | some x y h =>
    have E := eqn h
    by_cases v : y=(curve k).negY x y
    · rw [add_self_of_Y_eq v]
      simp only [neg_y] at v
      have yy : y=0 := by linarith
      simp [yy] at E
      simp [E,mul_assoc]
    · rw [add_self_of_Y_ne v]
      simp only [xRep_some,Matrix.cons_val_zero,Matrix.cons_val_one,
        slope_of_Y_ne rfl v,addX,neg_y]
      simp [curve] at v ⊢
      convert tangent E (by intro H; apply v; simp [H]) using 1
      ring

private def chord (x u y v : ℚ) := ((y-v)/(x-u))^2-x-u

private theorem chord_num {k x u y v : ℚ} (E : y^2=x*(x^2+k))
    (F : v^2=u*(u^2+k)) (ne : x≠u) :
    (x-u)^2*chord x u y v=(x+u)*(x*u+k)-2*y*v := by
  calc (x-u)^2*chord x u y v = (y-v)^2-(x+u)*(x-u)^2 := by
         unfold chord
         field_simp [sub_ne_zero.mpr ne]
         ring
       _ = _ := by linear_combination E+F

private theorem chord_product {k x u y v : ℚ} (E : y^2=x*(x^2+k))
    (F : v^2=u*(u^2+k)) (ne : x≠u) :
    (x*u-k)^2=(x-u)^2*chord x u y v*chord x u y (-v) := by
  apply mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr ne))
  calc (x-u)^2*(x*u-k)^2 = ((x+u)*(x*u+k))^2-4*y^2*v^2 := by rw [E,F]; ring
       _ = ((x+u)*(x*u+k)-2*y*v)*((x+u)*(x*u+k)-2*y*(-v)) := by ring
       _ = _ := by
         rw [←chord_num E F ne,←chord_num E (by simpa using F : (-v)^2=u*(u^2+k)) ne]
         ring

/-- The projective product identity for x(P+Q) and x(P-Q), without
division by an abscissa, a determinant, or an affine denominator. -/
theorem sum_difference_xRep (k : ℚ) (P Q : (curve k).Point) :
    (P.xRep 0*Q.xRep 0-k*P.xRep 1*Q.xRep 1)^2*(P+Q).xRep 1*(P-Q).xRep 1 =
    (P.xRep 0*Q.xRep 1-Q.xRep 0*P.xRep 1)^2*(P+Q).xRep 0*(P-Q).xRep 0 := by
  cases P with
  | zero =>
    simp [← zero_def,pow_two]
    ring
  | some x y P =>
    cases Q with
    | zero => simp [← zero_def,pow_two]
    | some u v Q =>
      by_cases h : x=u
      · rcases (X_eq_iff (h₁:=P) (h₂:=Q)).mp h with plus|minus
        · rw [plus,sub_self]; simp
        · rw [minus,neg_add_cancel]; simp
      · simp only [sub_eq_add_neg (Point.some x y P) (Point.some u v Q),neg_some,add_of_X_ne h]
        simp only [xRep_some,Matrix.cons_val_zero,Matrix.cons_val_one,mul_one]
        simpa [slope_of_X_ne h,addX,neg_y,curve,chord] using chord_product (eqn P) (eqn Q) h

#print axioms double_xRep
#print axioms sum_difference_xRep
#print axioms curve_elliptic

end MagicSquareCoupledAbscissa.SeedOrbit
