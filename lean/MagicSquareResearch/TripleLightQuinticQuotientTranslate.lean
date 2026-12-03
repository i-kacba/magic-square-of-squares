import MagicSquareResearch.TripleLightQuinticQuotientElliptic
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass

/-! The two missing squares as translated abscissa tests on one elliptic curve. -/
namespace MagicSquareCenter.TripleLightQuinticQuotient

def quotientCurve : WeierstrassCurve ℚ := ⟨1,0,0,-1,9⟩

theorem quotient_discriminant : quotientCurve.Δ= -35584 := by
  norm_num [quotientCurve,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆,WeierstrassCurve.b₈]

/-- The abscissa from the chord formula for adding (a,b). -/
def translatedX (X Y a b : ℚ) : ℚ :=
  ((Y-b)/(X-a))^2+(Y-b)/(X-a)-X-a

theorem first_translation {X Y : ℚ} (W : Weierstrass X Y) (h : X≠-2) :
    translatedX X Y (-2) (-1)=2*liftNumerator X Y/(X+2)^2 := by
  have hn : X+2≠0 := by intro H; apply h; linarith
  unfold translatedX liftNumerator
  simp only [sub_neg_eq_add]
  field_simp [hn]
  unfold Weierstrass at W
  linear_combination W

theorem second_translation {X Y : ℚ} (W : Weierstrass X Y) (h : X≠2) :
    translatedX X Y 2 3+2=4*(16-liftNumerator X Y)/(X-2)^2 := by
  have hn := sub_ne_zero.mpr h
  unfold translatedX liftNumerator
  field_simp [hn]
  unfold Weierstrass at W
  linear_combination W

private theorem square_div_sq_iff {a d : ℚ} (hn : d≠0) :
    IsSquare (a/d^2) ↔ IsSquare a := by
  constructor
  · rintro ⟨u,U⟩
    refine ⟨u*d,?_⟩
    have H := (div_eq_iff (pow_ne_zero _ hn)).mp U
    linear_combination H
  · rintro ⟨u,rfl⟩
    refine ⟨u/d,?_⟩
    field_simp

theorem square_tests_by_translation {X Y : ℚ} (W : Weierstrass X Y)
    (h₁ : X≠-2) (h₂ : X≠2) :
    (IsSquare (liftNumerator X Y) ∧ IsSquare (16-liftNumerator X Y)) ↔
      (IsSquare (translatedX X Y (-2) (-1)/2) ∧ IsSquare (translatedX X Y 2 3+2)) := by
  have n₁ : X+2≠0 := by intro H; apply h₁; linarith
  have n₂ : X-2≠0 := sub_ne_zero.mpr h₂
  rw [first_translation W h₁,second_translation W h₂]
  rw [show 2*liftNumerator X Y/(X+2)^2/2=liftNumerator X Y/(X+2)^2 by ring,
    show 4*(16-liftNumerator X Y)/(X-2)^2=(16-liftNumerator X Y)/((X-2)/2)^2 by
      field_simp [n₂]; ring]
  rw [square_div_sq_iff n₁,square_div_sq_iff (div_ne_zero n₂ (by norm_num))]

/-- The physical square conditions keep the point off both vertical
fibres where a translation formula uses a zero denominator. -/
theorem vertical_fibres_excluded {X Y : ℚ} (W : Weierstrass X Y)
    (pos : 0<liftNumerator X Y) (lt : liftNumerator X Y<16)
    (square : IsSquare (liftNumerator X Y)) : X≠-2 ∧ X≠2 := by
  constructor
  · intro eq
    rw [eq] at W pos square
    have H : (Y-3)*(Y+1)=0 := by unfold Weierstrass at W; linear_combination W
    rcases mul_eq_zero.mp H with same|same
    · have E : Y=3 := by linarith
      rw [E,show liftNumerator (-2) 3=8 by norm_num [liftNumerator]] at square
      exact (by decide +kernel : ¬ IsSquare (8:ℚ)) square
    · have E : Y= -1 := by linarith
      norm_num [E,liftNumerator] at pos
  · intro eq
    rw [eq] at W pos lt
    have H : (Y-3)*(Y+5)=0 := by unfold Weierstrass at W; linear_combination W
    rcases mul_eq_zero.mp H with same|same
    · have E : Y=3 := by linarith
      norm_num [E,liftNumerator] at lt
    · have E : Y= -5 := by linarith
      norm_num [E,liftNumerator] at pos

/-- The first individual square test yields this even sextic after translation. -/
theorem first_even_sextic {X Y u : ℚ} (W : Weierstrass X Y) (E : X=2*u^2) :
    (Y+X/2)^2=8*u^6+u^4-2*u^2+9 := by
  rw [E] at W ⊢
  unfold Weierstrass at W
  linear_combination W

/-- The complementary square test yields the other even sextic. -/
theorem second_even_sextic {X Y u : ℚ} (W : Weierstrass X Y) (E : X=u^2-2) :
    (2*Y+X)^2=4*u^6-23*u^4+40*u^2+16 := by
  rw [E] at W ⊢
  unfold Weierstrass at W
  linear_combination 4*W

/-- Eliminating the ordinate at the zero and unit fibres gives the
multiplicities of the two square functions. -/
theorem square_function_fibres (X : ℚ) :
    let Y₀ := (X^2-2*X-10)/2
    let Y₁ := (X^2-2*X+6)/2
    Y₀^2+X*Y₀-(X^3-X+9)=(X+2)^2*(X-2)*(X-8)/4 ∧
    Y₁^2+X*Y₁-(X^3-X+9)=X*(X-2)^3/4 := by
  dsimp only
  constructor <;> ring

#print axioms square_function_fibres

#print axioms quotient_discriminant
#print axioms square_tests_by_translation
#print axioms vertical_fibres_excluded
#print axioms first_even_sextic
#print axioms second_even_sextic
end MagicSquareCenter.TripleLightQuinticQuotient

