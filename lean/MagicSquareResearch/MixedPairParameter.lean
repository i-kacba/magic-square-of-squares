import MagicSquareResearch.SquarefreeDoublePairGeometry

/-! Rational circle parameters for the mixed placement of the doubled pair. -/
namespace MagicSquareCenter.SquarefreeDoublePair

/-- Stereographic projection with the axis points removed. -/
theorem mixed_circle_parameter {r t : ℚ} (rn : r≠0) (tn : t≠0) (unit : r^2+t^2=1) :
    ∃ u : ℚ, u≠0 ∧ u^2≠1 ∧ r=(1-u^2)/(1+u^2) ∧ t=2*u/(1+u^2) := by
  have lower : 0<1+r := by nlinarith only [unit,sq_pos_of_ne_zero tn,sq_nonneg (1+r)]
  let u := t/(1+r)
  have scalar : (1+u^2)*(1+r)=2 := by
    dsimp [u]
    field_simp [lower.ne']
    nlinarith only [unit]
  have den : (1+u^2)≠0 := by positivity
  have R : r=(1-u^2)/(1+u^2) := (eq_div_iff den).mpr (by linarith only [scalar])
  have T : t=2*u/(1+u^2) := by
    apply (eq_div_iff den).mpr
    have H : u*(1+r)=t := div_mul_cancel₀ _ lower.ne'
    rw [←H]
    linear_combination u*scalar
  refine ⟨u,div_ne_zero tn lower.ne',?_,R,T⟩
  intro eq
  apply rn
  simp [eq] at R
  exact R

def mixedOctic (u : ℚ) : ℚ := u^8-16*u^6+126*u^4+80*u^2+1

def mixedSexticLeft (u : ℚ) : ℚ := u^6+11*u^4-29*u^2+25

def mixedSexticRight (u : ℚ) : ℚ := u^6+43*u^4-61*u^2+25

theorem mixed_positive_curve {r t : ℚ} (rn : r≠0) (tn : t≠0) (unit : r^2+t^2=1)
    (Q : IsSquare (4*r^4-12*r^3-15*r^2+12*r+12)) :
    ∃ u y : ℚ, u≠0 ∧ u^2≠1 ∧ r=(1-u^2)/(1+u^2) ∧ t=2*u/(1+u^2) ∧ y^2=mixedOctic u := by
  obtain ⟨u,un,une,R,T⟩ := mixed_circle_parameter rn tn unit
  obtain ⟨q,S⟩ := (isSquare_iff_exists_sq _).mp Q
  refine ⟨u,(1+u^2)^2*q,un,une,R,T,?_⟩
  have den : (1+u^2)≠0 := by positivity
  rw [mul_pow,←S,R]
  unfold mixedOctic
  field_simp [den]
  <;> ring

private theorem mixed_negative_product {a b : ℚ} (an : a≠0) (P : PairData a (a+b) b (a-b))
    (slope : (1-8*P.r^2*(1+P.r))*a=4*P.r^2*(2*P.r+3)*b) :
    ∃ z : ℚ, z^2=(8*P.r^3+12*P.r^2+4*P.r+1)*(16*P.r^3+12*P.r^2-4*P.r+1) := by
  let A := 1-8*P.r^2*(1+P.r)
  let B := 4*P.r^2*(2*P.r+3)
  have D : (a+b)*B=a*(A+B) := by change A*a=B*b at slope; linear_combination -slope
  have H : (P.t*B)^2=(a*B)^2+2*P.r*(a*B)*((a+b)*B)+((a+b)*B)^2 := by
    linear_combination -B^2*P.high
  rw [D] at H
  refine ⟨P.t*B/a,?_⟩
  rw [div_pow]
  apply (div_eq_iff (pow_ne_zero 2 an)).mpr
  rw [H]
  dsimp [A,B]
  ring

/-- The two physical mixed branches give explicit hyperelliptic equations in one
rational variable outside the axis values. -/
theorem mixed_curves {a b : ℚ} (an : a≠0) (bn : b≠0) (P : PairData a (a+b) b (a-b)) :
    ∃ u y : ℚ, u≠0 ∧ u^2≠1 ∧ P.r=(1-u^2)/(1+u^2) ∧ P.t=2*u/(1+u^2) ∧
      (y^2=mixedOctic u ∨ y^2=mixedSexticLeft u*mixedSexticRight u) := by
  rcases mixed_condition an bn P with ⟨_,Q⟩|⟨_,L⟩
  · obtain ⟨u,y,un,une,R,T,E⟩ := mixed_positive_curve P.rne P.tne P.circle Q
    exact ⟨u,y,un,une,R,T,Or.inl E⟩
  · obtain ⟨u,un,une,R,T⟩ := mixed_circle_parameter P.rne P.tne P.circle
    obtain ⟨z,S⟩ := mixed_negative_product an P L
    refine ⟨u,(1+u^2)^3*z,un,une,R,T,Or.inr ?_⟩
    rw [mul_pow,S,R]
    have den : (1+u^2)≠0 := by positivity
    unfold mixedSexticLeft mixedSexticRight
    field_simp [den]
    <;> ring

#print axioms mixed_positive_curve
#print axioms mixed_curves
end MagicSquareCenter.SquarefreeDoublePair
