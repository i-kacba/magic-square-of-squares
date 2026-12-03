import MagicSquareResearch.WitnessRectangle
import Mathlib.Data.Rat.Sqrt

/-! Arithmetic reductions for the inverse search using two prescribed offsets. -/

namespace MagicSquares.Witness.OffsetRatio

theorem paired_offset {r s : ℚ} (h : r^2+s^2=1) :
    1+2*r*s=(r+s)^2 ∧ 1-2*r*s=(r-s)^2 ∧
    (2*r*s)^2+(r^2-s^2)^2=1 := by
  refine ⟨?_,?_,?_⟩
  · linear_combination -h
  · linear_combination -h
  · linear_combination (r^2+s^2+1)*h

theorem pair_is_parametrized {u : ℚ} (hu : 0<u) (hu' : u<1)
    (h₁ : IsSquare (1+u)) (h₂ : IsSquare (1-u)) :
    ∃ r s : ℚ, 0<s ∧ s<r ∧ r^2+s^2=1 ∧ 2*r*s=u := by
  obtain ⟨p,hp⟩ := h₁.exists_sq
  obtain ⟨q,hq⟩ := h₂.exists_sq
  have e₁ : |p|^2=1+u := by rw [sq_abs,←hp]
  have e₂ : |q|^2=1-u := by rw [sq_abs,←hq]
  have hq₀ : 0 < |q| := by
    apply abs_pos.mpr
    intro e
    rw [e,abs_zero] at e₂
    linarith
  have hl : |q| < |p| := (sq_lt_sq₀ (abs_nonneg _) (abs_nonneg _)).mp (by rw [e₁,e₂]; linarith)
  refine ⟨(|p|+|q|)/2,(|p|-|q|)/2,by linarith,by linarith,?_,?_⟩
  · linear_combination (e₁+e₂)/2
  · linear_combination (e₁-e₂)/2

private theorem factorization_even_of_square {n : ℕ} (h : IsSquare n) (p : ℕ) :
    n.factorization p % 2 = 0 := by
  obtain ⟨r,hr⟩ := h
  by_cases hn : r=0
  · simp [hr,hn]
  · rw [hr,Nat.factorization_mul hn hn,Finsupp.add_apply]
    omega

/-- An odd prime exponent in the numerator of the larger offset must
occur in the numerator of the smaller offset if the reduced quotient
has a square denominator. Here `Z²` and `U²` are the original denominators. -/
theorem required_prime {A B U Z p : ℕ} (hp : p.Prime) (hb : B≠0) (hu : U≠0)
    (hZ : ¬p ∣ Z) (hB : B.factorization p % 2 = 1) (hA : ¬p ∣ A) :
    ¬IsSquare ((B*U^2)/Nat.gcd (A*Z^2) (B*U^2)) := by
  let d := Nat.gcd (A*Z^2) (B*U^2)
  let q := B*U^2
  have hq : q≠0 := mul_ne_zero hb (pow_ne_zero _ hu)
  have hg : d ∣ q := Nat.gcd_dvd_right _ _
  have hd : d≠0 := by
    intro h
    apply hq
    simpa [h] using hg
  have hpd : ¬p ∣ d := by
    intro h
    rcases hp.dvd_mul.mp (h.trans (Nat.gcd_dvd_left (A*Z^2) q)) with ha | hz
    · exact hA ha
    · exact hZ (hp.dvd_of_dvd_pow hz)
  have hq' : q/d≠0 := by
    intro h
    apply hq
    have e := Nat.div_mul_cancel hg
    simpa [h] using e.symm
  have hfac : (q/d).factorization p = q.factorization p := by
    calc
      _ = ((q/d)*d).factorization p := by
        rw [Nat.factorization_mul hq' hd,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hpd,add_zero]
      _ = _ := by rw [Nat.div_mul_cancel hg]
  intro h
  have hEven := factorization_even_of_square h p
  change (q/d).factorization p % 2 = 0 at hEven
  rw [hfac] at hEven
  unfold q at hEven
  rw [pow_two,Nat.factorization_mul hb (mul_ne_zero hu hu),
      Nat.factorization_mul hu hu,Finsupp.add_apply,Finsupp.add_apply] at hEven
  omega

theorem same_two_exponent {A B U Z a h g : ℕ}
    (hA : A≠0) (hB : B≠0) (hU : U≠0) (hZ : Z≠0)
    (ha : a≠0) (hh : h≠0) (hg : g≠0)
    (uOdd : ¬2∣U) (zOdd : ¬2∣Z) (aOdd : ¬2∣a) (hOdd : ¬2∣h)
    (eA : A*Z^2=a*g) (eB : B*U^2=h*g) : A.factorization 2=B.factorization 2 := by
  have e {A Z a : ℕ} (hA : A≠0) (hZ : Z≠0) (ha : a≠0)
      (zOdd : ¬2∣Z) (aOdd : ¬2∣a) (he : A*Z^2=a*g) : A.factorization 2=g.factorization 2 := by
    have h := congrArg (fun n : ℕ => n.factorization 2) he
    rw [pow_two,Nat.factorization_mul hA (mul_ne_zero hZ hZ),
      Nat.factorization_mul hZ hZ,Nat.factorization_mul ha hg] at h
    simpa only [Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd zOdd,
      Nat.factorization_eq_zero_of_not_dvd aOdd,zero_add,add_zero] using h
  exact (e hA hZ ha zOdd aOdd eA).trans (e hB hU hh uOdd hOdd eB).symm

def numerator (X z : ℚ) : ℚ := X^2-2*X+z^2
def denominator (X z : ℚ) : ℚ := X^2-2*z^2*X+z^2

theorem recover_first_circle {X Y z w : ℚ} (h : Y^2=X*(X-1)*(X-z^2))
    (hw : w^2=1-z^2) (hd : denominator X z ≠ 0) :
    (numerator X z/denominator X z)^2+(2*w*Y/denominator X z)^2=1 := by
  rw [div_pow,div_pow,← add_div,div_eq_iff (pow_ne_zero 2 hd),one_mul]
  unfold numerator denominator
  linear_combination 4*w^2*h+4*X*(X-1)*(X-z^2)*hw

theorem paired_values_iff_denominator {X z : ℚ} (hz : 0<z) (_hz' : z<1)
    (h₁ : IsSquare (1+z)) (h₂ : IsSquare (1-z))
    (hX : X ≠ z) (hd : denominator X z ≠ 0) :
    let u := z*numerator X z/denominator X z
    (IsSquare (1+u) ∧ IsSquare (1-u)) ↔ IsSquare (denominator X z) := by
  dsimp only
  let u := z*numerator X z/denominator X z
  change (IsSquare (1+u) ∧ IsSquare (1-u)) ↔ IsSquare (denominator X z)
  have ep : 1+u=(1+z)*(X-z)^2/denominator X z := by
    dsimp [u]; field_simp [hd]; unfold numerator denominator; ring
  have em : 1-u=(1-z)*(X+z)^2/denominator X z := by
    dsimp [u]; field_simp [hd]; unfold numerator denominator; ring
  have hp := h₁.mul (show IsSquare ((X-z)^2) from ⟨X-z,pow_two _⟩)
  have hm := h₂.mul (show IsSquare ((X+z)^2) from ⟨X+z,pow_two _⟩)
  constructor
  · rintro ⟨h,_⟩
    have hn : 1+u ≠ 0 := by
      rw [ep]
      exact div_ne_zero (mul_ne_zero (by positivity) (pow_ne_zero _ (sub_ne_zero.mpr hX))) hd
    have e : denominator X z = (1+z)*(X-z)^2/(1+u) := by
      apply (eq_div_iff hn).mpr
      rw [ep]
      field_simp [hd]
    rw [e]
    exact hp.div h
  · intro h
    rw [ep,em]
    exact ⟨hp.div h,hm.div h⟩

theorem remaining_two_are_exact {u v : ℚ}
    (ua : IsSquare (1+u)) (ub : IsSquare (1-u))
    (e₀ : IsSquare (1-u-v)) (e₁ : IsSquare (1+v-u))
    (e₂ : IsSquare (1+u-v)) (e₃ : IsSquare (1+u+v)) :
    (∀ i j, IsSquare (Rectangle.grid u v 1 i j)) ↔ IsSquare (1+v) ∧ IsSquare (1-v) := by
  constructor
  · intro h
    exact ⟨by simpa [Rectangle.grid,Rectangle.field,Rectangle.offsets] using h 0 2,
      by simpa [Rectangle.grid,Rectangle.field,Rectangle.offsets,sub_eq_add_neg] using h 2 0⟩
  · rintro ⟨vc,vd⟩ i j
    fin_cases i <;> fin_cases j <;> simp [Rectangle.grid,Rectangle.field,Rectangle.offsets,sub_eq_add_neg]
    · exact ua
    · simpa only [sub_eq_add_neg,add_assoc] using e₀
    · exact vc
    · simpa only [sub_eq_add_neg,add_assoc] using e₁
    · simpa only [sub_eq_add_neg,add_assoc] using e₂
    · simpa only [sub_eq_add_neg,add_assoc] using vd
    · simpa only [sub_eq_add_neg,add_assoc] using e₃
    · simpa only [sub_eq_add_neg,add_assoc] using ub

#print axioms paired_offset
#print axioms pair_is_parametrized
#print axioms required_prime
#print axioms same_two_exponent
#print axioms recover_first_circle
#print axioms paired_values_iff_denominator
#print axioms remaining_two_are_exact

end MagicSquares.Witness.OffsetRatio
