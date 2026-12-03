import MagicSquareResearch.CommonAbscissa

/-! A rational parameter for the three square pair-products on a fixed corner. -/

namespace MagicSquareCornerFiber

open MagicSquareCorner MagicSquareCommonAbscissa

def den (u k : ℚ) := (2+u)+(2-u)*k^2
def lower (u k : ℚ) := den u k-2*((2+u)+(2-u)*k)
def upper (u k : ℚ) := den u k-2*k*((2+u)+(2-u)*k)
def cubic (u k : ℚ) := 4*k*(k-1)*((2+u)+(2-u)*k)
def quartic (u k : ℚ) := cubic u k-u*(den u k)^2

theorem fiber_identities (u k : ℚ) :
    (den u k)^2-(lower u k)^2 = (2-u)*cubic u k ∧
    (upper u k)^2-(den u k)^2 = (2+u)*cubic u k ∧
    quartic u k = -(k+1)*(u*k-(2+u))*((2-u)*k+u)*((2-u)*k-(2+u)) := by
  dsimp [quartic,cubic,upper,lower,den]
  exact ⟨by ring,by ring,by ring⟩

private theorem conic_line {u k l m r : ℚ} (hlm : l ≠ m)
    (line : r-m=k*(l-m))
    (conic : (2+u)*l^2+(2-u)*r^2=4*m^2) :
    den u k*l=m*lower u k ∧ den u k*r=m*upper u k := by
  have eqr : r=m+k*(l-m) := by linarith only [line]
  rw [eqr] at conic ⊢
  have factor : (l-m)*(den u k*l-m*lower u k)=0 := by
    unfold lower den
    linear_combination conic
  have eq := (mul_eq_zero.mp factor).resolve_left (sub_ne_zero.mpr hlm)
  refine ⟨sub_eq_zero.mp eq,?_⟩
  unfold upper
  unfold lower at eq
  linear_combination k*eq

def Paired (u v l m r : ℚ) : Prop :=
  l^2=(1-u)^2-v^2 ∧ m^2=1-v^2 ∧ r^2=(1+u)^2-v^2

/-- Positive pair roots determine the slope through (1,1) on the conic.
The same nonzero scale p occurs in both square equations. -/
theorem encode {u v l m r : ℚ} (hu : 0 < u) (hu' : u < 1)
    (hl : 0 < l) (hm : 0 < m) (hr : 0 < r) (roots : Paired u v l m r) :
    ∃ k p : ℚ, k < 0 ∧ 0 < p ∧
      cubic u k=u*p^2 ∧ quartic u k=u*(p*v)^2 ∧
      p*l=lower u k ∧ p*m=den u k ∧ p*r=upper u k := by
  obtain ⟨el,em,er⟩ := roots
  have b : 0 < 2-u := by linarith
  have lm2 : l^2 < m^2 := by nlinarith only [el,em,mul_pos hu b]
  have mr2 : m^2 < r^2 := by nlinarith only [er,em,hu,sq_nonneg u]
  have lm : l < m := (sq_lt_sq₀ hl.le hm.le).mp lm2
  have mr : m < r := (sq_lt_sq₀ hm.le hr.le).mp mr2
  let k := (r-m)/(l-m)
  have line : r-m=k*(l-m) := by dsimp [k]; field_simp [sub_ne_zero.mpr lm.ne]
  have conic : (2+u)*l^2+(2-u)*r^2=4*m^2 := by
    linear_combination (2+u)*el+(2-u)*er-4*em
  obtain ⟨els,ers⟩ := conic_line lm.ne line conic
  have dp : 0 < den u k := by
    unfold den
    linarith only [hu,mul_nonneg b.le (sq_nonneg k)]
  let p := den u k/m
  have epm : p*m=den u k := by dsimp [p]; field_simp [hm.ne']
  have epl : p*l=lower u k := by dsimp [p]; field_simp [hm.ne'] <;> linarith only [els]
  have epr : p*r=upper u k := by dsimp [p]; field_simp [hm.ne'] <;> linarith only [ers]
  have diff := (fiber_identities u k).1
  rw [← epm,← epl] at diff
  have ec : cubic u k=u*p^2 := by
    apply mul_left_cancel₀ b.ne'
    linear_combination -diff+p^2*(em-el)
  refine ⟨k,p,div_neg_of_pos_of_neg (sub_pos.mpr mr) (sub_neg.mpr lm),
    div_pos dp hm,ec,?_,epl,epm,epr⟩
  unfold quartic
  rw [ec,← epm]
  linear_combination -(u*p^2)*em

theorem decode {u v k p : ℚ} (hu : u ≠ 0) (hp : p ≠ 0)
    (ec : cubic u k=u*p^2) (eq : quartic u k=u*(p*v)^2) :
    Paired u v (lower u k/p) (den u k/p) (upper u k/p) := by
  unfold quartic at eq
  rw [ec] at eq
  have mid : (den u k)^2=p^2*(1-v^2) := by
    apply mul_left_cancel₀ hu
    linear_combination -eq
  obtain ⟨ed,eu,_⟩ := fiber_identities u k
  rw [ec,mid] at ed eu
  unfold Paired
  rw [div_pow,div_pow,div_pow]
  refine ⟨(div_eq_iff (pow_ne_zero _ hp)).mpr ?_, (div_eq_iff (pow_ne_zero _ hp)).mpr ?_,
    (div_eq_iff (pow_ne_zero _ hp)).mpr ?_⟩
  · linear_combination -ed
  · linear_combination mid
  · linear_combination eu

#print axioms fiber_identities
#print axioms encode
#print axioms decode

end MagicSquareCornerFiber
