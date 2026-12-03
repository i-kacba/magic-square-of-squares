
import Mathlib

/-! Algebraic checks for the common fractional-linear root transform. -/

namespace MagicSquares.Witness.Mobius

theorem finite_normal_form (a b d e s : ℚ) (hd : d ≠ 0) (hden : d*s+e ≠ 0) :
    (a*s+b)/(d*s+e) = a/d + ((b*d-a*e)/d^2) * (1/(s-(-e/d))) := by
  have he : s-(-e/d) = (d*s+e)/d := by
    rw [neg_div, sub_neg_eq_add, add_div_eq_mul_add_div s e hd, mul_comm s d]
  rw [he, div_div_eq_mul_div]
  generalize hu : d*s+e = u at hden ⊢
  field_simp [hd, hden]
  rw [← hu]
  ring

/-- Subtracting two three-cell sums cancels the three constant squares. -/
theorem shift_contrast (a b c d e f z : ℚ) :
    ((a+z)^2+(b+z)^2+(c+z)^2)-((d+z)^2+(e+z)^2+(f+z)^2) =
      (a^2+b^2+c^2-d^2-e^2-f^2)+2*z*(a+b+c-d-e-f) := by
  ring

theorem two_moments (a b c d : ℚ)
    (hs : a+b=c+d) (hq : a^2+b^2=c^2+d^2) :
    a = c ∨ a = d := by
  have hp : a*b=c*d := by
    linear_combination ((a+b+c+d)/2)*hs-(1/2:ℚ)*hq
  have hz : (a-c)*(a-d)=0 := by
    linear_combination a*hs-hp
  simpa only [mul_eq_zero, sub_eq_zero] using hz

/-- Cancel the shared cell from two intersecting lines. If their four other
roots are distinct, preserving their square sums forces zero affine shift. -/
theorem affine_rigidity (a b c d z : ℚ) (hac : a ≠ c) (had : a ≠ d)
    (hbefore : a^2+b^2=c^2+d^2)
    (hafter : (a+z)^2+(b+z)^2=(c+z)^2+(d+z)^2) :
    z = 0 := by
  have hz : z*(a+b-(c+d))=0 := by
    linear_combination (1/2:ℚ)*(hafter-hbefore)
  rcases mul_eq_zero.mp hz with hz | hs
  · exact hz
  · rcases two_moments a b c d (sub_eq_zero.mp hs) hbefore with he | he
    · exact (hac he).elim
    · exact (had he).elim

/-- Here n = P·D and nd is its derivative given by the product rule. -/
theorem cleared_line_iff (p pd n nd d dd z : ℚ) (hp : p ≠ 0)
    (hn : n = p*d) (hnd : nd = pd*d+p*dd) :
    dd+2*z*d=0 ↔ p*nd+(2*z*p-pd)*n=0 := by
  rw [hn,hnd]
  have he : p*(pd*d+p*dd)+(2*z*p-pd)*(p*d) = p^2*(dd+2*z*d) := by ring
  rw [he,mul_eq_zero,or_iff_right (pow_ne_zero 2 hp)]

/-- A nonzero pivot makes the Wronskian test sufficient as well as necessary. -/
theorem wronskians_iff {ι : Type*} (n nd : ι → ℚ) (p pd : ℚ) (hp : p ≠ 0)
    (j : ι) (hj : n j ≠ 0) :
    (∃ z : ℚ, ∀ i, p*nd i+(2*z*p-pd)*n i=0) ↔
      ∀ i, nd i*n j=nd j*n i := by
  constructor
  · rintro ⟨z,hz⟩ i
    have he : p*(nd i*n j-nd j*n i)=0 := by
      linear_combination n j*hz i-n i*hz j
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hp)
  · intro h
    refine ⟨(pd/p-nd j/n j)/2, fun i => ?_⟩
    have hi : nd i = nd j/n j*n i := by
      calc
        nd i = nd i*n j/n j := by field_simp
        _ = nd j/n j*n i := by rw [h i]; ring
    rw [hi]
    field_simp
    ring

open Polynomial

/-- A modular unit gcd is sound if some input retains its leading coefficient.
The primitive integer common divisor can be tested after rational extension. -/
theorem modular_unit_sound {ι K : Type*} [Field K] (φ : ℤ →+* K)
    (w : ι → Polynomial ℤ) (j : ι) (hj : φ (w j).leadingCoeff ≠ 0)
    (hunit : ∀ q : Polynomial K, (∀ i, q ∣ (w i).map φ) → IsUnit q)
    (q : Polynomial ℤ) (hprim : q.IsPrimitive)
    (hq : ∀ i, q.map (Int.castRingHom ℚ) ∣ (w i).map (Int.castRingHom ℚ)) :
    q.natDegree = 0 := by
  have hz (i : ι) : q ∣ w i :=
    (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast q (w i) hprim).mpr (hq i)
  have hl : φ q.leadingCoeff ≠ 0 := by
    obtain ⟨r, hr⟩ := hz j
    intro he
    apply hj
    rw [hr, leadingCoeff_mul, map_mul, he, zero_mul]
  have hm (i : ι) : q.map φ ∣ (w i).map φ := by
    obtain ⟨r, hr⟩ := hz i
    exact ⟨r.map φ, by rw [hr, Polynomial.map_mul]⟩
  rw [← natDegree_map_of_leadingCoeff_ne_zero φ hl]
  exact natDegree_eq_zero_of_isUnit (hunit _ hm)

#print axioms finite_normal_form
#print axioms shift_contrast
#print axioms two_moments
#print axioms affine_rigidity
#print axioms cleared_line_iff
#print axioms wronskians_iff
#print axioms modular_unit_sound

end MagicSquares.Witness.Mobius
