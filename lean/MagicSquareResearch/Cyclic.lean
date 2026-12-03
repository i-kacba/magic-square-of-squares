import MagicSquareResearch.WitnessRotation
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.RingTheory.Polynomial.RationalRoot

/-! A rational unit circle point off the axes has no three distinct positive
power projections with largest frequency an integral combination of the other two. -/

namespace MagicSquareCenter.Cyclic

open Polynomial MagicSquareCenter.Rotation
open MagicSquares.Witness.Rotation (gaussianMul)

def phasePower (u : Point) : ℕ → Point
  | 0 => (1,0)
  | n+1 => gaussianMul u (phasePower u n)

/-- A rational point on the unit circle with integral fourfold real coordinate lies on an axis. -/
theorem integral_four_axis (u : Point) (hu : normSq u = 1) (ht : IsIntegral ℤ (4*u.1)) :
    u.1 = 0 ∨ u.2 = 0 := by
  obtain ⟨x,hx⟩ := IsIntegrallyClosed.isIntegral_iff.mp ht
  change (x : ℚ) = 4*u.1 at hx
  have E : (4*u.2)^2 = (((16 : ℤ)-x^2 : ℤ) : ℚ) := by
    dsimp [normSq] at hu
    push_cast
    rw [hx]
    nlinarith
  have H : IsIntegral ℤ (4*u.2) := by
    refine ⟨(X^2-C (16-x^2) : ℤ[X]),monic_X_pow_sub_C _ (by decide),?_⟩
    change aeval (4*u.2) (X^2-C (16-x^2) : ℤ[X]) = 0
    simp only [map_sub,map_pow,aeval_X,aeval_C]
    apply sub_eq_zero.mpr
    simpa using E
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp H
  change (y : ℚ) = 4*u.2 at hy
  have eq : x^2+y^2 = (16:ℤ) := by
    exact_mod_cast (show (x:ℚ)^2+(y:ℚ)^2=16 by rw [hx,hy]; dsimp [normSq] at hu; nlinarith)
  have xl : -4 ≤ x := by nlinarith [sq_nonneg y]
  have xh : x ≤ 4 := by nlinarith [sq_nonneg y]
  have yl : -4 ≤ y := by nlinarith [sq_nonneg x]
  have yh : y ≤ 4 := by nlinarith [sq_nonneg x]
  have axes : x = 0 ∨ y = 0 := by interval_cases x <;> interval_cases y <;> norm_num at *
  rcases axes with rfl | rfl
  · left; simp at hx; linarith
  · right; simp at hy; linarith

theorem integral_trace_axis (u : Point) (hu : normSq u = 1) (ht : IsIntegral ℤ (2*u.1)) :
    u.1 = 0 ∨ u.2 = 0 := by
  apply integral_four_axis u hu
  rw [show 4*u.1 = 2*u.1+2*u.1 by ring]
  exact ht.add ht

noncomputable abbrev sinePolynomial (n : ℕ) : ℤ[X] := Chebyshev.S ℤ n

private theorem next (n : ℕ) : sinePolynomial (n+2) = X*sinePolynomial (n+1)-sinePolynomial n := by
  simpa only [sinePolynomial,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] using Chebyshev.S_add_two ℤ (n:ℤ)

theorem sinePolynomial_monic_degree (n : ℕ) : (sinePolynomial n).Monic ∧ (sinePolynomial n).degree = n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [sinePolynomial]
  | one => simp [sinePolynomial]
  | more n h k =>
    rw [next]
    have D : (X*sinePolynomial (n+1)).degree = ((n+2:ℕ) : WithBot ℕ) := by
      rw [degree_mul,degree_X,k.2]
      simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
      ring
    have lt : (sinePolynomial n).degree < (X*sinePolynomial (n+1)).degree := by
      rw [h.2,D]
      exact_mod_cast (show n < n+2 by omega)
    exact ⟨(monic_X.mul k.1).sub_of_left lt,(degree_sub_eq_left_of_degree_lt lt).trans D⟩

theorem phasePower_imag (u : Point) (hu : normSq u = 1) (n : ℕ) :
    (phasePower u (n+1)).2 = u.2 * aeval (2*u.1) (sinePolynomial n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [sinePolynomial,phasePower,MagicSquares.Witness.Rotation.gaussianMul]
  | one => simp [sinePolynomial,phasePower,MagicSquares.Witness.Rotation.gaussianMul]; ring
  | more n h k =>
    let w := phasePower u (n+1)
    have recurrence : (phasePower u (n+2+1)).2 =
        2*u.1*(phasePower u (n+1+1)).2 - (phasePower u (n+1)).2 := by
      change (gaussianMul u (gaussianMul u w)).2 = 2*u.1*(gaussianMul u w).2-w.2
      dsimp [MagicSquares.Witness.Rotation.gaussianMul]
      dsimp [normSq] at hu
      linear_combination -w.2*hu
    rw [recurrence,k,h,next]
    simp
    ring

/-- Distinct positive harmonic frequencies cannot give an additive hourglass
relation in one cyclic phase group. Arbitrary integer lower coefficients are allowed. -/
theorem distinct_frequency_obstruction (u : Point) (hu : normSq u = 1)
    (hx : u.1 ≠ 0) (hy : u.2 ≠ 0) {j k n : ℕ} (hj : j < n) (hk : k < n)
    (a b : ℤ) : (phasePower u (n+1)).2 ≠
      a*(phasePower u (j+1)).2 + b*(phasePower u (k+1)).2 := by
  intro h
  simp only [phasePower_imag u hu] at h
  let P := sinePolynomial n - (C a*sinePolynomial j + C b*sinePolynomial k)
  have deg (c : ℤ) (i : ℕ) (hi : i < n) : (C c*sinePolynomial i).degree < (sinePolynomial n).degree := by
    by_cases hz : c = 0
    · simp [hz,(sinePolynomial_monic_degree n).2]
    · rw [degree_mul,degree_C hz,(sinePolynomial_monic_degree i).2,(sinePolynomial_monic_degree n).2,zero_add]
      exact_mod_cast hi
  have M : P.Monic := (sinePolynomial_monic_degree n).1.sub_of_left
    (lt_of_le_of_lt (degree_add_le _ _) (max_lt (deg a j hj) (deg b k hk)))
  have E : aeval (2*u.1) P = 0 := by
    simp only [P,map_sub,map_add,map_mul,aeval_C]
    apply (mul_left_cancel₀ hy)
    linear_combination h
  exact (integral_trace_axis u hu ⟨P,M,E⟩).elim hx hy

#print axioms integral_four_axis
#print axioms integral_trace_axis
#print axioms distinct_frequency_obstruction

end MagicSquareCenter.Cyclic
