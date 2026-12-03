import MagicSquareResearch.EdgeJ01SecondDescent

/-! A rational Kummer point for the residual class represented by (21,21)
and its explicit lift on the minus-three twist. -/

namespace MagicSquares.Witness.EdgeSieve.EdgeJ01SecondDescent

open EdgeOtherJacobians

theorem anchor_coordinates :
    Cover c21 1925 (-8393) (161469/16) (80157/80) (-10395) (-334) ∧
    (21 : ℚ)*1925^2/8393^2 = 13125/11881 ∧
    ((-10395 : ℚ)*(-334)/120)*4620/8393^2 = 22545/11881 := by
  unfold Cover
  decide +kernel

theorem anchor_discriminant :
    (-115475475 : ℤ) = 22545^2-4*11881*13125 ∧
    -115475475 = (-3 : ℤ)*38491825 ∧
    ¬ IsSquare (-115475475 : ℚ) ∧ ¬ IsSquare ((-3 : ℚ)/(-115475475)) := by
  decide +kernel

private def f01 {K : Type*} [CommRing K] (x : K) : K := 3*x*(21-20*x^2)*(80-77*x^2)

private def A : ℤ := -2046063903003096726096360
private def B : ℤ := -19002696556808258347668496875
private def N : ℤ := 11719737294369529115091405375
private def k : ℤ := 71452448078310

theorem twist_norm_trace :
    N^2 = B^2-A*B*22545+A^2*(11881*13125) ∧
    2*B-A*22545-2*N = -3*k^2 ∧ k ≠ 0 := by
  decide +kernel

theorem anchor_remainder {K : Type*} [Field K] [CharZero K] (T : K)
    (e : T^2 = -22545*T-11881*13125) :
    (11881 : K)^6 * f01 (T/11881) = (A : K)*T+B := by
  have e3 : T^3 = ((22545 : K)^2-11881*13125)*T+22545*(11881*13125) := by
    linear_combination (T-22545)*e
  have e5 : T^5 =
      ((22545 : K)^4-3*22545^2*(11881*13125)+(11881*13125)^2)*T +
      (11881*13125)*(22545^3-2*22545*(11881*13125)) := by
    linear_combination (T^3-22545*T^2+((22545 : K)^2-11881*13125)*T+
      2*22545*(11881*13125)-22545^3)*e
  calc
    _ = 4620*(11881 : K)*T^5-9651*11881^3*T^3+5040*11881^5*T := by
      unfold f01
      ring
    _ = _ := by
      rw [e5,e3]
      norm_num [A,B]
      ring

/-- The ordinate polynomial modulo the anchor abscissa on V²=-3 f₀₁. -/
theorem twist_divisor {K : Type*} [Field K] [CharZero K] (T : K)
    (e : T^2 = -22545*T-11881*13125) :
    let V := (3*(k : K)/2+((-3*(A : K))/(3*(k : K)))*(T+22545/2))/11881^3
    V^2 = -3*f01 (T/11881) := by
  dsimp only
  have hN : (3*(N : K))^2 = (-3*(B : K))^2-(-3*(A : K))*(-3*(B : K))*22545+
      (-3*(A : K))^2*(11881*13125) := by
    norm_num [N,A,B]
  have hK : (3*(k : K))^2 = 2*(-3*(B : K))-(-3*(A : K))*22545+2*(3*(N : K)) := by
    norm_num [k,N,A,B]
  have hk : 3*(k : K) ≠ 0 := by norm_num [k]
  have h := quadratic_square_lift T 22545 (11881*13125) (-3*(A : K)) (-3*(B : K))
    (3*(N : K)) (3*(k : K)) e hN hK hk
  rw [div_pow,h]
  apply (div_eq_iff (by norm_num : ((11881 : K)^3)^2 ≠ 0)).mpr
  linear_combination 3*anchor_remainder T e

/-- Minus three is nonsquare in the quadratic algebra of the anchor.
The equations would give the square of a+ b√(-115475475). -/
theorem anchor_twist_nonsquare {a b : ℚ} :
    ¬ (a^2-115475475*b^2 = -3 ∧ 2*a*b = 0) := by
  rintro ⟨eq,h⟩
  rcases mul_eq_zero.mp h with h | h
  · have hh := (mul_eq_zero.mp h).resolve_left (by norm_num : (2 : ℚ) ≠ 0)
    apply anchor_discriminant.2.2.2
    apply (isSquare_iff_exists_sq _).mpr
    exact ⟨b,by rw [hh] at eq; norm_num at eq ⊢; linarith⟩
  · rw [h] at eq
    nlinarith [sq_nonneg a]

#print axioms anchor_coordinates
#print axioms anchor_discriminant
#print axioms twist_norm_trace
#print axioms anchor_remainder
#print axioms twist_divisor
#print axioms anchor_twist_nonsquare

end MagicSquares.Witness.EdgeSieve.EdgeJ01SecondDescent
