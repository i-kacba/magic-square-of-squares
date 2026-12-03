import MagicSquareResearch.EdgeOtherJacobians

/-! Quadratic divisors on the dual of the 12 quotient. -/

namespace MagicSquares.Witness.EdgeSieve.EdgeOtherJacobians

/-- In the algebra with T² + lT + r = 0, the trace and norm tests
construct a square root of aT+b. -/
theorem quadratic_square_lift {K : Type*} [Field K] [CharZero K]
    (T l r a b n k : K) (hT : T^2 = -l*T-r)
    (hN : n^2 = b^2-a*b*l+a^2*r) (hK : k^2 = 2*b-a*l+2*n) (hk : k ≠ 0) :
    (k/2+(a/k)*(T+l/2))^2 = a*T+b := by
  have ht : (T+l/2)^2 = l^2/4-r := by linear_combination hT
  have hc : k^4/4+a^2*(l^2/4-r) = (b-a*l/2)*k^2 := by
    linear_combination ((k^2-2*b+a*l+2*n)/4)*hK+hN
  calc
    _ = (k^4/4 + a^2*(T+l/2)^2 + a*(T+l/2)*k^2)/k^2 := by
      field_simp [hk]
      ring
    _ = a*T+b := by
      rw [ht]
      apply (div_eq_iff (pow_ne_zero _ hk)).mpr
      linear_combination hc

/-- The nonmonic dual is -6 X (21 X² + 1) (-17 X² - 77).
This computes h⁶ times its ordinate square at X=T/h modulo T²+lT+hm. -/
theorem quadratic_remainder {K : Type*} [Field K] [CharZero K]
    (T h l m : K) (hh : h ≠ 0) (e : T^2 = -l*T-h*m) :
    h^6*(-6*(T/h)*(21*(T/h)^2+1)*(-17*(T/h)^2-77)) =
      (2142*h*(l^4-3*l^2*(h*m)+(h*m)^2) + 9804*h^3*(l^2-h*m) + 462*h^5)*T +
      (2142*h*(h*m)*(l^3-2*l*(h*m)) + 9804*h^3*l*(h*m)) := by
  have e3 : T^3 = (l^2-h*m)*T+l*(h*m) := by
    linear_combination (T-l)*e
  have e5 : T^5 = (l^4-3*l^2*(h*m)+(h*m)^2)*T+(h*m)*(l^3-2*l*(h*m)) := by
    linear_combination (T^3-l*T^2+(l^2-h*m)*T+2*l*(h*m)-l^3)*e
  calc
    _ = 2142*h*T^5+9804*h^3*T^3+462*h^5*T := by
      field_simp [hh]
      ring
    _ = _ := by rw [e5,e3]; ring

theorem rational_quadratic_inputs :
    (2142*(3:ℤ)*((-48)^4-3*(-48)^2*(3*7)+(3*7)^2) +
      9804*3^3*((-48)^2-3*7)+462*3^5 = 33786408960) ∧
    (2142*(3:ℤ)*(3*7)*((-48)^3-2*(-48)*(3*7))+9804*3^3*(-48)*(3*7) = -14918722560) ∧
    (339655680 : ℤ)^2 = (-14918722560)^2-33786408960*(-14918722560)*(-48)+
      33786408960^2*(3*7) ∧
    (1261440 : ℤ)^2 = 2*(-14918722560)-33786408960*(-48)+2*(-339655680) ∧
    ¬ IsSquare ((-48 : ℚ)^2-4*3*7) := by
  decide +kernel

theorem dyadic_quadratic_inputs :
    (2142*((-20:ℤ)^4-3*(-20)^2*(-23)+(-23)^2)+9804*((-20)^2-(-23))+462 =
      407119872) ∧
    (2142*(-23:ℤ)*((-20)^3-2*(-20)*(-23))+9804*(-20)*(-23) = 443962560) ∧
    (443962560 : ℤ)^2-407119872*443962560*(-20)+407119872^2*(-23) =
      -149207396216832 ∧
    (222400 : ℤ)^2+149207396216832 = 2^25*4448201 ∧
    (222400 : ℤ) = 2^6*3475 ∧
    2*(443962560 : ℤ)-407119872*(-20)-2*222400 = 2^16*137785 ∧
    (137785 : ℤ)%8 = 1 := by
  decide +kernel

/-- Evaluate Z and Z²+A on a degree-two divisor with monic polynomial
Z²+sZ+r by taking norms at its two abscissae. -/
theorem quadratic_evaluation {K : Type*} [CommRing K] (x y a : K) :
    (x^2+a)*(y^2+a) = (a-x*y)^2+a*(-x-y)^2 := by
  ring

#print axioms quadratic_square_lift
#print axioms quadratic_remainder
#print axioms rational_quadratic_inputs
#print axioms dyadic_quadratic_inputs
#print axioms quadratic_evaluation

end MagicSquares.Witness.EdgeSieve.EdgeOtherJacobians
