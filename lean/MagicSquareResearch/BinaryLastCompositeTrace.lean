import MagicSquareResearch.ThreePrimeBinaryComparison

/-! The line through the two conjugate points gives an affine rational point. -/
namespace ThreePrimeResidual.Physical.Binary.Last.Composite

/-- Rational input for the curve with parameter 1. -/
def RationalOne : Prop := ∀ x y : ℚ, y^2=x^3+(x+1)^2 → x=0

/-- Rational input for the quadratic twist with parameter −5. -/
def RationalMinusFive : Prop := ∀ x y : ℚ, y^2=x^3-5*(x-5)^2 → False

/-- There are no nonreal Gaussian-rational points of the indicated
absolute abscissa on either curve, given its rational affine points. -/
theorem trace_obstruction (one : RationalOne) (five : RationalMinusFive)
    {d a b c e : ℚ} (D : d=1 ∨ d= -5) (b0 : b≠0)
    (N : a^2+b^2=d^2)
    (re : c^2-e^2=a^3-3*a*b^2+d*((a+d)^2-b^2))
    (im : 2*c*e=b*(3*a^2-b^2+2*d*(a+d))) : False := by
  let m := e/b
  have mb : m*b=e := div_mul_cancel₀ e b0
  have im' : 2*c*m=3*a^2-b^2+2*d*(a+d) := by
    apply mul_right_cancel₀ b0
    linear_combination im+2*c*mb
  have re' : c^2-(m*b)^2=a^3-3*a*b^2+d*((a+d)^2-b^2) := by rwa [mb]
  let x := m^2-d-2*a
  let k := c-m*a
  have line (t : ℚ) :
      (m*t+k)^2-(t^3+d*(t+d)^2)= -(t-x)*((t-a)^2+b^2) := by
    dsimp only [x,k]
    linear_combination re'+(t-a)*im'
  have point : (m*x+k)^2=x^3+d*(x+d)^2 := by
    have H := line x
    simpa using sub_eq_zero.mp (by simpa only [sub_self,neg_zero,zero_mul] using H)
  rcases D with rfl|rfl
  · have x0 : x=0 := one x (m*x+k) (by simpa using point)
    have K : k^2=1 := by simpa [x0] using point
    have M : m^2=1+2*a := by dsimp only [x] at x0; linarith only [x0]
    have mk : 2*m*k=1 := by
      have H := line 1
      norm_num [x0] at H
      norm_num at N
      nlinarith only [H,N,M,K]
    have m4 : m^2=1/4 := calc
      m^2=m^2*k^2 := by rw [K,mul_one]
      _=(2*m*k)^2/4 := by ring
      _=1/4 := by rw [mk]; norm_num
    have A : a= -3/8 := by linarith only [M,m4]
    have B : (8*b)^2=55 := by rw [A] at N; norm_num at N; nlinarith only [N]
    have bad : IsSquare (55:ℚ) := (isSquare_iff_exists_sq _).mpr ⟨8*b,B.symm⟩
    norm_num at bad
  · exact five x (m*x+k) (by linear_combination point)

#print axioms trace_obstruction
end ThreePrimeResidual.Physical.Binary.Last.Composite
