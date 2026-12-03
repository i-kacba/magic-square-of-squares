import MagicSquareResearch.ThreePrimeResidualSplit

/-! Exact conic elimination over the rationals. Unlike a generic quadratic
formula, the homogeneous discriminant identity also covers a linear
specialization. -/
namespace ThreePrimeResidual.MagicNumbers

def cheb3 (w : ℚ) := 4*w^3-3*w
def cheb4 (w : ℚ) := 8*w^4-8*w^2+1

def cffLikePoly (w : ℚ) := 16*w^6-16*w^4-4*w^2+5
def effLikePoly (w : ℚ) := 256*w^8-496*w^6+296*w^4-55*w^2+3
def cross6 (w : ℚ) := 64*w^6-192*w^5-112*w^4+336*w^3+8*w^2-144*w+41
def cross8 (w : ℚ) := 64*w^8+192*w^7-112*w^6-336*w^5+104*w^4+192*w^3-55*w^2-36*w+12

def bracket (x y : ℚ) :=
  (1+x)*(1+y)*(2-x-y)^2 + (2*(1-x^2)-1+y)*(2*(1-y^2)-1+x)

theorem bracket_comm (x y : ℚ) : bracket x y = bracket y x := by unfold bracket; ring
theorem cheb3_neg (w : ℚ) : cheb3 (-w) = -cheb3 w := by unfold cheb3; ring
theorem cheb4_neg (w : ℚ) : cheb4 (-w) = cheb4 w := by unfold cheb4; ring

theorem like_cff_factor (w : ℚ) :
    4*(cheb3 w)^2-(1-(cheb4 w)^2) = 4*w^2*cffLikePoly w := by
  unfold cheb3 cheb4 cffLikePoly
  ring

theorem like_eff_factor (w : ℚ) :
    4*(cheb4 w)^2-(1-(cheb3 w)^2) = effLikePoly w := by
  unfold cheb3 cheb4 effLikePoly
  ring

theorem crossed_sextic_factor (w : ℚ) :
    bracket (cheb3 w) (-cheb4 w) = 2*w^2*(1-2*w^2)^2*(1-cheb3 w)*cross6 w := by
  unfold bracket cheb3 cheb4 cross6
  ring

theorem crossed_octic_factor (w : ℚ) :
    bracket (cheb3 w) (cheb4 w) = 8*w^2*(1-w^2)*(1-cheb3 w)*cross8 w := by
  unfold bracket cheb3 cheb4 cross8
  ring

private theorem discr_of_quad {a b c u v : ℚ} (u0 : u≠0)
    (h : a*v^2+b*u*v+c*u^2=0) : ∃ t : ℚ, t^2=b^2-4*a*c := by
  refine ⟨(2*a*v+b*u)/u,?_⟩
  rw [div_pow]
  apply (div_eq_iff (pow_ne_zero _ u0)).mpr
  linear_combination 4*a*h

theorem like_quotient_square {x y u v s : ℚ} (u0 : u≠0) (s0 : s≠0)
    (hs : s^2=(1-x^2)*(1-y^2))
    (corners : u^2+v^2+2*x*u*v=1-x^2)
    (edges : 2*(1+y)*u^2+2*(1-y)*v^2=1-y^2) :
    ∃ t : ℚ, t^2=4*x^2-(1-y^2) := by
  let M := 1-x^2
  let K := 1-y^2
  let A := K-2*M*(1-y)
  let B := 2*K*x
  let C := K-2*M*(1+y)
  have he : A*v^2+B*u*v+C*u^2=0 := by
    dsimp [A,B,C,K,M]
    linear_combination (1-y^2)*corners-(1-x^2)*edges
  obtain ⟨t,ht⟩ := discr_of_quad u0 he
  refine ⟨t/(2*s),?_⟩
  have E : B^2-4*A*C=4*(M*K)*(4*x^2-K) := by dsimp [A,B,C,K,M]; ring
  rw [div_pow,ht,E]
  change 4*(M*K)*(4*x^2-K)/(2*s)^2=4*x^2-K
  have hs' : s^2=M*K := hs
  rw [←hs']
  field_simp [s0]
  <;> ring

theorem crossed_bracket_square {x y u v d s : ℚ} (u0 : u≠0) (s0 : s≠0)
    (hd : d^2=1) (hs : s^2=(1+x)*(1+y))
    (p : 2*(1+x)*u^2-2*d*(1+x)*u*v+v^2=1-x^2)
    (q : u^2+2*d*(1+y)*u*v+2*(1+y)*v^2=1-y^2) :
    ∃ t : ℚ, t^2=bracket x y := by
  let M := 1-x^2
  let K := 1-y^2
  let A := K-2*M*(1+y)
  let B := -2*d*(K*(1+x)+M*(1+y))
  let C := 2*K*(1+x)-M
  have he : A*v^2+B*u*v+C*u^2=0 := by
    dsimp [A,B,C,K,M]
    linear_combination (1-y^2)*p-(1-x^2)*q
  obtain ⟨t,ht⟩ := discr_of_quad u0 he
  refine ⟨t/(2*s),?_⟩
  have E : B^2-4*A*C=4*((1+x)*(1+y))*bracket x y := by
    dsimp [A,B,C,K,M,bracket]
    linear_combination (4*((1-y^2)*(1+x)+(1-x^2)*(1+y))^2)*hd
  rw [div_pow,ht,E,←hs]
  field_simp [s0]
  <;> ring

#print axioms like_quotient_square
#print axioms crossed_bracket_square
#print axioms crossed_sextic_factor
#print axioms crossed_octic_factor
end ThreePrimeResidual.MagicNumbers

