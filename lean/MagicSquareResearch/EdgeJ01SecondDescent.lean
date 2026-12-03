import MagicSquareResearch.EdgeOtherJacobiansFullTwo
import MagicSquareResearch.EdgeOtherJacobiansDisks

/-! Explicit higher-descent models for the three residual classes on J₀₁. -/

namespace MagicSquares.Witness.EdgeSieve.EdgeJ01SecondDescent

/-- The classes in ℚ × ℚ(√105) × ℚ(√385), with coordinates
`(c, a+b√105, d)`. -/
structure Representative where
  c : ℚ
  a : ℚ
  b : ℚ
  d : ℚ

def c70 : Representative := ⟨70,35/2,1/2,22⟩

def c21 : Representative := ⟨21,483/2,-47/2,1⟩

def c30 : Representative := ⟨30,15/2,1/2,22⟩

theorem norm_projections :
    c70.a^2-105*c70.b^2 = c70.c*2^2 ∧
    c21.a^2-105*c21.b^2 = c21.c*4^2 ∧
    c30.a^2-105*c30.b^2 = c30.c*1^2 := by
  decide +kernel

/-- Multiplication of signed squareclass representatives by known classes
changes (2,30), (-5,-5), (-10,-6) into the three diagonal pairs. -/
theorem coset_representatives :
    (2 : ℚ)*(-385)*1155*(-105) = 70*(1155 : ℚ)^2 ∧
    (30 : ℚ)*(-5)*(-105) = 70*15^2 ∧
    (-5 : ℚ)*(-105) = 21*5^2 ∧
    (-10 : ℚ)*(-385)*1155 = 30*(385 : ℚ)^2 ∧
    (-6 : ℚ)*(-5) = 30 := by
  decide +kernel

private def qm (D : ℚ) (x y : ℚ × ℚ) : ℚ × ℚ :=
  (x.1*y.1+D*x.2*y.2,x.1*y.2+x.2*y.1)

theorem simplified_quadratic_coordinates :
    qm 105 ((152075 : ℚ)/2,14841/2) (qm 105 (41,-4) (41,-4)) = (35/2,1/2) ∧
    qm 105 ((4683 : ℚ)/2,457/2) (qm 105 (41,-4) (41,-4)) = (483/2,-47/2) ∧
    qm 385 (22,0) (qm 385 (66,37/11) (66,37/11)) = (191662,9768) := by
  decide +kernel

private def const (r : Representative) (y z : ℚ) : ℚ :=
  r.a*(y^2+105*z^2)+210*r.b*y*z

private def lin (r : Representative) (y z : ℚ) : ℚ :=
  r.b*(y^2+105*z^2)+2*r.a*y*z

/-- The constant and linear coefficients of the two evaluations of the
degree-two polynomial with leading coefficient (H/4620)². -/
def Evaluations (r : Representative) (x H y z m n w : ℚ) : Prop :=
  21*H^2/20+r.c*x^2 = const r y z ∧
  462*w = lin r y z ∧
  80*H^2/77+r.c*x^2 = r.d*(m^2+385*n^2) ∧ 240*w = 2*r.d*m*n

def Cover (r : Representative) (x H y z m n : ℚ) : Prop :=
  21*H^2+20*r.c*x^2 = 20*const r y z ∧
  80*H^2+77*r.c*x^2 = 77*r.d*(m^2+385*n^2) ∧
  20*lin r y z = 77*r.d*m*n

theorem evaluation_coefficients (H w u : ℚ) :
    (H/4620)^2*(462^2*105)+u = 21*H^2/20+u ∧
    (H/4620)^2*(240^2*385)+u = 80*H^2/77+u ∧
    qm 105 (w,u) (w,u) = (w^2+105*u^2,2*w*u) := by
  constructor
  · ring
  · constructor
    · ring
    · unfold qm
      congr 1 <;> ring

theorem eliminable_linear_coefficient {r : Representative} {x H y z m n : ℚ} :
    (∃ w, Evaluations r x H y z m n w) ↔ Cover r x H y z m n := by
  constructor
  · rintro ⟨w,h₀,h₁,h₂,h₃⟩
    refine ⟨?_,?_,?_⟩
    · linear_combination 20*h₀
    · linear_combination 77*h₂
    · linear_combination -20*h₁+(77/2 : ℚ)*h₃
  · rintro ⟨h₀,h₁,h₂⟩
    refine ⟨r.d*m*n/120,?_,?_,?_,?_⟩
    · linear_combination h₀/20
    · linear_combination -h₂/20
    · linear_combination h₁/77
    · ring

theorem norm_forms70 {x H y z m n : ℚ} (h : Cover c70 x H y z m n) :
    847*(m*n)=5*((y+35*z)^2-70*(4*z)^2) ∧
    (x-11*n)*(x+11*n)=(11/35 : ℚ)*(m^2-70*(2*H/77)^2) := by
  rcases h with ⟨_,h₂,h₃⟩
  norm_num [c70,lin] at h₂ h₃
  constructor
  · linear_combination -h₃/2
  · linear_combination h₂/5390

theorem good_prime_factor_inputs :
    (5390 : ℕ) = 2*5*7^2*11 ∧ (1694 : ℕ) = 2*7*11^2 ∧
    (847 : ℕ) = 7*11^2 ∧ 200*40-3*2695 = (-85 : ℤ) := by
  decide +kernel

#print axioms norm_projections
#print axioms coset_representatives
#print axioms simplified_quadratic_coordinates
#print axioms evaluation_coefficients
#print axioms eliminable_linear_coefficient
#print axioms norm_forms70
#print axioms good_prime_factor_inputs

end MagicSquares.Witness.EdgeSieve.EdgeJ01SecondDescent
