
import MagicSquareResearch.WitnessFiveRoot

/-! Quadrics in signed root coordinates and their secant restrictions. -/

namespace MagicSquares.Witness.RootSecants

abbrev Root := Fin 9 → ℚ

def forms (z : Root) : Fin 6 → ℚ :=
  ![z 1+z 0+z 2-3*z 4, z 3+z 0-z 2-z 4, z 5-z 0+z 2-z 4,
    z 6+z 2-2*z 4, z 7-z 0-z 2+z 4, z 8+z 0-2*z 4]

def quad (z : Root) : Fin 6 → ℚ := forms fun j => (z j)^2

def polar (p q : Root) : Fin 6 → ℚ := forms fun j => p j*q j

def span4 (p q r s : Root) (a b c d : ℚ) : Root :=
  fun i => a*p i+b*q i+c*r i+d*s i

theorem restrict_quadric (p q r s : Root) (a b c d : ℚ) (i : Fin 6) :
    quad (span4 p q r s a b c d) i =
      a^2*quad p i+b^2*quad q i+c^2*quad r i+d^2*quad s i+
       2*(a*b*polar p q i+a*c*polar p r i+a*d*polar p s i+
          b*c*polar q r i+b*d*polar q s i+c*d*polar r s i) := by
  fin_cases i <;> simp [quad,forms,polar,span4] <;> ring

theorem only_products (p q r s : Root) (a b c d : ℚ) (i : Fin 6)
    (hp : quad p i=0) (hq : quad q i=0) (hr : quad r i=0) (hs : quad s i=0) :
    quad (span4 p q r s a b c d) i=0 ↔
      a*b*polar p q i+a*c*polar p r i+a*d*polar p s i+
      b*c*polar q r i+b*d*polar q s i+c*d*polar r s i=0 := by
  rw [restrict_quadric,hp,hq,hr,hs]
  simp

/-- Product coordinates of a full-support plane point can be recovered
projectively over Q without taking a square root. -/
theorem recover_three (a b c : ℚ) (ha : a≠0) (hb : b≠0) (hc : c≠0) :
    let k := a*b*c
    k≠0 ∧
    (a*b)*(a*c)=k*a ∧ (a*b)*(b*c)=k*b ∧ (a*c)*(b*c)=k*c := by
  dsimp only
  exact ⟨mul_ne_zero (mul_ne_zero ha hb) hc, by ring, by ring, by ring⟩

theorem products_necessary (a b c d : ℚ) :
    (a*b)*(c*d)=(a*c)*(b*d) ∧ (a*b)*(c*d)=(a*d)*(b*c) := by
  constructor <;> ring

theorem recover_four (a b c d e f : ℚ)
    (ha : a≠0) (hb : b≠0) (hd : d≠0)
    (h₁ : a*f=b*e) (h₂ : a*f=c*d) :
    let k := a*b*d
    k≠0 ∧
    (a*b)*(a*d)=k*a ∧ (a*b)*(b*d)=k*b ∧ (a*b)*(b*e)=k*c ∧
    (a*d)*(b*d)=k*d ∧ (a*d)*(b*e)=k*e ∧ (b*d)*(b*e)=k*f := by
  dsimp only
  refine ⟨mul_ne_zero (mul_ne_zero ha hb) hd, by ring, by ring, ?_, by ring, by ring, ?_⟩
  · linear_combination a*b*(h₂-h₁)
  · linear_combination -b*d*h₁

def axisA (e l h : ℚ) : Root := ![h,l,e,l,e,h,e,h,l]
def axisB (e l h : ℚ) : Root := ![e,l,h,h,e,l,l,h,e]

theorem axisA_quad (e l h : ℚ) (rel : l^2+h^2=2*e^2) (i : Fin 6) :
    quad (axisA e l h) i=0 := by
  fin_cases i <;> simp [quad,forms,axisA] <;> linarith only [rel]

theorem axisB_quad (e l h : ℚ) (rel : l^2+h^2=2*e^2) (i : Fin 6) :
    quad (axisB e l h) i=0 := by
  fin_cases i <;> simp [quad,forms,axisB] <;> linarith only [rel]

def switch (r : Root) : Root := fun i => if i=0 ∨ i=1 then -r i else r i

private def p : Root := axisA 25 17 31
private def q : Root := axisB 65 47 79
private def rectangle (a b c d : ℚ) := span4 p (switch p) q (switch q) a b c d

theorem rectangle_independent (a b c d : ℚ) (h : ∀ i, rectangle a b c d i=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have h₄ := h 4
  change a*31+b*(-31)+c*65+d*(-65)=0 at h₀
  change a*17+b*(-17)+c*47+d*(-47)=0 at h₁
  change a*25+b*25+c*79+d*79=0 at h₂
  change a*25+b*25+c*65+d*65=0 at h₄
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- One unswitched quadric forces one of the source coefficients to
cancel. It leaves equal entries in the unswitched complement. -/
theorem rectangle_collision (a b c d : ℚ) (h : quad (rectangle a b c d) 3=0) :
    rectangle a b c d 2=rectangle a b c d 3 ∨
    rectangle a b c d 2=rectangle a b c d 4 := by
  have hh : quad (rectangle a b c d) 3=(-200)*(a+b)*(c+d) := by
    change (a*25+b*25+c*47+d*47)^2+(a*25+b*25+c*79+d*79)^2-
      2*(a*25+b*25+c*65+d*65)^2=(-200)*(a+b)*(c+d)
    ring
  rw [hh] at h
  have hzero : (a+b)*(c+d)=0 := by linear_combination (-1/200 : ℚ)*h
  rcases mul_eq_zero.mp hzero with ha | hb
  · left
    change a*25+b*25+c*79+d*79=a*17+b*17+c*79+d*79
    linear_combination 8*ha
  · right
    change a*25+b*25+c*79+d*79=a*25+b*25+c*65+d*65
    linear_combination 14*hb

theorem full_support_rectangle :
    ∀ i, quad (rectangle (3055/352) (-3055/352) (-1105/352) (1457/352)) i=0 := by
  decide +kernel

theorem new_conic_root :
    ∀ i, (64/5:ℚ)*axisA 25 17 31 i-9*axisA 65 47 79 i+
      (18/5:ℚ)*axisA 145 119 167 i = axisA 257 223 287 i := by
  decide +kernel


def squareGrid (z : Root) : Fin 3 → Fin 3 → ℚ :=
  ![![(z 0)^2, (z 1)^2, (z 2)^2],
    ![(z 3)^2, (z 4)^2, (z 5)^2],
    ![(z 6)^2, (z 7)^2, (z 8)^2]]

theorem lines_iff (z : Root) :
    FiveRoot.Lines (squareGrid z) (3*(z 4)^2) ↔ ∀ i, quad z i=0 := by
  constructor
  · intro ⟨rows, cols, diag, anti⟩ i
    have r₀ := rows 0
    have r₁ := rows 1
    have r₂ := rows 2
    have c₀ := cols 0
    rw [Fin.sum_univ_three] at r₀ r₁ r₂ c₀
    change (z 0)^2+(z 1)^2+(z 2)^2=3*(z 4)^2 at r₀
    change (z 3)^2+(z 4)^2+(z 5)^2=3*(z 4)^2 at r₁
    change (z 6)^2+(z 7)^2+(z 8)^2=3*(z 4)^2 at r₂
    change (z 0)^2+(z 3)^2+(z 6)^2=3*(z 4)^2 at c₀
    change (z 0)^2+(z 4)^2+(z 8)^2=3*(z 4)^2 at diag
    change (z 2)^2+(z 4)^2+(z 6)^2=3*(z 4)^2 at anti
    fin_cases i <;> simp [quad, forms] <;> linarith only [r₀,r₁,r₂,c₀,diag,anti]
  · intro h
    have h₀ := h 0
    have h₁ := h 1
    have h₂ := h 2
    have h₃ := h 3
    have h₄ := h 4
    have h₅ := h 5
    change (z 1)^2+(z 0)^2+(z 2)^2-3*(z 4)^2=0 at h₀
    change (z 3)^2+(z 0)^2-(z 2)^2-(z 4)^2=0 at h₁
    change (z 5)^2-(z 0)^2+(z 2)^2-(z 4)^2=0 at h₂
    change (z 6)^2+(z 2)^2-2*(z 4)^2=0 at h₃
    change (z 7)^2-(z 0)^2-(z 2)^2+(z 4)^2=0 at h₄
    change (z 8)^2+(z 0)^2-2*(z 4)^2=0 at h₅
    have grid_eq : squareGrid z = FiveRoot.grid ((z 4)^2) ((z 0)^2) ((z 2)^2) := by
      funext i j
      fin_cases i <;> fin_cases j <;> simp [squareGrid, FiveRoot.grid] <;>
        linarith only [h₀,h₁,h₂,h₃,h₄,h₅]
    rw [grid_eq]
    exact FiveRoot.completed_lines _ _ _


/-- A linear combination of the magic equations whose weight vanishes on J
can detect a mixed term on the complementary block of a sign rectangle. -/
theorem weighted_block_obstruction (J : Fin 9 → Bool) (w r u v : Root)
    (a b : ℚ) (hw : ∀ i, J i = true → w i = 0)
    (hr : ∀ i, J i = false → r i = a*u i+b*v i)
    (hR : ∑ i, w i*(r i)^2 = 0)
    (hU : ∑ i, w i*(u i)^2 = 0)
    (hV : ∑ i, w i*(v i)^2 = 0)
    (hUV : (∑ i, w i*u i*v i) ≠ 0) : a = 0 ∨ b = 0 := by
  have h : (∑ i, w i*(r i)^2) =
      a^2*(∑ i, w i*(u i)^2)+b^2*(∑ i, w i*(v i)^2)+2*a*b*(∑ i, w i*u i*v i) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases hi : J i with
    | false => rw [hr i hi]; ring
    | true => rw [hw i hi]; ring
  rw [hR, hU, hV] at h
  have hab : (a*b)*(∑ i, w i*u i*v i)=0 := by
    linear_combination -(1/2 : ℚ)*h
  exact mul_eq_zero.mp ((mul_eq_zero.mp hab).resolve_right hUV)

theorem new_conic_lines : FiveRoot.Lines (squareGrid (axisA 257 223 287)) (3*257^2) := by
  apply (lines_iff (axisA 257 223 287)).mpr
  apply axisA_quad
  norm_num

#print axioms weighted_block_obstruction
#print axioms new_conic_lines
#print axioms lines_iff
#print axioms restrict_quadric
#print axioms only_products
#print axioms recover_three
#print axioms products_necessary
#print axioms recover_four
#print axioms axisA_quad
#print axioms axisB_quad
#print axioms rectangle_independent
#print axioms rectangle_collision
#print axioms full_support_rectangle
#print axioms new_conic_root

end MagicSquares.Witness.RootSecants
