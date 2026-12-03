import MagicSquareResearch.EdgeDescent
import MagicSquareResearch.CommonAbscissa

/-! The two prescribed abscissae and their independent full 2-descent tests. -/

namespace MagicSquareCoupled

open MagicSquareEdgeDescent

def A (u v : ℚ) := 1-u-v
def B (u v : ℚ) := 1-u+v
def C (u v : ℚ) := 1+u-v
def D (u v : ℚ) := 1+u+v
def corners (u : ℚ) := IsSquare (1-u) ∧ IsSquare (1+u)
def allEdges (u v : ℚ) := IsSquare (A u v) ∧ IsSquare (B u v) ∧
  IsSquare (C u v) ∧ IsSquare (D u v)

def abscissa (u v : ℚ) := ((1-u^2)/v)^2
def rhs (u x : ℚ) := (x-(1+u)^2)*(x-(1-u^2)^2)*(x-(1-u)^2)
def splitAt (u v : ℚ) := let x := abscissa u v
  IsSquare (x-(1+u)^2) ∧ IsSquare (x-(1-u^2)^2) ∧ IsSquare (x-(1-u)^2)
def edgeProduct (u v : ℚ) := A u v*B u v*C u v*D u v

private theorem scale_iff {x s : ℚ} (hs : s ≠ 0) : IsSquare (s^2*x) ↔ IsSquare x := by
  constructor
  · rintro ⟨z,e⟩
    refine ⟨z/s,?_⟩
    field_simp [hs]
    linear_combination e
  · rintro ⟨z,e⟩
    exact ⟨s*z,by rw [e]; ring⟩

theorem differences (u v : ℚ) (hv : v ≠ 0) :
    let x := abscissa u v
    x-(1+u)^2=((1+u)/v)^2*(A u v*B u v) ∧
    x-(1-u^2)^2=((1-u^2)/v)^2*(1-v^2) ∧
    x-(1-u)^2=((1-u)/v)^2*(C u v*D u v) := by
  dsimp [abscissa,A,B,C,D]
  constructor
  · field_simp [hv]; ring
  constructor
  · field_simp [hv]
  · field_simp [hv]; ring

private theorem mid_square {v : ℚ} (cv : corners v) : IsSquare (1-v^2) := by
  rw [show 1-v^2=(1-v)*(1+v) by ring]
  exact cv.1.mul cv.2

theorem split_iff {u v : ℚ} (hu : 0 < u) (hu' : u < 1) (hv : v ≠ 0)
    (cv : corners v) : splitAt u v ↔ IsSquare (A u v*B u v) ∧ IsSquare (C u v*D u v) := by
  obtain ⟨e1,e2,e3⟩ := differences u v hv
  have n : 1-u^2 ≠ 0 := by
    rw [show 1-u^2=(1-u)*(1+u) by ring]
    exact mul_ne_zero (by linarith) (by linarith)
  dsimp only [splitAt]
  rw [e1,e2,e3,scale_iff (div_ne_zero (by linarith : 1+u ≠ 0) hv),
    scale_iff (div_ne_zero n hv),scale_iff (div_ne_zero (by linarith : 1-u ≠ 0) hv)]
  simp [mid_square cv]

theorem coupled_iff {u v : ℚ} (hu : 0 < u) (hv : 0 < v) (sz : u+v < 1)
    (cu : corners u) (cv : corners v) : splitAt u v ∧ splitAt v u ↔ allEdges u v := by
  rw [split_iff hu (by linarith) hv.ne' cv,split_iff hv (by linarith) hu.ne' cu]
  have sa : A v u=A u v := by unfold A; ring
  have sb : B v u=C u v := by unfold B C; ring
  have sc : C v u=B u v := by unfold B C; ring
  have sd : D v u=D u v := by unfold D; ring
  rw [sa,sb,sc,sd]
  have lift := three_products_iff (A:=A u v) (B:=B u v) (C:=C u v) (D:=D u v)
    (by unfold A; linarith) (by unfold C; linarith) (by unfold A D; ring) (by unfold B C; ring)
    (by rw [show (A u v+B u v)/2=1-u by unfold A B; ring]; exact cu.1)
    (by rw [show (C u v+D u v)/2=1+u by unfold C D; ring]; exact cu.2)
    (by rw [show (A u v+C u v)/2=1-v by unfold A C; ring]; exact cv.1)
    (by rw [show (B u v+D u v)/2=1+v by unfold B D; ring]; exact cv.2)
  constructor
  · exact fun ⟨⟨p,q⟩,s,_⟩ => lift.mp ⟨p,q,s⟩
  · rintro ⟨a,b,c,d⟩
    exact ⟨⟨a.mul b,c.mul d⟩,a.mul c,b.mul d⟩

theorem ordinate_identity {u v w : ℚ} (hv : v ≠ 0) (hw : w^2=1-v^2) :
    rhs u (abscissa u v) = ((1-u^2)^2*w/v^3)^2 * edgeProduct u v := by
  obtain ⟨e1,e2,e3⟩ := differences u v hv
  unfold rhs edgeProduct
  rw [e1,e2,e3,← hw]
  ring

theorem same_ordinate_test {u v : ℚ} (hu : 0 < u) (hv : 0 < v) (sz : u+v < 1)
    (cv : corners v) : (∃ y : ℚ, y^2=rhs u (abscissa u v)) ↔ IsSquare (edgeProduct u v) := by
  obtain ⟨w,ew⟩ := (mid_square cv).exists_sq
  have nv : 0 < 1-v^2 := by nlinarith only [mul_pos (show 0 < 1-v by linarith) (show 0 < 1+v by linarith)]
  have nu : 0 < 1-u^2 := by nlinarith only [mul_pos (show 0 < 1-u by linarith) (show 0 < 1+u by linarith)]
  have nw : w ≠ 0 := by intro e; rw [e] at ew; linarith only [ew,nv]
  rw [ordinate_identity hv.ne' ew.symm, ← scale_iff (x:=edgeProduct u v) (s:=(1-u^2)^2*w/v^3)
    (div_ne_zero (mul_ne_zero (pow_ne_zero _ nu.ne') nw) (pow_ne_zero _ hv.ne'))]
  exact ⟨fun ⟨y,e⟩ => ⟨y,by simpa [pow_two] using e.symm⟩,fun ⟨y,e⟩ => ⟨y,by simpa [pow_two] using e.symm⟩⟩

#print axioms differences
#print axioms coupled_iff
#print axioms same_ordinate_test

end MagicSquareCoupled
