import MagicSquareResearch.EdgeKummer

/-! A rational pair of unit-circle points parametrizes simultaneous vanishing
of the two edge Kummer classes. -/

namespace MagicSquareCirclePair
open MagicSquareCoupled

def Realization (u v : ℚ) : Prop := ∃ x y z w : ℚ,
    x^2+y^2=1 ∧ z^2+w^2=1 ∧ u=x*z ∧ v=y*w

private theorem product_forms {x y z w : ℚ} (e1 : x^2+y^2=1) (e2 : z^2+w^2=1) :
    let u := x*z
    let v := y*w
    A u v*B u v=(x-z)^2 ∧ C u v*D u v=(x+z)^2 ∧
    A u v*C u v=(y-w)^2 ∧ B u v*D u v=(y+w)^2 := by
  have t : (y*w)^2=(1-x^2)*(1-z^2) := by
    rw [mul_pow,show y^2=1-x^2 by linarith only [e1],show w^2=1-z^2 by linarith only [e2]]
  have s : (x*z)^2=(1-y^2)*(1-w^2) := by
    rw [mul_pow,show x^2=1-y^2 by linarith only [e1],show z^2=1-w^2 by linarith only [e2]]
  dsimp [A,B,C,D]
  exact ⟨by linear_combination -t,by linear_combination -t,by linear_combination -s,by linear_combination -s⟩

private theorem halves {u v l r h j : ℚ} (el : l^2=A u v*B u v) (er : r^2=C u v*D u v)
    (eh : h^2=A u v*C u v) (ej : j^2=B u v*D u v) (sgn : l*r=h*j) :
    Realization u v := by
  refine ⟨(r+l)/2,(j-h)/2,(r-l)/2,(j+h)/2,?_,?_,?_,?_⟩
  all_goals unfold A B C D at *
  · linear_combination (er+el+ej+eh+2*sgn)/4
  · linear_combination (er+el+ej+eh-2*sgn)/4
  · linear_combination (el-er)/4
  · linear_combination (eh-ej)/4

theorem three_products_iff_circles {u v : ℚ} (hu : 0 < u) (hv : 0 < v) (sz : u+v < 1) :
    (IsSquare (A u v*B u v) ∧ IsSquare (C u v*D u v) ∧ IsSquare (A u v*C u v)) ↔
      Realization u v := by
  constructor
  · rintro ⟨sl,sr,sh⟩
    obtain ⟨l,el⟩ := sl.exists_sq
    obtain ⟨r,er⟩ := sr.exists_sq
    obtain ⟨h,eh⟩ := sh.exists_sq
    have hh : h ≠ 0 := by
      have ap : 0 < A u v := by unfold A; linarith
      have cp : 0 < C u v := by unfold C; linarith
      intro ez
      have := mul_pos ap cp
      rw [eh,ez] at this
      norm_num at this
    apply halves el.symm er.symm eh.symm (j:=l*r/h)
    · rw [div_pow,mul_pow,← el,← er,← eh]
      apply (div_eq_iff (show A u v*C u v ≠ 0 by rw [eh]; exact pow_ne_zero _ hh)).mpr
      ring
    · field_simp
  · rintro ⟨x,y,z,w,e1,e2,rfl,rfl⟩
    obtain ⟨a,b,c,_⟩ := product_forms e1 e2
    exact ⟨⟨x-z,by simpa [pow_two] using a⟩,⟨x+z,by simpa [pow_two] using b⟩,
      ⟨y-w,by simpa [pow_two] using c⟩⟩

theorem circles_iff_edges {u v : ℚ} (hu : 0 < u) (hv : 0 < v) (sz : u+v < 1)
    (cu : corners u) (cv : corners v) : Realization u v ↔ allEdges u v := by
  rw [← three_products_iff_circles hu hv sz]
  apply MagicSquareEdgeDescent.three_products_iff
  · unfold A; linarith
  · unfold C; linarith
  · unfold A D; ring
  · unfold B C; ring
  · rw [show (A u v+B u v)/2=1-u by unfold A B; ring]; exact cu.1
  · rw [show (C u v+D u v)/2=1+u by unfold C D; ring]; exact cu.2
  · rw [show (A u v+C u v)/2=1-v by unfold A C; ring]; exact cv.1
  · rw [show (B u v+D u v)/2=1+v by unfold B D; ring]; exact cv.2

theorem box_realizes {u v : ℚ} (box : MagicSquareCorner.Box u v) : Realization u v := by
  have ea : IsSquare (A u v) := by simpa [A,sub_eq_add_neg] using (box (-1) (-1) (by decide) (by decide) (by decide) (by decide)).2
  have eb : IsSquare (B u v) := by simpa [B,sub_eq_add_neg] using (box (-1) 1 (by decide) (by decide) (by decide) (by decide)).2
  have ec : IsSquare (C u v) := by simpa [C,sub_eq_add_neg] using (box 1 (-1) (by decide) (by decide) (by decide) (by decide)).2
  have ed : IsSquare (D u v) := by simpa [D] using (box 1 1 (by decide) (by decide) (by decide) (by decide)).2
  obtain ⟨a,ha⟩ := ea.exists_sq
  obtain ⟨b,hb⟩ := eb.exists_sq
  obtain ⟨c,hc⟩ := ec.exists_sq
  obtain ⟨d,hd⟩ := ed.exists_sq
  apply halves (l:=a*b) (r:=c*d) (h:=a*c) (j:=b*d)
  all_goals first | rw [mul_pow,ha,hb] | rw [mul_pow,hc,hd] | rw [mul_pow,ha,hc] | rw [mul_pow,hb,hd] | ring

#print axioms box_realizes

#print axioms three_products_iff_circles
#print axioms circles_iff_edges

end MagicSquareCirclePair
