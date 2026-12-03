import MagicSquareResearch.PrimePower

/-! A common rotation of the four opposite-pair circle points can be tested
using two linear equations. The order and signs of the offsets are fixed
for each test. -/

namespace MagicSquareCenter

namespace Rotation

abbrev Point := ℚ × ℚ

def normSq (u : Point) : ℚ := u.1^2 + u.2^2

def project (v u : Point) : ℚ := v.1*u.1 + v.2*u.2

def cross (u v : Point) : ℚ := u.1*v.2-u.2*v.1

def sumError (u v w : Point) : Point := (u.1+v.1-w.1,u.2+v.2-w.2)
def diffError (u v z : Point) : Point := (u.1-v.1-z.1,u.2-v.2-z.2)

def PreservesLayout (q u v w z : Point) : Prop :=
  project q u + project q v = project q w ∧
  project q u - project q v = project q z

private theorem orthogonal_iff (q u v w z : Point) :
    PreservesLayout q u v w z ↔
      project q (sumError u v w) = 0 ∧ project q (diffError u v z) = 0 := by
  simp only [PreservesLayout,project,sumError,diffError]
  constructor <;> rintro ⟨h,k⟩ <;> constructor
  · linear_combination h
  · linear_combination k
  · linear_combination h
  · linear_combination k

private theorem common_normal {q A B : Point} (hq : q ≠ (0,0))
    (hA : project q A = 0) (hB : project q B = 0) : cross A B = 0 := by
  dsimp [project] at hA hB
  have hx : q.1 * cross A B = 0 := by unfold cross; linear_combination B.2*hA - A.2*hB
  have hy : q.2 * cross A B = 0 := by unfold cross; linear_combination A.1*hB - B.1*hA
  rcases mul_eq_zero.mp hx with x | h
  · rcases mul_eq_zero.mp hy with y | h
    · exact (hq (Prod.ext x y)).elim
    · exact h
  · exact h

/-- At least one of the two error vectors is nonzero for a positive common
squared radius. This is the parallelogram identity. -/
theorem errors_nonzero {u v w z : Point} {M : ℚ}
    (hM : 0 < M) (hu : normSq u = M) (hv : normSq v = M)
    (hw : normSq w = M) (hz : normSq z = M) :
    sumError u v w ≠ (0,0) ∨ diffError u v z ≠ (0,0) := by
  by_contra! h
  obtain ⟨h,k⟩ := h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  have k1 := congrArg Prod.fst k
  have k2 := congrArg Prod.snd k
  simp only [sumError,diffError] at h1 h2 k1 k2
  simp only [normSq] at hu hv hw hz
  rw [show w.1=u.1+v.1 by linarith, show w.2=u.2+v.2 by linarith] at hw
  rw [show z.1=u.1-v.1 by linarith, show z.2=u.2-v.2 by linarith] at hz
  linarith [show 2*M=0 by linear_combination hw+hz-2*hu-2*hv]

theorem unique_projection {u v w z q r : Point} {M : ℚ}
    (hM : 0 < M) (hu : normSq u = M) (hv : normSq v = M)
    (hw : normSq w = M) (hz : normSq z = M)
    (hq : PreservesLayout q u v w z) (hr : PreservesLayout r u v w z) :
    cross q r = 0 := by
  obtain ⟨hs,hd⟩ := (orthogonal_iff _ _ _ _ _).mp hq
  obtain ⟨ks,kd⟩ := (orthogonal_iff _ _ _ _ _).mp hr
  rcases errors_nonzero hM hu hv hw hz with h | h
  · apply common_normal h <;> simpa [project,mul_comm] using (by first | exact hs | exact ks)
  · apply common_normal h <;> simpa [project,mul_comm] using (by first | exact hd | exact kd)

private def perpendicular (u : Point) : Point := (-u.2,u.1)

private theorem perp_nonzero {u : Point} (h : u ≠ (0,0)) : perpendicular u ≠ (0,0) := by
  intro eq
  have x := congrArg Prod.fst eq
  have y := congrArg Prod.snd eq
  exact h (Prod.ext (by simpa [perpendicular] using y) (by simpa [perpendicular] using x))

/-- Determinant zero is necessary and sufficient for some nonzero rational
projection. The separate square and unit-length requirements are untouched. -/
theorem exists_projection_iff (u v w z : Point) :
    (∃ q : Point, q ≠ (0,0) ∧ PreservesLayout q u v w z) ↔
      cross (sumError u v w) (diffError u v z) = 0 := by
  constructor
  · rintro ⟨q,hq,hl⟩
    obtain ⟨hs,hd⟩ := (orthogonal_iff _ _ _ _ _).mp hl
    exact common_normal hq hs hd
  · intro hc
    let A := sumError u v w
    let B := diffError u v z
    change cross A B = 0 at hc
    by_cases h : A = (0,0)
    · by_cases k : B = (0,0)
      · refine ⟨(1,0),by decide,(orthogonal_iff _ _ _ _ _).mpr ?_⟩
        change project _ A = 0 ∧ project _ B = 0
        rw [h,k]; norm_num [project]
      · refine ⟨perpendicular B,perp_nonzero k,(orthogonal_iff _ _ _ _ _).mpr ?_⟩
        change project _ A = 0 ∧ project _ B = 0
        rw [h]; constructor <;> simp [perpendicular,project]; ring
    · refine ⟨perpendicular A,perp_nonzero h,(orthogonal_iff _ _ _ _ _).mpr ?_⟩
      change project _ A = 0 ∧ project _ B = 0
      constructor
      · simp [perpendicular,project]; ring
      · dsimp [perpendicular,project]; dsimp [cross] at hc; linarith

/-- In a labeled layout with y-coordinates a,b,a+b,a-b, every common unit
rotation preserving both signed relations has sine zero. -/
theorem common_rotation_rigid {m a b X Y Z W c s : ℚ}
    (hm : 0 < m) (hX : X^2+a^2=m^2) (hY : Y^2+b^2=m^2)
    (hZ : Z^2+(a+b)^2=m^2) (hW : W^2+(a-b)^2=m^2)
    (rot : c^2+s^2=1)
    (hl : PreservesLayout (s,c) (X,a) (Y,b) (Z,a+b) (W,a-b)) :
    s = 0 ∧ (c = 1 ∨ c = -1) := by
  have vert : PreservesLayout (0,1) (X,a) (Y,b) (Z,a+b) (W,a-b) := by
    simp [PreservesLayout,project]
  have hs : s = 0 := by
    have hh := unique_projection (q:=(s,c)) (r:=(0,1)) (u:=(X,a)) (v:=(Y,b)) (w:=(Z,a+b)) (z:=(W,a-b)) (sq_pos_of_pos hm) hX hY hZ hW hl vert
    simpa [cross] using hh
  refine ⟨hs,?_⟩
  rw [hs] at rot
  have fac : (c-1)*(c+1) = 0 := by nlinarith
  rcases mul_eq_zero.mp fac with H|H
  · left; linarith
  · right; linarith

/-- Projective slope, with none representing a vertical direction. Used only
for nonzero normals in the completeness statement. -/
def slope (q : Point) : Option ℚ :=
  if q.1 = 0 then none else some (q.2/q.1)

private theorem slopes_eq {q r : Point} (hq : q ≠ (0,0)) (hr : r ≠ (0,0))
    (h : cross q r = 0) : slope q = slope r := by
  dsimp [cross] at h
  by_cases x : q.1 = 0
  · have nz : q.2 ≠ 0 := fun y => hq (Prod.ext x y)
    have rr : r.1=0 := by
      rw [x] at h
      exact (mul_eq_zero.mp (by linarith : q.2*r.1=0)).resolve_left nz
    simp [slope,x,rr]
  · have y : r.1 ≠ 0 := by
      intro rr
      rw [rr] at h
      exact hr (Prod.ext rr ((mul_eq_zero.mp (by linarith : q.1*r.2=0)).resolve_left x))
    simp only [slope,if_neg x,if_neg y,Option.some.injEq]
    apply (div_eq_div_iff x y).mpr
    linarith

private def projectedDirection (u v w z : Point) : Option ℚ :=
  let A := sumError u v w
  let B := diffError u v z
  slope (perpendicular (if A=(0,0) then B else A))

private theorem computed_slope {q u v w z : Point} {M : ℚ}
    (hM : 0 < M) (hu : normSq u = M) (hv : normSq v = M)
    (hw : normSq w = M) (hz : normSq z = M)
    (hq : q ≠ (0,0)) (hl : PreservesLayout q u v w z) :
    slope q = projectedDirection u v w z := by
  obtain ⟨hs,hd⟩ := (orthogonal_iff _ _ _ _ _).mp hl
  have perp {A : Point} (h : A ≠ (0,0)) (ha : project q A=0) :
      slope q = slope (perpendicular A) := by
    apply slopes_eq hq (perp_nonzero h)
    simpa [cross,perpendicular,project] using ha
  dsimp only [projectedDirection]
  split_ifs with h
  · exact perp ((errors_nonzero hM hu hv hw hz).resolve_left (not_not_intro h)) hd
  · exact perp h hs

abbrev Assignment := Equiv.Perm (Fin 4) × (Fin 4 → Bool)

def oriented (P : Fin 4 → Point) (f : Assignment) (i : Fin 4) : Point :=
  let v := P (f.1 i)
  if f.2 i then v else (-v.1,-v.2)

private def assignmentSlope (P : Fin 4 → Point) (f : Assignment) : Option ℚ :=
  let Q := oriented P f
  projectedDirection (Q 0) (Q 1) (Q 2) (Q 3)

/-- For one fixed quartet of oriented equal-radius points, every slope
obtained by changing the order and signs belongs to an explicit finite set. -/
def candidateSlopes (P : Fin 4 → Point) : Finset (Option ℚ) :=
  Finset.univ.image (assignmentSlope P)

theorem candidateSlopes_card (P : Fin 4 → Point) : (candidateSlopes P).card ≤ 384 := by
  calc (candidateSlopes P).card ≤ (Finset.univ : Finset Assignment).card := Finset.card_image_le
       _ = 384 := by simp [Assignment, Fintype.card_perm]; decide

theorem candidateSlopes_complete {P : Fin 4 → Point} {M : ℚ}
    (hM : 0 < M) (hP : ∀ i, normSq (P i) = M)
    (f : Assignment) {q : Point} (hq : q ≠ (0,0))
    (hl : PreservesLayout q (oriented P f 0) (oriented P f 1) (oriented P f 2) (oriented P f 3)) :
    slope q ∈ candidateSlopes P := by
  have norms (i : Fin 4) : normSq (oriented P f i) = M := by
    unfold oriented
    split_ifs <;> simpa [normSq] using hP (f.1 i)
  exact Finset.mem_image.mpr ⟨f,Finset.mem_univ _,(computed_slope hM (norms 0) (norms 1) (norms 2) (norms 3) hq hl).symm⟩

#print axioms candidateSlopes_card
#print axioms candidateSlopes_complete
#print axioms unique_projection
#print axioms exists_projection_iff
#print axioms common_rotation_rigid

end Rotation

end MagicSquareCenter
