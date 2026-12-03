import Mathlib

/-! The sharp determinant bound on the three-by-three unit cube. -/
namespace CenterBoundedDepthRelation

open Matrix

private def sign (b : Bool) : ℚ := if b then 1 else -1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem vertex_formula_bound :
    ∀ s : Fin 3 → Fin 3 → Bool,
      |sign (s 0 0) * sign (s 1 1) * sign (s 2 2) -
       sign (s 0 0) * sign (s 1 2) * sign (s 2 1) -
       sign (s 0 1) * sign (s 1 0) * sign (s 2 2) +
       sign (s 0 1) * sign (s 1 2) * sign (s 2 0) +
       sign (s 0 2) * sign (s 1 0) * sign (s 2 1) -
       sign (s 0 2) * sign (s 1 1) * sign (s 2 0)| ≤ 4 := by
  decide +kernel

private theorem vertex_bound (A : Matrix (Fin 3) (Fin 3) ℚ)
    (endpoint : ∀ i j, A i j = -1 ∨ A i j = 1) : |A.det| ≤ 4 := by
  let s (i j : Fin 3) : Bool := decide (A i j = 1)
  have eq (i j : Fin 3) : A i j = sign (s i j) := by
    rcases endpoint i j with h | h <;> simp [s, sign, h]
  rw [Matrix.det_fin_three]
  simpa only [← eq] using vertex_formula_bound s

private def setEntry (A : Matrix (Fin 3) (Fin 3) ℚ) (p : Fin 3 × Fin 3) (t : ℚ) :
    Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of (fun i j => if (i,j) = p then t else A i j)

private theorem setEntry_eq (A : Matrix (Fin 3) (Fin 3) ℚ) (p : Fin 3 × Fin 3) (t : ℚ) :
    setEntry A p t = A.updateRow p.1 (Function.update (A p.1) p.2 t) := by
  rcases p with ⟨a,b⟩
  ext i j
  by_cases hi : i = a
  · subst i
    by_cases hj : j = b
    · subst j
      simp [setEntry, Matrix.updateRow_apply]
    · simp [setEntry, Matrix.updateRow_apply, hj]
  · simp [setEntry, Matrix.updateRow_apply, hi]

private theorem det_interpolate (A : Matrix (Fin 3) (Fin 3) ℚ) (p : Fin 3 × Fin 3) :
    let t := (A p.1 p.2 + 1) / 2
    A.det = t * (setEntry A p 1).det + (1-t) * (setEntry A p (-1)).det := by
  let t := (A p.1 p.2 + 1) / 2
  change A.det = t * (setEntry A p 1).det + (1-t) * (setEntry A p (-1)).det
  have row : A p.1 = t • Function.update (A p.1) p.2 1 +
      (1-t) • Function.update (A p.1) p.2 (-1) := by
    funext j
    by_cases h : j = p.2
    · subst j
      simp [t, smul_eq_mul]; ring
    · simp [Function.update_of_ne h, smul_eq_mul]; ring
  have H := congrArg (fun v => (A.updateRow p.1 v).det) row
  simpa only [Matrix.updateRow_eq_self, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
    ← setEntry_eq] using H

private theorem cube_bound_aux (remaining : Finset (Fin 3 × Fin 3))
    (A : Matrix (Fin 3) (Fin 3) ℚ)
    (cube : ∀ i j, |A i j| ≤ 1)
    (endpoint : ∀ p : Fin 3 × Fin 3, p ∉ remaining → A p.1 p.2 = -1 ∨ A p.1 p.2 = 1) :
    |A.det| ≤ 4 := by
  classical
  induction remaining using Finset.induction_on generalizing A with
  | empty => exact vertex_bound A (fun i j => endpoint (i,j) (by simp))
  | @insert p rest absent ih =>
    have extreme (u : ℚ) (h : u = -1 ∨ u = 1) : |(setEntry A p u).det| ≤ 4 := by
      apply ih
      · intro i j
        have uBound : |u| ≤ 1 := by rcases h with rfl | rfl <;> norm_num
        by_cases eq : (i,j) = p <;> simp [setEntry, eq, uBound, cube i j]
      · intro q nq
        by_cases eq : q = p
        · simpa [setEntry, eq] using h
        · have e := endpoint q (by simp [eq,nq])
          simpa [setEntry, eq] using e
    have U := abs_le.mp (extreme 1 (Or.inr rfl))
    have L := abs_le.mp (extreme (-1) (Or.inl rfl))
    let t := (A p.1 p.2+1)/2
    have t0 : 0 ≤ t := by dsimp [t]; linarith only [(abs_le.mp (cube p.1 p.2)).1]
    have t1 : 0 ≤ 1-t := by dsimp [t]; linarith only [(abs_le.mp (cube p.1 p.2)).2]
    have E : A.det = t * (setEntry A p 1).det + (1-t) * (setEntry A p (-1)).det :=
      det_interpolate A p
    rw [E, abs_le]
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left U.1 t0, mul_le_mul_of_nonneg_left L.1 t1]
    · nlinarith only [mul_le_mul_of_nonneg_left U.2 t0, mul_le_mul_of_nonneg_left L.2 t1]

/-- Every separately affine determinant is bounded by the signed vertices
of the cube. For three rows those vertices have absolute determinant at most four. -/
theorem det_abs_le_four (A : Matrix (Fin 3) (Fin 3) ℚ) (cube : ∀ i j, |A i j| ≤ 1) :
    |A.det| ≤ 4 :=
  cube_bound_aux Finset.univ A cube (fun p h => (h (Finset.mem_univ p)).elim)

#print axioms det_abs_le_four

end CenterBoundedDepthRelation
