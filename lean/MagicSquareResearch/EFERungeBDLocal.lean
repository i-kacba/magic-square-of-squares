import MagicSquareResearch.EFERungeBDFaces
import MagicSquareResearch.EFERungeBDFaceAlgebra

/-! The two exact integer divisibility conditions at physical prime lifts. -/
namespace ThreePrimeResidual.EFERungeBD

open FullPrime EFEFullPrime EFEPhaseTorus EFEPhaseFibers

private def edgeForm (d s t v : Bool) (side : Chart) : EFERunge.Form :=
  convert side (determinant d (signed s 1) (signed t 1) (signed v 1))

private def valueForm (d s t v : Bool) (side : Chart) : EFERunge.Form :=
  convert side (presentation d (signed s 1) (signed t 1) (signed v 1) side)

set_option maxRecDepth 8192 in
private theorem edge_box (d s t v : Bool) (side : Chart) :
    inBox (edgeForm d s t v side) 16 := by
  unfold inBox
  cases d <;> cases s <;> cases t <;> cases v <;> cases side <;> decide +kernel

set_option maxRecDepth 8192 in
private theorem value_box (d s t v : Bool) (side : Chart) :
    inBox (valueForm d s t v side) 16 := by
  unfold inBox
  cases d <;> cases s <;> cases t <;> cases v <;> cases side <;> decide +kernel

private theorem edge_support (d s t v : Bool) :
    ∀ m ∈ determinant d (signed s 1) (signed t 1) (signed v 1),
      allowed .xPositive m ∧ allowed .yPositive m := by
  cases d <;> cases s <;> cases t <;> cases v <;> decide +kernel

private theorem p_cast {R : Type*} [CommRing R] (d s t v : Bool) (w : ℤ) :
    ((pTest d s t v w : ℤ) : R) = pTest d s t v (w : R) := by
  cases d <;> cases s <;> cases t <;> cases v <;> simp [pTest,signed] <;> ring

private theorem r_cast {R : Type*} [CommRing R] (d s t v : Bool) (w : ℤ) :
    ((rTest d s t v w : ℤ) : R) = rTest d s t v (w : R) := by
  cases d <;> cases s <;> cases t <;> cases v <;> simp [rTest,signed] <;> ring

theorem boundary_divisors (d s t v : Bool) {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (pr : p ≠ r)
    (po : p%2 = 1) (ro : r%2 = 1) {a c : G} (na : normZ a = p) (nc : normZ c = r)
    (det : EFECoordinate.determinant (if d then .D else .B) a c s t v = 0) {w : ℤ}
    (value : eval (phase a) (phase c) (functionTerms d (signed s 1) (signed t 1) (signed v 1)) = emb (w : G)) :
    (p : ℤ)^2 ∣ pTest d s t v w ∧ (r : ℤ)^2 ∣ rTest d s t v w := by
  have ha := generator_ne hp na
  have hc := generator_ne hr nc
  have he := (eval_determinant d s t v (phase a) (phase c)).trans
    (equation_of_det _ ha hc s t v det)
  have ex := convert_eval .xPositive (phase a) (phase c) _ (fun m hm => (edge_support d s t v m hm).1)
  have ey := convert_eval .yPositive (phase a) (phase c) _ (fun m hm => (edge_support d s t v m hm).2)
  have hx : EFERunge.evaluate (edgeForm d s t v .xPositive) (phase a) (phase c) (phase c)⁻¹ = emb 0 := by
    simpa [edgeForm, chartEval] using ex.symm.trans he
  have hy : EFERunge.evaluate (edgeForm d s t v .yPositive) (phase c) (phase a) (phase a)⁻¹ = emb 0 := by
    simpa [edgeForm, chartEval] using ey.symm.trans he
  have H (side : Chart) : chartEval side (valueForm d s t v side) (phase a) (phase c) = emb (w:G) := by
    rw [valueForm, ← convert_eval side _ _ _ (presentation_support d s t v side)]
    exact (physical_evaluation d s t v ha hc det side).trans value
  obtain ⟨P⟩ := component hp po na
  obtain ⟨Q⟩ := component hr ro nc
  obtain ⟨Y, HY⟩ := exceptional_reduction hp hr pr na nc P
  obtain ⟨X, HX⟩ := exceptional_reduction hr hp pr.symm nc na Q
  have pEdge := HY _ 16 (edge_box d s t v .xPositive) 0 hx
  have rEdge := HX _ 16 (edge_box d s t v .yPositive) 0 hy
  have pValue := HY _ 16 (value_box d s t v .xPositive) (w:G) (H .xPositive)
  have rValue := HX _ 16 (value_box d s t v .yPositive) (w:G) (H .yPositive)
  simp only [edgeForm,evaluate_xEdge,evaluate_yEdge,map_zero] at pEdge rEdge
  simp only [valueForm,evaluate_xFace,evaluate_yFace,map_intCast] at pValue rValue
  have pH : pTest d s t v (w : ZMod (p^2)) = 0 :=
    x_face_test d s t v ↑Y ↑Y⁻¹ _ (by simp) pEdge pValue
  have rH : rTest d s t v (w : ZMod (r^2)) = 0 :=
    y_face_test d s t v ↑X ↑X⁻¹ _ (by simp) rEdge rValue
  rw [← p_cast] at pH
  rw [← r_cast] at rH
  exact ⟨by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp pH,
    by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp rH⟩

#print axioms boundary_divisors

end ThreePrimeResidual.EFERungeBD
