import MagicSquareResearch.EFERungeBDFaces
import MagicSquareResearch.EFERungeBDFaceAlgebra
import MagicSquareResearch.EFERungeBDSieve
import MagicSquareResearch.EFERungeCompositeComponent
import MagicSquareResearch.EFERungeDyadicSums
import MagicSquareResearch.EFERungeReciprocalAxes
import MagicSquareResearch.EFECompositeRecovery

/-! The B/D Runge sieve at prime divisors of primitive composite block norms. -/
namespace ThreePrimeResidual.EFERungeBDComposite

open FullPrime EFEFullPrime EFEPhaseTorus EFEPhaseFibers EFERungeBD

private def edgeForm (d s t v : Bool) (side : Chart) : EFERunge.Form :=
  convert side (determinant d (signed s 1) (signed t 1) (signed v 1))

private def valueForm (d s t v : Bool) (side : Chart) : EFERunge.Form :=
  convert side (presentation d (signed s 1) (signed t 1) (signed v 1) side)

set_option maxRecDepth 8192 in
private theorem edge_box (d s t v : Bool) (side : Chart) : inBox (edgeForm d s t v side) 16 := by
  unfold inBox
  cases d <;> cases s <;> cases t <;> cases v <;> cases side <;> decide +kernel

set_option maxRecDepth 8192 in
private theorem value_box (d s t v : Bool) (side : Chart) : inBox (valueForm d s t v side) 16 := by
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

/-- The existing boundary tests require only the two components and the
units at the other block, so they apply at divisors of the norms. -/
theorem boundary_divisors_at_components (d s t v : Bool) {p r : ℕ} {a c : G}
    (an : a ≠ 0) (cn : c ≠ 0) (P : Component p a) (Q : Component r c)
    (U : IsUnit (P.f c) ∧ IsUnit (P.f (star c)))
    (V : IsUnit (Q.f a) ∧ IsUnit (Q.f (star a)))
    (det : EFECoordinate.determinant (if d then .D else .B) a c s t v = 0) {w : ℤ}
    (value : eval (phase a) (phase c) (functionTerms d (signed s 1) (signed t 1) (signed v 1)) = emb (w : G)) :
    (p : ℤ)^2 ∣ pTest d s t v w ∧ (r : ℤ)^2 ∣ rTest d s t v w := by
  have he := (eval_determinant d s t v (phase a) (phase c)).trans
    (equation_of_det _ an cn s t v det)
  have ex := convert_eval .xPositive (phase a) (phase c) _ (fun m hm => (edge_support d s t v m hm).1)
  have ey := convert_eval .yPositive (phase a) (phase c) _ (fun m hm => (edge_support d s t v m hm).2)
  have hx : EFERunge.evaluate (edgeForm d s t v .xPositive) (phase a) (phase c) (phase c)⁻¹ = emb 0 := by
    simpa [edgeForm, chartEval] using ex.symm.trans he
  have hy : EFERunge.evaluate (edgeForm d s t v .yPositive) (phase c) (phase a) (phase a)⁻¹ = emb 0 := by
    simpa [edgeForm, chartEval] using ey.symm.trans he
  have H (side : Chart) : chartEval side (valueForm d s t v side) (phase a) (phase c) = emb (w:G) := by
    rw [valueForm, ← convert_eval side _ _ _ (presentation_support d s t v side)]
    exact (physical_evaluation d s t v an cn det side).trans value
  obtain ⟨Y, HY⟩ := EFERungeBD.reduction_of_norm_unit an cn P U
  obtain ⟨X, HX⟩ := EFERungeBD.reduction_of_norm_unit cn an Q V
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

private theorem norm_nat {a : G} (ag : 1 < normZ a) : normZ a = ((normZ a).natAbs : ℤ) := by
  rw [Int.natCast_natAbs, abs_of_pos (by omega)]

private theorem odd_norm_nat {a : G} (ao : Odd (normZ a)) (ag : 1 < normZ a) :
    (normZ a).natAbs % 2 = 1 := by
  have h : Odd (((normZ a).natAbs : ℤ)) := by rwa [← norm_nat ag]
  rw [Int.odd_iff] at h
  exact_mod_cast h

/-- All B/D signed determinants are nonzero at primitive blocks with
coprime odd norms greater than one. -/
theorem no_composite_determinant (d s t v : Bool) {a c : G}
    (A : EFEComposite.Primitive a) (C : EFEComposite.Primitive c)
    (ao : Odd (normZ a)) (co : Odd (normZ c)) (ag : 1 < normZ a) (cg : 1 < normZ c)
    (cop : (normZ a).natAbs.Coprime (normZ c).natAbs) :
    EFECoordinate.determinant (if d then .D else .B) a c s t v ≠ 0 := by
  intro det
  have an := EFEComposite.nonzero_of_norm_gt ag
  have cn := EFEComposite.nonzero_of_norm_gt cg
  let h := functionTerms d (signed s 1) (signed t 1) (signed v 1)
  let H := half d (signed s 1) (signed t 1) (signed v 1)
  obtain ⟨z, Z, B⟩ := bounded_of_composite_presentations A C ao co ag cg cop h
    (presentation d (signed s 1) (signed t 1) (signed v 1)) (presentation_support d s t v)
    (physical_evaluation d s t v an cn det)
  have zi := (EFERunge.reciprocal_axes H a c).1 z Z
  have eq : z = (z.re:G) := by ext <;> simp [zi]
  have bound : z.re.natAbs ≤ valueMass d s t v := by
    rw [eq] at B
    change ‖GaussianInt.toComplex (z.re : G)‖ ≤ _ at B
    rw [map_intCast, Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs] at B
    exact_mod_cast B
  have congruence : (64:G) ∣ z - ((valueAtOne d s t v:ℤ):G) :=
    (EFERunge.congruences_of_odd_norms H an cn (odd_norm_nat ao ag) (odd_norm_nat co cg)
      (norm_nat ag) (norm_nat cg)).1 z Z
  obtain ⟨u, U⟩ := congruence
  have ic : (64:ℤ) ∣ z.re - valueAtOne d s t v := by
    refine ⟨u.re,?_⟩
    simpa [Zsqrtd.re_mul] using congrArg (fun z : G => z.re) U
  have E : eval (phase a) (phase c) h = emb (z.re:G) := Z.trans (congrArg emb eq)
  obtain ⟨p,hp,pm,dp,⟨P⟩⟩ := EFERunge.exists_split_component A ao ag
  obtain ⟨r,hr,rm,dr,⟨Q⟩⟩ := EFERunge.exists_split_component C co cg
  have pu := EFERunge.units_at_coprime_norm P.f (Nat.Coprime.coprime_dvd_left dp cop)
  have ru := EFERunge.units_at_coprime_norm Q.f (Nat.Coprime.coprime_dvd_left dr cop.symm)
  have ⟨pd,rd⟩ := boundary_divisors_at_components d s t v an cn P Q pu ru det E
  exact no_boundary_pair d s t v hp hr pm rm bound ic pd rd

/-- For the middle generator, the orientation bridge only needs `b ≠ 0`. -/
theorem no_composite_layout (d : Bool) {a b c : G}
    (A : EFEComposite.Primitive a) (C : EFEComposite.Primitive c)
    (ao : Odd (normZ a)) (co : Odd (normZ c)) (ag : 1 < normZ a) (cg : 1 < normZ c)
    (cop : (normZ a).natAbs.Coprime (normZ c).natAbs) (bn : b ≠ 0) :
    ¬ EFEComposite.HasLayout (if d then .fourth else .second) a b c := by
  intro L
  let m : EFEExceptional.Matrix := if d then .fourth else .second
  have patt : EFEExceptional.fullPattern m = (if d then .D else .B) := by cases d <;> rfl
  obtain ⟨o,ori⟩ := EFEComposite.orientation_of_layout m L
  have det := EFEExceptional.signed_to_determinant m o ori (pow_ne_zero _ bn)
  change EFECoordinate.determinant (EFEExceptional.fullPattern m) a c _ _ _ = 0 at det
  rw [patt] at det
  exact no_composite_determinant d _ _ _ A C ao co ag cg cop det

theorem no_composite_realization (d : Bool) {a b c : G} :
    ¬ EFEComposite.Realization (if d then .fourth else .second) a b c := by
  intro H
  exact no_composite_layout d H.ap H.cp H.ao H.co H.ag H.cg H.ac
    (EFEComposite.nonzero_of_norm_gt H.bg) H.layout

#print axioms boundary_divisors_at_components
#print axioms no_composite_determinant
#print axioms no_composite_layout
#print axioms no_composite_realization

end ThreePrimeResidual.EFERungeBDComposite
