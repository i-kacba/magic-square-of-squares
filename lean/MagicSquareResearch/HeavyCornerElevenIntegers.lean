import MagicSquareResearch.HeavyCornerElevenField
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.NumberTheory.NumberField.Norm

/-! The maximal order, its discriminant, and class number one. -/
namespace HeavyCornerEleven.CubicField

open Matrix Module NumberField
open scoped NumberField

noncomputable section

private def indices : Free.ChooseBasisIndex ℤ O ≃ Fin 3 :=
  (NumberField.integralBasis K).indexEquiv rationalBasis

private def zBasis : Basis (Fin 3) ℤ O := (RingOfIntegers.basis K).reindex indices
private def qBasis : Basis (Fin 3) ℚ K := (NumberField.integralBasis K).reindex indices

private def coordMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  zBasis.toMatrix (fun j => root ^ j.val)

private theorem qBasis_matrix :
    qBasis.toMatrix rationalBasis = coordMatrix.map (Int.castRingHom ℚ) := by
  ext i j
  simp only [Basis.toMatrix_apply, qBasis, zBasis, coordMatrix, Basis.repr_reindex, Finsupp.mapDomain_equiv_apply,
    Matrix.map_apply]
  have E : rationalBasis j = algebraMap O K (root ^ j.val) := by
    simp [rationalBasis_apply]
  rw [E, NumberField.integralBasis_repr_apply]
  rfl

private theorem field_disc_factor :
    (-44:ℤ) = coordMatrix.det^2 * NumberField.discr K := by
  have E : (⇑rationalBasis : Fin 3 → K) =
      (⇑qBasis : Fin 3 → K) ᵥ* ((qBasis.toMatrix rationalBasis).map (algebraMap ℚ K)) := by
    funext j
    rw [Matrix.vecMul, dotProduct]
    simp only [Matrix.map_apply]
    calc
      _ = ∑ i, qBasis.toMatrix rationalBasis i j • qBasis i :=
        (qBasis.sum_toMatrix_smul_self (⇑rationalBasis) j).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Algebra.smul_def]
        exact mul_comm _ _
  have H := Algebra.discr_of_matrix_vecMul (⇑qBasis : Fin 3 → K)
    (qBasis.toMatrix rationalBasis)
  rw [← E,rational_basis_discr,qBasis_matrix] at H
  have detCast : ((coordMatrix.det:ℤ):ℚ) =
      (coordMatrix.map (Int.castRingHom ℚ)).det :=
    RingHom.map_det (Int.castRingHom ℚ) coordMatrix
  rw [← detCast] at H
  have qDisc : Algebra.discr ℚ qBasis = (NumberField.discr K:ℚ) := by
    rw [NumberField.coe_discr, qBasis]
    have E : (⇑((NumberField.integralBasis K).reindex indices) : Fin 3 → K) =
        (⇑(NumberField.integralBasis K) ∘ ⇑indices.symm) := by
      funext i
      rw [Basis.reindex_apply]
      rfl
    rw [E]
    exact Algebra.discr_reindex ℚ (NumberField.integralBasis K) indices
  rw [qDisc] at H
  exact_mod_cast H


private theorem field_disc_negative : NumberField.discr K < 0 := by
  have E := field_disc_factor
  have H := sq_nonneg coordMatrix.det
  by_contra! p
  have nz := mul_nonneg H p
  linarith only [E,nz]

theorem complex_places : InfinitePlace.nrComplexPlaces K = 1 := by
  have bound := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [degree] at bound
  have s := NumberField.sign_discr K
  rw [Int.sign_eq_neg_one_of_neg field_disc_negative] at s
  have poss : InfinitePlace.nrComplexPlaces K = 0 ∨ InfinitePlace.nrComplexPlaces K = 1 := by omega
  rcases poss with h | h
  · exfalso
    rw [h,pow_zero] at s
    norm_num at s
  · exact h

private theorem abs_disc_gt_eleven : 11 < (NumberField.discr K).natAbs := by
  have h := NumberField.abs_discr_ge' K
  rw [degree,complex_places] at h
  have E : (3:ℝ) ^ (2*3) / ((4/Real.pi)^(2*1)*(Nat.factorial 3:ℝ)^2) =
      81*Real.pi^2/64 := by
    norm_num
    field_simp [Real.pi_ne_zero]
    ring
  change (3:ℝ) ^ (2*3) / ((4/Real.pi)^(2*1)*(Nat.factorial 3:ℝ)^2) ≤
    ((|(NumberField.discr K)|:ℤ):ℝ) at h
  rw [E,← Int.natCast_natAbs] at h
  have L : (11:ℝ) < 81*Real.pi^2/64 := by
    nlinarith [Real.pi_gt_three,sq_nonneg (Real.pi-3)]
  exact_mod_cast L.trans_le h

private theorem coord_det_unit : IsUnit coordMatrix.det := by
  have N := congrArg Int.natAbs field_disc_factor
  simp only [Int.natAbs_mul,Int.natAbs_pow] at N
  change 44 = coordMatrix.det.natAbs^2 * (NumberField.discr K).natAbs at N
  have nz : coordMatrix.det.natAbs ≠ 0 := by
    intro h
    rw [h] at N
    norm_num at N
  have B : coordMatrix.det.natAbs ≤ 1 := by
    by_contra! L
    have q : 4 ≤ coordMatrix.det.natAbs^2 := by
      simpa using pow_le_pow_left' (show 2 ≤ coordMatrix.det.natAbs by omega) 2
    have d : 12 ≤ (NumberField.discr K).natAbs := abs_disc_gt_eleven
    have H := Nat.mul_le_mul q d
    omega
  have U : coordMatrix.det.natAbs=1 := by omega
  exact Int.isUnit_iff.mpr (by omega)

theorem field_discriminant : NumberField.discr K = -44 := by
  have E : coordMatrix.det^2 = 1 := by
    rcases Int.isUnit_iff.mp coord_det_unit with h | h <;> rw [h] <;> norm_num
  have H := field_disc_factor
  rwa [E,one_mul,eq_comm] at H

/-- The basis of the full ring of integers given by the three powers of the root. -/
def integerBasis : Basis (Fin 3) ℤ O :=
  zBasis.map (coordMatrix.toLinearEquiv zBasis coord_det_unit)

theorem integerBasis_apply (i : Fin 3) : integerBasis i = root ^ i.val := by
  simp only [integerBasis, Basis.map_apply, Matrix.toLinearEquiv_apply, coordMatrix,
    Basis.toMatrix_eq_toMatrix_constr, Matrix.toLin_toMatrix, Basis.constr_basis]

theorem integral_coordinates (a : O) : ∃ t : Coeffs ℤ, interpret root
    (t.1,t.2.1,t.2.2) = a := by
  let c := integerBasis.repr a
  refine ⟨(c 0,c 1,c 2),?_⟩
  have E := integerBasis.sum_repr a
  rw [Fin.sum_univ_three] at E
  simpa [interpret,integerBasis_apply,Algebra.smul_def] using E

theorem interpret_injective :
    Function.Injective (fun t : Coeffs ℤ => interpret root
      ((t.1:O),(t.2.1:O),(t.2.2:O))) := by
  rintro ⟨u,v,w⟩ ⟨s,t,r⟩ e
  have Q : coords u v w = coords s t r := by
    simpa [coords,interpret] using congrArg (algebraMap O K) e
  have E (i : Fin 3) := congrArg (fun z => rationalBasis.repr z i) Q
  have a : u=s := by exact_mod_cast (show (u:ℚ)=(s:ℚ) by simpa [repr_interpret] using E 0)
  have b : v=t := by exact_mod_cast (show (v:ℚ)=(t:ℚ) by simpa [repr_interpret] using E 1)
  have c : w=r := by exact_mod_cast (show (w:ℚ)=(r:ℚ) by simpa [repr_interpret,Matrix.cons_val_two] using E 2)
  simp [a,b,c]

def numerator (d A B : ℤ) : O :=
  (A:O) - (d:O)*(B:O)^2*root


theorem numeral_representation {A B : ℤ} (k : Coeffs ℤ) {z : O}
    (h : numerator 2 A B =
      interpret root (mapCoeffs (Int.castRingHom O) k) * z^2) :
    ∃ t : Coeffs ℤ, mulCoeffs k (mulCoeffs t t) = (A,-2*B^2,0) := by
  obtain ⟨⟨u,v,w⟩,rfl⟩ := integral_coordinates z
  refine ⟨(u,v,w),?_⟩
  apply interpret_injective
  change interpret root (mapCoeffs (Int.castRingHom O) (mulCoeffs k (mulCoeffs (u,v,w) (u,v,w)))) =
    interpret root (mapCoeffs (Int.castRingHom O) (A,-2*B^2,0))
  rw [map_mulCoeffs,map_mulCoeffs,interpret_mul root_relation,interpret_mul root_relation,← pow_two]
  calc
    _ = numerator 2 A B := h.symm
    _ = _ := by simp [mapCoeffs,interpret,numerator,sub_eq_add_neg]

theorem numerator_norm (A B : ℤ) :
    Algebra.norm ℤ (numerator 2 A B) = normForm A (B^2) := by
  apply (Int.cast_injective (α := ℚ))
  rw [Algebra.coe_norm_int]
  have E : ((numerator 2 A B:O):K) =
      (A:ℚ) • (1:K) - (2*(B:ℚ)^2) • alpha := by
    simp [numerator,Algebra.smul_def,map_ofNat]
  rw [E,norm_numerator]
  push_cast [normForm]
  ring

theorem real_places : InfinitePlace.nrRealPlaces K = 1 := by
  have H := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [degree,complex_places] at H
  omega

theorem pid : IsPrincipalIdealRing O := by
  apply RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt
  rw [field_discriminant,degree,complex_places]
  norm_num
  nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi-3)]

theorem class_number_one : NumberField.classNumber K = 1 :=
  NumberField.classNumber_eq_one_iff.mpr pid

#print axioms field_discriminant
#print axioms integerBasis_apply
#print axioms numeral_representation
#print axioms numerator_norm
#print axioms class_number_one
end
end HeavyCornerEleven.CubicField


