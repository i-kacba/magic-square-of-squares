import MagicSquareResearch.MixedQuarticOrderField
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-! Explicit coordinates and multiplication in the candidate quartic order. -/
namespace MixedQuarticOrder

open Matrix Module
open scoped NumberField BigOperators

noncomputable section

def det4 {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) : R :=
  let minor (i j k : Fin 4) := A 1 i*(A 2 j*A 3 k-A 2 k*A 3 j) -
    A 1 j*(A 2 i*A 3 k-A 2 k*A 3 i) + A 1 k*(A 2 i*A 3 j-A 2 j*A 3 i)
  A 0 0*minor 1 2 3-A 0 1*minor 0 2 3+A 0 2*minor 0 1 3-A 0 3*minor 0 1 2

theorem det4_eq {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.det=det4 A := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp [det4,Matrix.det_fin_three,Matrix.submatrix_apply,Fin.succAbove,Fin.succ,Fin.castSucc]
  ring

def rationalColumns : Fin 4 → Fin 4 → ℚ :=
  ![![1,0,0,0], ![9/32,135/32,-17/32,1/32],
    ![-153/64,-659/64,81/64,-5/64], ![231/64,357/64,-47/64,3/64]]

def generator (j : Fin 4) : K :=
  let v := rationalColumns j
  coords (v 0) (v 1) (v 2) (v 3)

def changeMatrix : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of fun i j => rationalColumns j i

theorem changeMatrix_det : changeMatrix.det = (-1:ℚ)/1024 := by
  rw [det4_eq]
  norm_num [det4,changeMatrix,rationalColumns,Matrix.cons_val_two,Matrix.cons_val_three]

theorem changeMatrix_repr : rationalBasis.toMatrix generator = changeMatrix := by
  ext i j
  rw [Basis.toMatrix_apply, generator, repr_coords]
  fin_cases i <;> rfl

def candidateBasis : Basis (Fin 4) ℚ K :=
  rationalBasis.map (changeMatrix.toLinearEquiv rationalBasis
    (by rw [changeMatrix_det]; norm_num))

theorem candidateBasis_apply (i : Fin 4) : candidateBasis i=generator i := by
  unfold candidateBasis
  rw [Basis.map_apply,Matrix.toLinearEquiv_apply,←changeMatrix_repr,
    Basis.toMatrix_eq_toMatrix_constr,Matrix.toLin_toMatrix,Basis.constr_basis]

def mulTable : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![1, !![0,-1,-3,-1;1,-1,1,-2;0,1,-1,-1;0,1,0,0],
    !![0,-3,3,-4;0,1,-2,-2;1,-1,2,0;0,0,2,-1],
    !![0,-1,-4,8;0,-2,-2,0;0,-1,0,-2;1,0,-1,0]]

private def evalMatrix (v : Fin 4 → ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  v 0 • 1+v 1 • companion+v 2 • companion^2+v 3 • companion^3

private theorem companion_sq : companion^2 =
    !![0,0,-1,-16;0,0,-80,-1281;1,0,-126,-2096;0,1,16,130] := by
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [companion,Matrix.mul_apply,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three]

private theorem companion_cube : companion^3 =
    !![0,-1,-16,-130;0,-80,-1281,-10416;0,-126,-2096,-17661;1,16,130,-16] := by
  rw [pow_succ,companion_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [companion,Matrix.mul_apply,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three]

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 4500 in
private theorem multiplication_certificate (i : Fin 4) :
    evalMatrix (rationalColumns i)*changeMatrix =
      changeMatrix*(mulTable i).map (Int.castRingHom ℚ) := by
  ext j k
  simp only [evalMatrix,companion_sq,companion_cube]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [companion,changeMatrix,rationalColumns,mulTable,Matrix.mul_apply,
      Fin.sum_univ_four,Matrix.one_apply,smul_eq_mul,Matrix.cons_val_two,Matrix.cons_val_three] <;> norm_num [Fin.ext_iff]

private theorem leftMul_generator (i : Fin 4) :
    Algebra.leftMulMatrix rationalBasis (generator i)=evalMatrix (rationalColumns i) :=
  leftMul_coords _ _ _ _

theorem generator_mul (i j : Fin 4) :
    generator i*generator j=∑ k : Fin 4, ((mulTable i k j:ℤ):ℚ) • generator k := by
  have repr (j k : Fin 4) : rationalBasis.repr (generator j) k=changeMatrix k j := by
    rw [← Basis.toMatrix_apply,changeMatrix_repr]
  apply rationalBasis.repr.injective
  ext k
  have C := congrFun (Algebra.leftMulMatrix_mulVec_repr rationalBasis (generator i) (generator j)) k
  rw [← C,leftMul_generator]
  simp only [Matrix.mulVec,dotProduct,repr,map_sum,Finsupp.finsetSum_apply,map_smul,
    Finsupp.smul_apply,smul_eq_mul]
  have E := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℚ => A k j) (multiplication_certificate i)
  simpa only [Matrix.mul_apply,Matrix.map_apply,Int.coe_castRingHom,mul_comm] using E

theorem leftMul_candidate (i : Fin 4) :
    Algebra.leftMulMatrix candidateBasis (candidateBasis i) =
      (mulTable i).map (Int.castRingHom ℚ) := by
  ext k j
  rw [Algebra.leftMulMatrix_eq_repr_mul,candidateBasis_apply i,candidateBasis_apply j,generator_mul]
  simp only [← candidateBasis_apply, map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,
    Basis.repr_self,Matrix.map_apply,Int.coe_castRingHom]
  simp [Finsupp.single_apply]

theorem candidate_integral (i : Fin 4) : IsIntegral ℤ (candidateBasis i) := by
  let f := (Algebra.leftMulMatrix candidateBasis).restrictScalars ℤ
  have H := (Matrix.isIntegral (mulTable i)).map ((Algebra.ofId ℤ ℚ).mapMatrix)
  have E : f (candidateBasis i)=(Algebra.ofId ℤ ℚ).mapMatrix (mulTable i) := leftMul_candidate i
  exact (isIntegral_algHom_iff f (Algebra.leftMulMatrix_injective candidateBasis)).mp (E ▸ H)

def integralGenerator (i : Fin 4) : O := ⟨candidateBasis i,candidate_integral i⟩

@[simp] theorem coe_integralGenerator (i : Fin 4) :
    (integralGenerator i : K)=candidateBasis i := rfl

def expand (v : Fin 4 → ℤ) : O := ∑ i, v i • integralGenerator i

def mulMatrix (v : Fin 4 → ℤ) : Matrix (Fin 4) (Fin 4) ℤ := ∑ i, v i • mulTable i

theorem leftMul_expand (v : Fin 4 → ℤ) :
    Algebra.leftMulMatrix candidateBasis (expand v : K) =
      (mulMatrix v).map (Int.castRingHom ℚ) := by
  change Algebra.leftMulMatrix candidateBasis (algebraMap O K (expand v)) =
    (Int.castRingHom ℚ).mapMatrix (mulMatrix v)
  simp only [expand,mulMatrix,map_sum,map_zsmul,coe_integralGenerator,leftMul_candidate]
  rfl

theorem norm_expand (v : Fin 4 → ℤ) :
    Algebra.norm ℤ (expand v) = det4 (mulMatrix v) := by
  apply (Int.cast_injective (α:=ℚ))
  rw [Algebra.coe_norm_int,Algebra.norm_eq_matrix_det candidateBasis,leftMul_expand]
  change ((Int.castRingHom ℚ).mapMatrix (mulMatrix v)).det = _
  rw [← RingHom.map_det,← det4_eq]
  rfl

theorem candidate_discriminant : Algebra.discr ℚ candidateBasis=(-31968:ℚ) := by
  have T : Algebra.traceMatrix ℚ candidateBasis =
      !![4,-2,2,-2;-2,-2,-16,-2;2,-16,16,-10;-2,-2,-10,28] := by
    ext i j
    rw [Algebra.traceMatrix_apply,Algebra.traceForm_apply,
      Algebra.trace_eq_matrix_trace candidateBasis,map_mul,leftMul_candidate,leftMul_candidate]
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply,
        mulTable,Matrix.cons_val_two,Matrix.cons_val_three]
  rw [Algebra.discr_def,T,det4_eq]
  norm_num [det4,Matrix.cons_val_two,Matrix.cons_val_three]

#print axioms changeMatrix_det
#print axioms candidate_integral
#print axioms norm_expand
#print axioms candidate_discriminant
end
end MixedQuarticOrder
