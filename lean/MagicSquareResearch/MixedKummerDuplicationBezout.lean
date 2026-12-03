import MagicSquareResearch.MixedKummerDuplicationData0
import MagicSquareResearch.MixedKummerDuplicationData1
import MagicSquareResearch.MixedKummerDuplicationData2
import MagicSquareResearch.MixedKummerDuplicationData3

/-! The four degree-eight identities in the homogeneous coordinate ring. -/
namespace MagicSquareCenter.MixedKummerDuplication
open Sparse MixedMordellWeil MixedCantorGeometry
noncomputable section

def column : Fin 4 → Fin 5 → Poly := ![column0,column1,column2,column3]
def denominator : Fin 4 → ℤ := ![denominator0,denominator1,denominator2,denominator3]

private theorem den_nz (i : Fin 4) : denominator i ≠ 0 := by
  fin_cases i
  exacts [den0,den1,den2,den3]

private theorem identities (i : Fin 4) :
    zeroTest (certificate (column i) i (denominator i))=true := by
  fin_cases i
  exacts [identity0,identity1,identity2,identity3]

private theorem degrees (i : Fin 4) (j : Fin 5) : ((column i) j).all degFour=true := by
  fin_cases i
  exacts [degrees0 j,degrees1 j,degrees2 j,degrees3 j]

/-- Every common affine zero of the quartics on the cone is the vertex. -/
theorem no_base_points {R : Type*} [Field R] [CharZero R] (v : Fin 4 → R)
    (hK : surface (v 0) (v 1) (v 2) (v 3)=0) (hD : ∀ j, delta v j=0) : v=0 := by
  funext i
  have E := column_identity (identities i) v
  simp only [hD,hK,mul_zero,add_zero] at E
  have n : (denominator i : R)≠0 := by exact_mod_cast den_nz i
  change v i=0
  by_contra hn
  exact (mul_ne_zero n (pow_ne_zero 8 hn)) E.symm

def bezoutCoeffs (ij : Fin 4 × Fin 4) : MvPolynomial (Fin 4) ℚ :=
  MvPolynomial.C ((denominator ij.1 : ℚ)⁻¹)*encoded (column ij.1 ij.2.castSucc)

theorem bezout_homogeneous (ij : Fin 4 × Fin 4) : (bezoutCoeffs ij).IsHomogeneous 4 :=
  (encoded_homogeneous (degrees _ _)).C_mul _

theorem bezout_at (v : Fin 4 → ℚ) (hK : surface (v 0) (v 1) (v 2) (v 3)=0) (i : Fin 4) :
    ∑ j, (bezoutCoeffs (i,j)).eval v*(form j).eval v=v i^8 := by
  have E := column_identity (identities i) v
  rw [hK,mul_zero,add_zero] at E
  have n : (denominator i : ℚ)≠0 := by exact_mod_cast den_nz i
  calc
    _ = ((denominator i : ℚ)⁻¹)*
        (Sparse.eval v (column i 0)*delta v 0+Sparse.eval v (column i 1)*delta v 1+
         Sparse.eval v (column i 2)*delta v 2+Sparse.eval v (column i 3)*delta v 3) := by
      simp only [Fin.sum_univ_four,bezoutCoeffs,map_mul,MvPolynomial.eval_C,encoded_eval,form_eval,
        show (0:Fin 4).castSucc=(0:Fin 5) by decide,
        show (1:Fin 4).castSucc=(1:Fin 5) by decide,
        show (2:Fin 4).castSucc=(2:Fin 5) by decide,
        show (3:Fin 4).castSucc=(3:Fin 5) by decide]
      ring
    _ = _ := by rw [E,←mul_assoc,inv_mul_cancel₀ n,one_mul]


#print axioms no_base_points
#print axioms bezout_at
end
end MagicSquareCenter.MixedKummerDuplication
