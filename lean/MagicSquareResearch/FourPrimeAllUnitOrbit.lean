import MagicSquareResearch.FourPrimeAllUnitCatalogue

/-! Completeness and disjointness of the all-unit orbits on physical columns. -/
namespace ThreePrimeResidual.Physical.Binary.FourPrime.AllUnit
open GlobalQuartet MagicSquareCenter

private theorem normal_det {U : Signs} (rank : LinearIndependent (ZMod 3) (smat U).row) :
    (smat (normal U)).det≠0 := by
  let v (i : Fin 4) : ZMod 3 := -(signInt (U 0 i):ZMod 3)
  let w (j : Fin 4) : ZMod 3 := (signInt (U j 0):ZMod 3)*(signInt (U 0 0):ZMod 3)
  have orient : smat (normal U) = Matrix.of (fun j i => w j *
      (Matrix.of fun k l => v l * smat U k l) j i) := by
    ext j i
    change (signInt (Bool.xor (Bool.xor (U j i) (U j 0)) (Bool.xor (U 0 i) (U 0 0))) : ZMod 3)=_
    exact (by decide : ∀ a b c d : Bool,
      (signInt (Bool.xor (Bool.xor a b) (Bool.xor c d)):ZMod 3)=
      ((signInt b:ZMod 3)*signInt d)*(-(signInt c:ZMod 3)*signInt a)) _ _ _ _
  have nz (b : Bool) : (signInt b : ZMod 3)≠0 := by cases b <;> decide
  rw [orient,Matrix.det_mul_column,Matrix.det_mul_row]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun j _ => mul_ne_zero (nz _) (nz _)))
    (mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => neg_ne_zero.mpr (nz _)))
      (isUnit_iff_ne_zero.mp ((smat U).isUnit_iff_isUnit_det.mp (Matrix.linearIndependent_rows_iff_isUnit.mp rank))))

private theorem switches_iff (U : Signs) (n : Fin 5) : Switched U n ↔
    ∃ t u, key (relabel n t u)=key U := by
  constructor
  · rintro ⟨t,u,r,c,h⟩
    refine ⟨t,u,?_⟩
    have eq : normal U=normal (relabel n t u) := by
      funext j i
      unfold normal
      simp only [h]
      exact (by decide : ∀ a b d e r s t u : Bool,
        (((a ^^ (r ^^ t)) ^^ (b ^^ (s ^^ t))) ^^ ((d ^^ (r ^^ u)) ^^ (e ^^ (s ^^ u))))=
          ((a ^^ b) ^^ (d ^^ e))) _ _ _ _ _ _ _ _
    simp only [key,eq]
  · rintro ⟨t,u,h⟩
    let V := relabel n t u
    have eq : normal U=normal V := (decode_key U).symm.trans ((congrArg decode h.symm).trans (decode_key V))
    refine ⟨t,u,(fun i => (U 0 i ^^ V 0 i) ^^ (U 0 0 ^^ V 0 0)),(fun j => U j 0 ^^ V j 0),?_⟩
    intro j i
    have e := congrFun (congrFun eq j) i
    exact (by decide : ∀ a b c d l m n o : Bool,
      ((a ^^ b) ^^ (c ^^ d))=((l ^^ m) ^^ (n ^^ o)) →
      a=(l ^^ (((c ^^ n) ^^ (d ^^ o)) ^^ (b ^^ m)))) _ _ _ _ _ _ _ _ e

/-- Unique among the five displayed representatives under exactly the
pair-preserving switches. Every switched representative has full rank. -/
theorem catalogue {U : Signs} (rank : LinearIndependent (ZMod 3) (smat U).row) :
    ∃! n, Switched U n := by
  let k := key U
  have det : fastDet (decode k)≠0 := by rw [fastDet_spec,decode_key]; exact normal_det rank
  have hit := routes k.1 k.2.1 k.2.2 det
  refine ⟨classOf k,(switches_iff ..).2 ⟨_,_,hit⟩,?_⟩
  intro n hn
  obtain ⟨t,u,eq⟩ := (switches_iff ..).1 hn
  exact ((readback n t u).1 ▸ (congrArg classOf eq))

theorem representative_rank (n : Fin 5) : LinearIndependent (ZMod 3) (smat (named n)).row := by
  apply Matrix.linearIndependent_rows_of_det_ne_zero (A:=smat (named n))
  rw [←fastDet_spec]
  have v : ∀ n : Fin 5, fastDet (named n)≠0 := by decide +kernel
  exact v n

def signs (M : Signature) : Signs := fun j i => decide (M j i=2)

theorem physical_catalogue {e p a M x y} (H : Support e p) (A : Factors p a) (S : Aligned a M x y)
    (distinct : (grid ((e:ℤ)^2) x y).Injective2) (pure : ∀ j i, M j i≠1) :
    ∃! n, Switched (signs M) n := catalogue (unit_rank H A S distinct pure)

#print axioms permutations_valid
#print axioms permutations_complete
#print axioms catalogue
#print axioms representative_rank
#print axioms physical_catalogue
end ThreePrimeResidual.Physical.Binary.FourPrime.AllUnit
