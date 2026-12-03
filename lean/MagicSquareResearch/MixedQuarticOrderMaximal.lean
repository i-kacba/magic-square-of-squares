import MagicSquareResearch.MixedQuarticOrderBasis
import Mathlib.NumberTheory.NumberField.Norm

/-! Saturation at 2 and 3 turns the candidate order into the full ring of integers. -/
namespace MixedQuarticOrder

open Matrix Module NumberField
open scoped NumberField BigOperators

noncomputable section

private def indices : Free.ChooseBasisIndex ℤ O ≃ Fin 4 :=
  (NumberField.integralBasis K).indexEquiv candidateBasis

private def zBasis : Basis (Fin 4) ℤ O := (RingOfIntegers.basis K).reindex indices
private def qBasis : Basis (Fin 4) ℚ K := (NumberField.integralBasis K).reindex indices

private def lattice : Matrix (Fin 4) (Fin 4) ℤ := zBasis.toMatrix integralGenerator

private theorem qBasis_matrix :
    qBasis.toMatrix candidateBasis = lattice.map (Int.castRingHom ℚ) := by
  ext i j
  simp only [Basis.toMatrix_apply,qBasis,zBasis,lattice,Basis.repr_reindex,
    Finsupp.mapDomain_equiv_apply,Matrix.map_apply]
  have E : candidateBasis j=algebraMap O K (integralGenerator j) := rfl
  rw [E, NumberField.integralBasis_repr_apply]
  rfl

private theorem discriminant_index :
    (-31968:ℤ) = lattice.det^2 * NumberField.discr K := by
  have E : (⇑candidateBasis : Fin 4 → K) =
      (⇑qBasis : Fin 4 → K) ᵥ* ((qBasis.toMatrix candidateBasis).map (algebraMap ℚ K)) := by
    funext j
    rw [Matrix.vecMul,dotProduct]
    simp only [Matrix.map_apply]
    calc
      _ = ∑ i, qBasis.toMatrix candidateBasis i j • qBasis i :=
        (qBasis.sum_toMatrix_smul_self (⇑candidateBasis) j).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Algebra.smul_def]
        exact mul_comm _ _
  have H := Algebra.discr_of_matrix_vecMul (⇑qBasis : Fin 4 → K)
    (qBasis.toMatrix candidateBasis)
  rw [←E,candidate_discriminant,qBasis_matrix] at H
  have detCast : ((lattice.det:ℤ):ℚ) = (lattice.map (Int.castRingHom ℚ)).det :=
    RingHom.map_det (Int.castRingHom ℚ) lattice
  rw [←detCast] at H
  have qDisc : Algebra.discr ℚ qBasis = (NumberField.discr K:ℚ) := by
    rw [NumberField.coe_discr,qBasis]
    have F : (⇑((NumberField.integralBasis K).reindex indices) : Fin 4 → K) =
        (⇑(NumberField.integralBasis K) ∘ ⇑indices.symm) := by
      funext i
      rw [Basis.reindex_apply]
      rfl
    rw [F]
    exact Algebra.discr_reindex ℚ (NumberField.integralBasis K) indices
  rw [qDisc] at H
  exact_mod_cast H

private theorem trace_power_expand (v : Fin 4 → ℤ) (k : ℕ) :
    Algebra.trace ℤ O (expand v ^ k) = Matrix.trace (mulMatrix v ^ k) := by
  apply (Int.cast_injective (α:=ℚ))
  rw [Algebra.coe_trace_int]
  change Algebra.trace ℚ K ((algebraMap O K) (expand v^k)) = _
  rw [map_pow,Algebra.trace_eq_matrix_trace candidateBasis,map_pow,leftMul_expand]
  change (((Int.castRingHom ℚ).mapMatrix (mulMatrix v))^k).trace = _
  rw [←map_pow]
  exact (AddMonoidHom.map_trace (Int.castRingHom ℚ) (mulMatrix v^k)).symm

private theorem divisibility_of_multiple {p : ℕ} {v : Fin 4 → ℤ} {x : O}
    (E : expand v = (p:O)*x) :
    (∀ k : ℕ, (p:ℤ)^k ∣ Matrix.trace (mulMatrix v ^ k)) ∧
      (p:ℤ)^4 ∣ det4 (mulMatrix v) := by
  constructor
  · intro k
    rw [←trace_power_expand,E]
    have H : ((p:O)*x)^k = ((p:ℤ)^k) • x^k := by simp [mul_pow,zsmul_eq_mul]
    rw [H,map_zsmul,zsmul_eq_mul]
    exact dvd_mul_right ..
  · rw [←norm_expand,E,map_mul]
    have H : Algebra.norm ℤ (p:O)=(p:ℤ)^4 := by
      simpa using Algebra.norm_algebraMap_of_basis zBasis (p:ℤ)
    rw [H]
    exact dvd_mul_right ..

private abbrev lifted {p : ℕ} (a b c d : Fin p) : Fin 4 → ℤ :=
  ![(a.val:ℤ),(b.val:ℤ),(c.val:ℤ),(d.val:ℤ)]

private abbrev gate (p : ℕ) (a b c d : Fin p) : Prop :=
  let M := mulMatrix (lifted a b c d)
  (p:ℤ) ∣ M.trace ∧ (p:ℤ)^2 ∣ (M^2).trace ∧ (p:ℤ)^3 ∣ (M^3).trace ∧ (p:ℤ)^4 ∣ det4 M

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 3000 in
private theorem saturated_two :
    ∀ a b c d : Fin 2, gate 2 a b c d → a.val=0 ∧ b.val=0 ∧ c.val=0 ∧ d.val=0 := by
  decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 3000 in
private theorem saturated_three :
    ∀ a b c d : Fin 3, gate 3 a b c d → a.val=0 ∧ b.val=0 ∧ c.val=0 ∧ d.val=0 := by
  decide

private theorem repr_expand (v : Fin 4 → ℤ) (i : Fin 4) :
    zBasis.repr (expand v) i = (lattice *ᵥ v) i := by
  simp only [expand,lattice,Matrix.mulVec,dotProduct,Basis.toMatrix_apply,map_sum,
    Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,Finsupp.smul_apply,smul_eq_mul]
  exact mul_comm _ _

private theorem lattice_local {p : ℕ} (hp : p.Prime) (small : p=2 ∨ p=3) :
    ¬(p:ℤ)∣lattice.det := by
  intro div
  let _ : Fact p.Prime := ⟨hp⟩
  let I := Int.castRingHom (ZMod p)
  let A := I.mapMatrix lattice
  have singular : A.det=0 := by
    rw [← RingHom.map_det]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd lattice.det p).mpr div
  obtain ⟨v,v0,V⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr singular
  let digit (i : Fin 4) : Fin p := ⟨(v i).val,ZMod.val_lt _⟩
  let w (i : Fin 4) : ℤ := (digit i).val
  have cast (i : Fin 4) : (w i:ZMod p)=v i := by
    simp [w,digit]
  have dvd (i : Fin 4) : (p:ℤ) ∣ (lattice *ᵥ w) i := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have H := congrFun V i
    simpa [A,I,Matrix.mulVec,dotProduct,Int.cast_sum,cast] using H
  let x := ∑ i : Fin 4, ((lattice *ᵥ w) i/(p:ℤ)) • zBasis i
  have E : expand w = (p:O)*x := by
    apply zBasis.repr.injective
    ext i
    have P : (p:O)*x=(p:ℤ) • x := by simp [zsmul_eq_mul]
    rw [P]
    have Xi : zBasis.repr x i=(lattice *ᵥ w) i/(p:ℤ) := by
      simp only [x,map_sum,Finsupp.finsetSum_apply,map_smul,Finsupp.smul_apply,Basis.repr_self]
      simp [Finsupp.single_apply,smul_eq_mul]
    rw [repr_expand,map_smul,Finsupp.smul_apply,Xi,smul_eq_mul,mul_comm,Int.ediv_mul_cancel (dvd i)]
  have wvec : lifted (digit 0) (digit 1) (digit 2) (digit 3) = w := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨tr,norm⟩ := divisibility_of_multiple E
  have sat : gate p (digit 0) (digit 1) (digit 2) (digit 3) := by
    simpa only [gate,wvec] using (show (p:ℤ) ∣ (mulMatrix w).trace ∧ _ ∧ _ ∧ _ from
      ⟨by simpa using tr 1,tr 2,tr 3,norm⟩)
  have Z : (digit 0).val=0 ∧ (digit 1).val=0 ∧ (digit 2).val=0 ∧ (digit 3).val=0 := by
    rcases small with rfl|rfl
    · exact saturated_two _ _ _ _ sat
    · exact saturated_three _ _ _ _ sat
  apply v0
  funext i
  apply (ZMod.val_eq_zero _).mp
  fin_cases i
  · exact Z.1
  · exact Z.2.1
  · exact Z.2.2.1
  · exact Z.2.2.2

private theorem possible_index_prime {p : ℕ} (hp : p.Prime) (D : p^2∣31968) :
    p=2 ∨ p=3 := by
  have P : p∣2^5*3^3*37 := by
    exact (dvd_pow_self _ (by decide : 2≠0)).trans (by simpa using D)
  rcases hp.dvd_mul.mp P with H | H
  · rcases hp.dvd_mul.mp H with H | H
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow H))
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp (hp.dvd_of_dvd_pow H))
  · have eq := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 37)).mp H
    subst p
    norm_num at D

private theorem lattice_unit : IsUnit lattice.det := by
  by_contra nu
  have one : lattice.det.natAbs≠1 := fun H => nu (Int.isUnit_iff_natAbs_eq.mpr H)
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd one
  have pdZ : (p:ℤ)∣lattice.det := Int.natCast_dvd.mpr pd
  have absEq := congrArg Int.natAbs discriminant_index
  simp only [Int.natAbs_mul,Int.natAbs_pow] at absEq
  change 31968=lattice.det.natAbs^2*(NumberField.discr K).natAbs at absEq
  have D : p^2∣31968 := absEq ▸ dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd pd 2) _
  exact lattice_local hp (possible_index_prime hp D) pdZ

theorem field_discriminant : NumberField.discr K = -31968 := by
  have T : lattice.det^2=1 := by
    rcases Int.isUnit_iff.mp lattice_unit with H|H <;> rw [H] <;> norm_num
  have H := discriminant_index
  rwa [T,one_mul,eq_comm] at H

def integerBasis : Basis (Fin 4) ℤ O := zBasis.map (lattice.toLinearEquiv zBasis lattice_unit)

theorem integerBasis_apply (i : Fin 4) : integerBasis i=integralGenerator i := by
  simp only [integerBasis,Basis.map_apply,Matrix.toLinearEquiv_apply,lattice,
    Basis.toMatrix_eq_toMatrix_constr,Matrix.toLin_toMatrix,Basis.constr_basis]

theorem expand_surjective : Function.Surjective expand := by
  intro x
  refine ⟨fun i => integerBasis.repr x i,?_⟩
  simpa only [expand,integerBasis_apply] using integerBasis.sum_repr x

theorem complex_places : InfinitePlace.nrComplexPlaces K=1 := by
  have B := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [degree] at B
  have S := NumberField.sign_discr K
  rw [field_discriminant,Int.sign_eq_neg_one_of_neg (by norm_num : (-31968:ℤ)<0)] at S
  have cases : InfinitePlace.nrComplexPlaces K=0 ∨ InfinitePlace.nrComplexPlaces K=1 ∨
      InfinitePlace.nrComplexPlaces K=2 := by omega
  rcases cases with H|H|H
  · norm_num [H] at S
  · exact H
  · norm_num [H] at S

theorem real_places : InfinitePlace.nrRealPlaces K=2 := by
  have B := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [degree,complex_places] at B
  omega

#print axioms field_discriminant
#print axioms integerBasis_apply
#print axioms expand_surjective
#print axioms real_places
end
end MixedQuarticOrder
