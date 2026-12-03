import MagicSquareResearch.MixedQuarticOrderUnits
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The named global squareclasses and their application to square ideal factors. -/
namespace MixedQuarticOrder

open NumberField Matrix
open scoped NumberField BigOperators

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

private def rankIndex : Fin 2 ≃ Fin (NumberField.Units.rank K) := finCongr unit_rank.symm

private def decomposition (u : Oˣ) :
    NumberField.Units.torsion K × (Fin (NumberField.Units.rank K) → ℤ) :=
  (NumberField.Units.exist_unique_eq_mul_prod K u).exists.choose

private theorem decomposition_eq (u : Oˣ) :
    u=(decomposition u).1 * ∏ i, NumberField.Units.fundSystem K i ^ (decomposition u).2 i :=
  (NumberField.Units.exist_unique_eq_mul_prod K u).exists.choose_spec

private def exponent (u : Oˣ) (i : Fin 2) : ℤ := (decomposition u).2 (rankIndex i)
private def parity (u : Oˣ) (i : Fin 2) : ZMod 2 := exponent u i

private theorem exponent_one (i : Fin 2) : exponent 1 i=0 := by
  have E : (1:Oˣ)=((1:NumberField.Units.torsion K):Oˣ)*
      ∏ j : Fin (NumberField.Units.rank K), NumberField.Units.fundSystem K j ^ (0:ℤ) := by simp
  have F := (NumberField.Units.exist_unique_eq_mul_prod K (1:Oˣ)).unique
    (decomposition_eq 1) (y₂:=(1,fun _ => 0)) E
  exact congrArg (fun t : NumberField.Units.torsion K × (Fin (NumberField.Units.rank K) → ℤ) =>
    t.2 (rankIndex i)) F

private theorem exponent_mul (u v : Oˣ) (i : Fin 2) :
    exponent (u*v) i=exponent u i+exponent v i := by
  let t := (decomposition u).1*(decomposition v).1
  let f (j : Fin (NumberField.Units.rank K)) := (decomposition u).2 j+(decomposition v).2 j
  have E : u*v=(t:Oˣ)*∏ j, NumberField.Units.fundSystem K j ^ f j := by
    rw [decomposition_eq u,decomposition_eq v]
    simp only [t,f,Subgroup.coe_mul,zpow_add,Finset.prod_mul_distrib]
    ac_rfl
  have F := (NumberField.Units.exist_unique_eq_mul_prod K (u*v)).unique
    (decomposition_eq (u*v)) (y₂:=(t,f)) E
  exact congrArg (fun z : NumberField.Units.torsion K × (Fin (NumberField.Units.rank K) → ℤ) =>
    z.2 (rankIndex i)) F

private theorem parity_mul (u v : Oˣ) (i : Fin 2) :
    parity (u*v) i=parity u i+parity v i := by
  simp [parity,exponent_mul]

private theorem parity_div (u v : Oˣ) (i : Fin 2) :
    parity (u/v) i=parity u i-parity v i := by
  have E := parity_mul (u/v) v i
  rw [div_mul_cancel] at E
  exact eq_sub_iff_add_eq.mpr E.symm

private theorem parity_pow (u : Oˣ) (n : ℕ) (i : Fin 2) :
    parity (u^n) i=(n:ZMod 2)*parity u i := by
  induction n with
  | zero => simp [parity,exponent_one]
  | succ n ih =>
    rw [pow_succ,parity_mul,ih,Nat.cast_succ]
    ring

private theorem torsion_sign (u : NumberField.Units.torsion K) :
    (u:Oˣ)=1 ∨ (u:Oˣ)= -1 := by
  by_cases! hc : 2 < orderOf (u:Oˣ)
  · have C : orderOf (u.1:K)=orderOf (u:Oˣ) := by
      change orderOf ((algebraMap O K) ((u:Oˣ):O)) = _
      exact (orderOf_injective (algebraMap O K).toMonoidHom
        (RingOfIntegers.coe_injective (K:=K)) ((u:Oˣ):O)).trans orderOf_units
    have H := NumberField.InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt
      (C ▸ hc) (IsPrimitiveRoot.orderOf (u.1:K))
    rw [real_places] at H
    omega
  · interval_cases h : orderOf (u:Oˣ)
    · have hp := orderOf_pos_iff.2 ((CommGroup.mem_torsion u.1).1 u.2)
      omega
    · exact Or.inl (orderOf_eq_one_iff.1 h)
    · rw [←orderOf_units,CharP.orderOf_eq_two_iff 0 (by decide)] at h
      simp [←Units.val_inj,Units.val_neg,Units.val_one,h]

private theorem sign_square_of_zero (u : Oˣ) (U : parity u=0) :
    ∃ (a : Fin 2) (z : Oˣ), u=(-1:Oˣ)^a.val*z^2 := by
  let t := (decomposition u).1
  let f := (decomposition u).2
  have F : u=(t:Oˣ)*∏ i, NumberField.Units.fundSystem K i ^ f i := decomposition_eq u
  have even (i : Fin (NumberField.Units.rank K)) : Even (f i) := by
    obtain ⟨j,rfl⟩ := rankIndex.surjective i
    have E := congrFun U j
    change (exponent u j:ZMod 2)=0 at E
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at E
    exact even_iff_two_dvd.mpr E
  choose h he using even
  let z : Oˣ := ∏ i, NumberField.Units.fundSystem K i ^ h i
  have Z : u=(t:Oˣ)*z^2 := by
    rw [F]
    dsimp only [z]
    rw [←Finset.prod_pow]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [he,zpow_add,pow_two]
  rcases torsion_sign t with T|T
  · exact ⟨0,z,by simpa [T] using Z⟩
  · exact ⟨1,z,by simpa [T] using Z⟩

private def thetaUnit : Oˣ := units_named.2.1.unit
private def etaUnit : Oˣ := units_named.2.2.unit

@[simp] private theorem thetaUnit_val : (thetaUnit:O)=thetaInt := units_named.2.1.unit_spec
@[simp] private theorem etaUnit_val : (etaUnit:O)=eta := units_named.2.2.unit_spec

private def parityTable : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun i => ![parity thetaUnit i,parity etaUnit i]

private theorem parityTable_mul (v : Fin 2 → ZMod 2) :
    parityTable *ᵥ v = parity (thetaUnit^(v 0).val*etaUnit^(v 1).val) := by
  funext i
  simp [parityTable,Matrix.mulVec,dotProduct,Fin.sum_univ_two,parity_mul,parity_pow]
  ring

private theorem parityTable_invertible : IsUnit parityTable.det := by
  apply isUnit_iff_ne_zero.mpr
  intro D
  obtain ⟨v,V0,V⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr D
  rw [parityTable_mul] at V
  obtain ⟨a,z,Z⟩ := sign_square_of_zero _ V
  let b : Fin 2 := ⟨(v 0).val,ZMod.val_lt _⟩
  let c : Fin 2 := ⟨(v 1).val,ZMod.val_lt _⟩
  have T : thetaInt^b.val*eta^c.val=(-1:O)^a.val*(z:O)^2 := by
    simpa [b,c] using congrArg (fun t : Oˣ => (t:O)) Z
  have S : ((-1:O)^a.val)^2=1 := by
    rw [←pow_mul,Nat.mul_comm,pow_mul]
    norm_num
  have Q : (-1:O)^a.val*thetaInt^b.val*eta^c.val=(z:O)^2 := by
    rw [mul_assoc,T,←mul_assoc,←pow_two,S,one_mul]
  obtain ⟨_,B,C⟩ := named_unit_mask_square Q
  apply V0
  funext j
  apply (ZMod.val_eq_zero _).mp
  fin_cases j
  · exact B
  · exact C

/-- Every global unit has a representative in the eight named squareclasses. -/
theorem named_unit_classes (u : Oˣ) :
    ∃ (a b c : Fin 2) (z : Oˣ), (u:O)=(-1:O)^a.val*thetaInt^b.val*eta^c.val*(z:O)^2 := by
  let v := parityTable⁻¹ *ᵥ parity u
  have V : parityTable *ᵥ v=parity u := by
    dsimp only [v]
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ parityTable_invertible,Matrix.one_mulVec]
  let b : Fin 2 := ⟨(v 0).val,ZMod.val_lt _⟩
  let c : Fin 2 := ⟨(v 1).val,ZMod.val_lt _⟩
  let m := thetaUnit^b.val*etaUnit^c.val
  have M : parity m=parity u := (parityTable_mul v).symm.trans V
  have Q : parity (u/m)=0 := by
    funext j
    rw [parity_div,congrFun M j,sub_self]
    rfl
  obtain ⟨a,z,Z⟩ := sign_square_of_zero _ Q
  have U : u=((-1:Oˣ)^a.val*z^2)*m := by rw [←Z,div_mul_cancel]
  refine ⟨a,b,c,z,?_⟩
  have H := congrArg (fun w : Oˣ => (w:O)) U
  simp only [Units.val_mul,Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one,
    m,thetaUnit_val,etaUnit_val] at H
  rw [H]
  ring

/-- An integral principal ideal whose only possible odd factors are the
two dyadic primes gives exactly the global squareclass list. -/
theorem square_ideal_classes {beta : O} {J : Ideal O} (d : Fin 2)
    (E : Ideal.span {beta}=(Ideal.span {piOne*piTwo})^d.val*J^2) :
    ∃ (a b c : Fin 2) (z : O),
      beta=(-1:O)^a.val*thetaInt^b.val*eta^c.val*(piOne*piTwo)^d.val*z^2 := by
  letI : IsPrincipalIdealRing O := pid
  obtain ⟨x,X⟩ := IsPrincipalIdealRing.principal J
  rw [X,Ideal.submodule_span_eq,Ideal.span_singleton_pow,Ideal.span_singleton_pow,
    Ideal.span_singleton_mul_span_singleton] at E
  obtain ⟨u,U⟩ := (Ideal.span_singleton_eq_span_singleton.mp E).symm
  obtain ⟨a,b,c,v,V⟩ := named_unit_classes u
  refine ⟨a,b,c,(v:O)*x,?_⟩
  rw [←U,V]
  ring

#print axioms named_unit_classes
#print axioms square_ideal_classes
end
end MixedQuarticOrder
