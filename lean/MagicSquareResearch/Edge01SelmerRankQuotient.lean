import MagicSquareResearch.Edge01SelmerRankTorsion
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic

/-! The exact affine class group needs three places modulo doubling for rank one. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01SelmerRank

open Edge01Abel
open scoped DirectSum
noncomputable section

abbrev doubles (G : Type*) [AddCommGroup G] := (nsmulAddMonoidHom (α:=G) 2).range
abbrev killedByTwo (G : Type*) [AddCommGroup G] := (nsmulAddMonoidHom (α:=G) 2).ker

private theorem finite_two_quotient_card (G : Type*) [AddCommGroup G] [Finite G] :
    Nat.card (G ⧸ doubles G)=Nat.card (killedByTwo G) := by
  let d := nsmulAddMonoidHom (α:=G) 2
  have E := Nat.card_congr (QuotientAddGroup.quotientKerEquivRange d).toEquiv
  have H := d.ker.index_mul_card
  have J := d.range.index_mul_card
  rw [AddSubgroup.index_eq_card,E] at H
  rw [AddSubgroup.index_eq_card,mul_comm] at J
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (J.trans H.symm)

private theorem rank_prod_finite (F T : Type) [AddCommGroup F] [AddCommGroup T] [Finite T] :
    Module.rank ℤ (F × T)=Module.rank ℤ F := by
  let p : F × T →ₗ[ℤ] F := LinearMap.fst ℤ F T
  have killed : p.ker ≤ Submodule.torsion ℤ (F × T) := by
    intro x hx
    have H : x.1=0 := hx
    apply (Submodule.mem_torsion_iff _).mpr
    refine ⟨⟨Nat.card T,mem_nonZeroDivisors_iff_ne_zero.mpr ?_⟩,?_⟩
    · exact_mod_cast (Nat.card_pos (α:=T)).ne'
    · rw [Submonoid.smul_def]
      apply Prod.ext
      · change (Nat.card T:ℤ) • x.1=0
        rw [H,zsmul_zero]
      · change (Nat.card T:ℤ) • x.2=0
        simpa using nsmul_card_eq_zero' x.2
  exact (rank_quotient_eq_of_le_torsion killed).symm.trans
    (p.quotKerEquivOfSurjective (fun a => ⟨(a,0),rfl⟩)).rank_eq

private theorem twice_free_ne {n : ℕ} (a : Fin n →₀ ℤ) (h : 2 • a=0) : a=0 := by
  ext i
  have E := congrArg (fun z : Fin n →₀ ℤ => z i) h
  simp only [two_nsmul,Finsupp.add_apply,Finsupp.zero_apply] at E
  simpa only [Finsupp.zero_apply] using (show a i=0 by omega)

private def four_in_torsion {n : ℕ} {T : Type} [AddCommGroup T]
    (e : DivisorClass ≃+ (Fin n →₀ ℤ) × T) : Fin 4 ↪ killedByTwo T := by
  let j (i : Fin 4) := e (fourWeierstrass i).val
  have torsion (i : Fin 4) : 2 • j i=0 := by
    have H : 2 • (fourWeierstrass i).val=0 := (fourWeierstrass i).prop
    simp only [j,←map_nsmul,H,map_zero]
  have free (i : Fin 4) : (j i).1=0 := by
    apply twice_free_ne
    have H := congrArg Prod.fst (torsion i)
    exact H
  refine ⟨fun i => ⟨(j i).2,?_⟩,?_⟩
  · have H := congrArg Prod.snd (torsion i)
    exact H
  · intro a b E
    apply fourWeierstrass.injective
    apply Subtype.ext
    apply e.injective
    exact Prod.ext (by rw [free a,free b]) (congrArg Subtype.val E)

private def liftTwo {n : ℕ} (a : Fin 2 → ZMod 2) : Fin n →₀ ℤ :=
  Finsupp.equivFunOnFinite.symm (fun i => if h : i.val<2 then (a ⟨i.val,h⟩).val else 0)

private theorem liftTwo_apply {n : ℕ} (hn : 2≤n) (a : Fin 2 → ZMod 2) (i : Fin 2) :
    liftTwo (n:=n) a ⟨i.val,i.isLt.trans_le hn⟩=(a i).val := by
  have hi : ¬1 < (i:ℕ) := by have := i.isLt; omega
  simp [liftTwo,hi]

/-- Four explicit two-torsion classes force the free rank to be at most one
as soon as the affine quotient by doubling embeds in three binary coordinates. -/
theorem rank_le_one_from_three_coordinates (fg : AddGroup.FG DivisorClass)
    (κ : (DivisorClass ⧸ doubles DivisorClass) ↪ (Fin 3 → ZMod 2)) :
    Module.rank ℤ DivisorClass≤1 := by
  classical
  let : AddGroup.FG DivisorClass := fg
  obtain ⟨n,ι,hi,p,hp,k,⟨E⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod DivisorClass
  let : Fintype ι := hi
  let T := ⨁ i : ι,ZMod (p i^k i)
  have hnz (i : ι) : NeZero (p i^k i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let (i : ι) : Fintype (ZMod (p i^k i)) := by
    let := hnz i
    infer_instance
  let : Finite T := Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  let : Fintype (T ⧸ doubles T) := Fintype.ofFinite _
  have small : n≤1 := by
    by_contra! h
    have hn : 2≤n := by omega
    have enough : 4≤Nat.card (T ⧸ doubles T) := by
      rw [finite_two_quotient_card T]
      simpa only [Nat.card_fin] using
        Nat.card_le_card_of_injective (four_in_torsion E) (four_in_torsion E).injective
    have hsize : 4≤Fintype.card (T ⧸ doubles T) :=
      (Nat.card_eq_fintype_card (α:=T ⧸ doubles T)) ▸ enough
    let t : Fin 4 ↪ (T ⧸ doubles T) :=
      (Fin.castLEEmb hsize).trans (Fintype.equivFin _).symm.toEmbedding
    choose z hz using fun a : Fin 4 => QuotientAddGroup.mk_surjective (t a)
    let f (a : (Fin 2 → ZMod 2)×Fin 4) : DivisorClass ⧸ doubles DivisorClass :=
      E.symm (liftTwo a.1,z a.2)
    have inj : Function.Injective f := by
      intro a b h
      obtain ⟨c,hc⟩ := QuotientAddGroup.eq_iff_sub_mem.mp h
      change 2 • c=E.symm (liftTwo a.1,z a.2)-E.symm (liftTwo b.1,z b.2) at hc
      have K := congrArg E hc
      simp only [map_nsmul,map_sub,AddEquiv.apply_symm_apply] at K
      apply Prod.ext
      · funext i
        let j : Fin n := ⟨i.val,i.isLt.trans_le hn⟩
        have J := congrArg (fun v : (Fin n →₀ ℤ)×T => v.1 j) K
        simp only [two_nsmul,Prod.fst_add,Prod.fst_sub,Finsupp.add_apply,Finsupp.sub_apply] at J
        have A : liftTwo a.1 j=(a.1 i).val := liftTwo_apply hn a.1 i
        have B : liftTwo b.1 j=(b.1 i).val := liftTwo_apply hn b.1 i
        rw [A,B] at J
        have ha := ZMod.val_lt (a.1 i)
        have hb := ZMod.val_lt (b.1 i)
        apply ZMod.val_injective
        omega
      · apply t.injective
        rw [←hz a.2,←hz b.2]
        apply QuotientAddGroup.eq_iff_sub_mem.mpr
        exact ⟨(E c).2,congrArg Prod.snd K⟩
    have impossible := Fintype.card_le_of_injective (κ ∘ f) (κ.injective.comp inj)
    simp [ZMod.card] at impossible
  have H : Module.rank ℤ DivisorClass=Module.rank ℤ ((Fin n →₀ ℤ)×T) := E.toIntLinearEquiv.rank_eq
  rw [H,rank_prod_finite,rank_finsupp_self',Cardinal.mk_fin]
  exact_mod_cast small

#print axioms finite_two_quotient_card
#print axioms rank_le_one_from_three_coordinates

end
end MagicSquares.Witness.EdgeSieve.Edge01SelmerRank
