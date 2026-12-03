import MagicSquareResearch.MixedDyadicSquareclass

/-! Equality with the previously constructed localRows in the original squareclass groups. -/
namespace MagicSquareCenter.MixedDyadicSquareclass
open MixedDyadicDivisors
noncomputable section

private theorem named_ne (i : Fin 4) : named i≠0 := by
  have nz {x : MixedQuarticOrder.O} (H : x≠0) : (x:MixedQuarticOrder.K)≠0 :=
    fun h => H (NumberField.RingOfIntegers.coe_injective h)
  have p1 : MixedQuarticOrder.piOne≠0 := by
    intro h; have H := MixedQuarticOrder.norms_dyadic.1; rw [h] at H; norm_num at H
  have p2 : MixedQuarticOrder.piTwo≠0 := by
    intro h; have H := MixedQuarticOrder.norms_dyadic.2; rw [h] at H; norm_num at H
  fin_cases i
  · exact neg_ne_zero.mpr one_ne_zero
  · exact nz MixedQuarticOrder.units_named.2.1.ne_zero
  · exact nz MixedQuarticOrder.units_named.2.2.ne_zero
  · exact mul_ne_zero (nz p1) (nz p2)

private def globalUnit (f : Factors) (o : Bool) (i : Fin 4) : (Local f o)ˣ :=
  Units.mk0 _ ((map_ne_zero (globalEval f o)).mpr (named_ne i))

private def localUnit (f : Factors) (o : Bool) (i : Fin 4) : (Local f o)ˣ :=
  Units.mk0 _ (rowValues_ne_zero f (z:=root f o) (by simp [curve,root_rel]) i)

private def cls {E : Type*} [Field E] : Eˣ →* SquareClasses E := QuotientGroup.mk' _

private theorem class_iff {E : Type*} [Field E] (a b : Eˣ) :
    cls a=cls b ↔ IsSquare ((a:E)*(b:E)) := by
  change ((a : Eˣ ⧸ (powMonoidHom (α:=Eˣ) 2).range))=b ↔ _
  rw [QuotientGroup.eq_iff_div_mem]
  constructor
  · rintro ⟨s,S⟩
    have H := congrArg Units.val S
    rw [Units.val_div_eq_div_val] at H
    change (s:E)^2=(a:E)/(b:E) at H
    rw [eq_div_iff b.ne_zero] at H
    exact (isSquare_iff_exists_sq _).mpr ⟨(s:E)*b,by linear_combination -(b:E)*H⟩
  · intro h
    obtain ⟨s,H⟩ := h.exists_sq
    have hs : s≠0 := by intro e; rw [e,zero_pow (by decide)] at H; exact (mul_ne_zero a.ne_zero b.ne_zero) H
    refine ⟨Units.mk0 (s/(b:E)) (div_ne_zero hs b.ne_zero),?_⟩
    apply Units.ext
    rw [Units.val_div_eq_div_val]
    change (s/(b:E))^2=(a:E)/(b:E)
    field_simp [b.ne_zero]
    linear_combination -H

private theorem map_choose {A B' : Type*} [Monoid A] [Monoid B']
    (φ : A →* B') (n : Fin 16) (v : Fin 4 → A) :
    φ (choose4 n v)=choose4 n (fun i => φ (v i)) := by
  simp [choose4,map_mul,apply_ite φ,map_one]

private theorem class_compare (f : Factors) (o : Bool) (g l : Fin 16) :
    choose4 g (fun i => cls (globalUnit f o i))=choose4 l (fun i => cls (localUnit f o i)) ↔
    IsSquare (choose4 g (fun i => globalEval f o (named i))*choose4 l (rowValues f (root f o))) := by
  rw [←map_choose cls,←map_choose cls,class_iff]
  change IsSquare ((Units.coeHom _ (choose4 g (globalUnit f o)))*(Units.coeHom _ (choose4 l (localUnit f o)))) ↔ _
  rw [map_choose,map_choose]; rfl

abbrev LocalClasses (f : Factors) := SquareClasses Q × SquareClasses (AdjoinRoot f.G) × SquareClasses (AdjoinRoot f.F)
def globalRows (f : Factors) (i : Fin 4) : LocalClasses f :=
  (1,cls (globalUnit f false i),cls (globalUnit f true i))

private theorem fst_pick {A B' : Type*} [Monoid A] [Monoid B'] (n : Fin 16) (v : Fin 4 → A × B') :
    (choose4 n v).1=choose4 n (fun i => (v i).1) := map_choose (MonoidHom.fst A B') n v
private theorem snd_pick {A B' : Type*} [Monoid A] [Monoid B'] (n : Fin 16) (v : Fin 4 → A × B') :
    (choose4 n v).2=choose4 n (fun i => (v i).2) := map_choose (MonoidHom.snd A B') n v

theorem rows_iff (f : Factors) (g l : Fin 16) :
    choose4 g (globalRows f)=choose4 l f.localRows ↔ maskMatch g l=true := by
  apply Iff.trans ?_ (compatible_iff f g l)
  have F0 (i : Fin 4) : (f.localRows i).2.1=cls (localUnit f false i) := rfl
  have F1 (i : Fin 4) : (f.localRows i).2.2=cls (localUnit f true i) := rfl
  simp only [Prod.ext_iff,fst_pick,snd_pick,globalRows,F0,F1,f.rational_component]
  have allOne {A : Type} [Monoid A] (n : Fin 16) : choose4 n (fun _ => (1:A))=1 := by
    simp only [choose4,ite_self,one_mul]
  have all1 (n : Fin 16) : choose4 n (fun _ => (1:SquareClasses Q))=1 :=
    allOne (A:=SquareClasses Q) n
  simp only [all1,true_and,eq_self]
  constructor
  · rintro ⟨a,b⟩ o
    cases o
    · exact (class_compare f false g l).mp a
    · exact (class_compare f true g l).mp b
  · intro h
    exact ⟨(class_compare f false g l).mpr (h false),(class_compare f true g l).mpr (h true)⟩

theorem masks_before_real (f : Factors) (g : Fin 16) :
    (∃ l, choose4 g (globalRows f)=choose4 l f.localRows) ↔ g.val<8 := by
  simpa only [rows_iff,compatible_iff] using global_masks f g

theorem local_basis_independent (f : Factors) (l : Fin 16) :
    choose4 l f.localRows=1 ↔ l=0 := by
  have H := rows_iff f 0 l
  have eq : choose4 0 (globalRows f)=1 := by simp [choose4]
  rw [eq] at H
  exact (Iff.trans eq_comm H).trans ((compatible_iff f 0 l).symm.trans (local_independent f l))

#print axioms rows_iff
#print axioms masks_before_real
#print axioms local_basis_independent
end
end MagicSquareCenter.MixedDyadicSquareclass
