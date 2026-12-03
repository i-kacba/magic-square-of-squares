import MagicSquareResearch.MixedDyadicSquareclassFinite
import MagicSquareResearch.MixedDyadicSquareclassEvaluation

/-! The kernel-checked dyadic comparison in the two exact local fields. -/
namespace MagicSquareCenter.MixedDyadicSquareclass
open MixedDyadicDivisors
open scoped QuadraticAlgebra
noncomputable section

private def Rel {E : Type*} [Field E] (a b : E) := ∃ s : E, s≠0 ∧ a=b*s^2
private theorem rel_one {E : Type*} [Field E] : Rel (1:E) 1 := ⟨1,one_ne_zero,by simp⟩
private theorem rel_mul {E : Type*} [Field E] {a b c d : E} (h : Rel a b) (k : Rel c d) :
    Rel (a*c) (b*d) := by
  obtain ⟨s,S,A⟩ := h; obtain ⟨t,T,B'⟩ := k
  exact ⟨s*t,mul_ne_zero S T,by rw [A,B']; ring⟩

private theorem rel_choose {E : Type*} [Field E] {v w : Fin 4 → E} (H : ∀ i, Rel (v i) (w i))
    (n : Fin 16) : Rel (choose4 n v) (choose4 n w) := by
  have K (a : ℕ) (i : Fin 4) : Rel (if n.val.testBit a then v i else 1)
      (if n.val.testBit a then w i else 1) := by split <;> first | exact H i | exact rel_one
  exact rel_mul (rel_mul (rel_mul (K 0 0) (K 1 1)) (K 2 2)) (K 3 3)

private theorem rel_combined {E : Type*} [Field E] {v w : Fin 9 → E} (H : ∀ i, Rel (v i) (w i))
    (g l : Fin 16) : Rel (combined v g l) (combined w g l) := by
  apply rel_mul
  · apply rel_choose
    intro i; fin_cases i <;> first | exact H _ | exact rel_mul (H 7) (H 8)
  · apply rel_choose
    intro i; fin_cases i <;> exact H _

private theorem rel_square {E : Type*} [Field E] {a b : E} (H : Rel a b) :
    IsSquare a ↔ IsSquare b := by
  obtain ⟨s,S,h⟩ := H
  rw [h]
  constructor
  · intro U
    obtain ⟨q,Q'⟩ := U.exists_sq
    apply (isSquare_iff_exists_sq _).mpr
    exact ⟨q/s,by field_simp [S]; linear_combination Q'⟩
  · exact fun h => h.mul (IsSquare.sq _)

private def rebase {R : Type*} [CommRing R] {a b : R} (e : a=b) : B a ≃+* B b :=
  e ▸ RingEquiv.refl _

private theorem rebase_coords {R : Type*} [CommRing R] {a b : R} (e : a=b) (u : B a) :
    (rebase e u).re=u.re ∧ (rebase e u).im=u.im := by subst b; exact ⟨rfl,rfl⟩

theorem Chart.rad_residue {f : Factors} {own : Bool} (C : Chart f own) : mod8 C.m=m8 own := by
  obtain ⟨t,T⟩ := C.mNear
  rw [T,map_add,map_natCast,map_mul,map_ofNat,show (256:ZMod 8)=0 by decide,zero_mul,add_zero]
  cases own <;> decide

theorem component_test (f : Factors) (own : Bool) (g l : Fin 16) :
    IsSquare (combined (atoms f own) g l) ↔ passes own (smallProduct own g l)=true := by
  obtain ⟨C⟩ := chart_exists f own
  obtain ⟨t,T⟩ := C.integral_reps
  let w := combined t g l
  have H (i : Fin 9) : Rel (atoms f own i) (C.intMap (t i)) := by
    have N := C.normalized (T i).1
    have nz : (denomFactor own i:Local f own)≠0 := by
      unfold denomFactor; split_ifs <;> norm_num
    have non := C.numer_nonzero i
    refine ⟨(denomFactor own i:Local f own)/numerFactor own C.j i,div_ne_zero nz non,?_⟩
    field_simp [non]; linear_combination N
  have both := rel_combined H g l
  have mapped : C.intMap w=combined (fun i => C.intMap (t i)) g l := map_combined C.intMap.toMonoidHom t g l
  rw [←mapped] at both
  have fieldEq : IsSquare (C.intMap w) ↔ IsSquare (base inc C.m w) := by
    change IsSquare (C.equiv.symm _) ↔ _
    exact ⟨fun h => by simpa using h.map C.equiv,fun h => h.map C.equiv.symm⟩
  rw [rel_square both,fieldEq]
  let e := rebase C.rad_residue
  let ρ := e.toRingHom.comp (base mod8 C.m)
  have codes (i : Fin 9) : ρ (t i)=certAtom own i := by
    have E := rebase_coords C.rad_residue (base mod8 C.m (t i))
    exact QuadraticAlgebra.ext (E.1.trans (T i).2.1) (E.2.trans (T i).2.2)
  have code : e (base mod8 C.m w)=smallProduct own g l := by
    change ρ (combined t g l)=_
    calc
      _ = combined (fun i => ρ (t i)) g l := map_combined ρ.toMonoidHom t g l
      _ = _ := by rw [funext codes,small_product]
  have M : mod8 C.m=6 ∨ mod8 C.m=7 := by rw [C.rad_residue]; cases own <;> decide
  constructor
  · intro sq
    have S := (square_reduces M w sq).map e
    rw [code] at S
    exact (square_passes _ S).resolve_right ((finite_comparison g l).2 own)
  · intro p
    have ⟨S,U⟩ := passes_square _ p
    rw [←code] at S U
    apply square_lifts
    · simpa using S.map e.symm
    · simpa using U.map e.symm.toMonoidHom

/-- Equality of squareclasses in a field is equivalent to squareness of the product.
The rational components of the local rows and the normalized global alpha are one. -/
def Compatible (f : Factors) (g l : Fin 16) : Prop :=
  ∀ o : Bool, IsSquare (choose4 g (fun i => globalEval f o (named i)) *
    choose4 l (rowValues f (root f o)))

theorem compatible_iff (f : Factors) (g l : Fin 16) :
    Compatible f g l ↔ maskMatch g l=true := by
  have each (o : Bool) : IsSquare (choose4 g (fun i => globalEval f o (named i)) *
      choose4 l (rowValues f (root f o))) ↔ passes o (smallProduct o g l)=true := by
    have G : globalPart (atoms f o)=(fun i => globalEval f o (named i)) := funext (atoms_named f o)
    have L : localPart (atoms f o)=rowValues f (root f o) := funext (atoms_rows f o)
    simpa only [combined,G,L] using component_test f o g l
  rw [←(finite_comparison g l).1,Bool.and_eq_true]
  exact ⟨fun h => ⟨(each true).mp (h true),(each false).mp (h false)⟩,
    fun ⟨a,b⟩ o => (each o).mpr (by cases o <;> assumption)⟩

theorem global_masks (f : Factors) (g : Fin 16) : (∃ l, Compatible f g l) ↔ g.val<8 := by
  simp_rw [compatible_iff]
  exact (by decide +kernel : ∀ g : Fin 16, (∃ l, maskMatch g l=true) ↔ g.val<8) g

/-- The neutral global row matches only the empty product of local generators. -/
theorem local_independent (f : Factors) (l : Fin 16) : Compatible f 0 l ↔ l=0 := by
  rw [compatible_iff]
  exact (by decide +kernel : ∀ l : Fin 16, maskMatch 0 l=true ↔ l=0) l

#print axioms component_test
#print axioms compatible_iff
#print axioms global_masks
#print axioms local_independent
end
end MagicSquareCenter.MixedDyadicSquareclass
