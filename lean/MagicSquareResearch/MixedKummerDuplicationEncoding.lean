import MagicSquareResearch.MixedKummerDuplicationSparse
import MagicSquareResearch.MixedKummerDuplicationForms
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! The integer coefficient identities are checked before evaluating in any ring. -/
namespace MagicSquareCenter.MixedKummerDuplication
open Sparse
noncomputable section

def list0 : Poly := [⟨⟨4,0,0,0⟩,-64⟩,
  ⟨⟨3,1,0,0⟩,8⟩,
  ⟨⟨3,0,0,1⟩,504⟩,
  ⟨⟨2,1,1,0⟩,-504⟩,
  ⟨⟨2,0,2,0⟩,128⟩,
  ⟨⟨2,0,1,1⟩,-8⟩,
  ⟨⟨2,0,0,2⟩,320⟩,
  ⟨⟨1,2,0,1⟩,-4⟩,
  ⟨⟨1,1,2,0⟩,-8⟩,
  ⟨⟨1,1,1,1⟩,-640⟩,
  ⟨⟨1,0,2,1⟩,-504⟩,
  ⟨⟨1,0,0,3⟩,4⟩,
  ⟨⟨0,3,1,0⟩,4⟩,
  ⟨⟨0,2,2,0⟩,320⟩,
  ⟨⟨0,1,3,0⟩,504⟩,
  ⟨⟨0,1,1,2⟩,-4⟩,
  ⟨⟨0,0,4,0⟩,-64⟩,
  ⟨⟨0,0,3,1⟩,8⟩]

def list1 : Poly := [⟨⟨4,0,0,0⟩,126⟩,
  ⟨⟨3,0,1,0⟩,-95240⟩,
  ⟨⟨2,2,0,0⟩,4⟩,
  ⟨⟨2,1,1,0⟩,25472⟩,
  ⟨⟨2,1,0,1⟩,252⟩,
  ⟨⟨2,0,2,0⟩,13332212⟩,
  ⟨⟨2,0,1,1⟩,-121216⟩,
  ⟨⟨2,0,0,2⟩,4⟩,
  ⟨⟨1,2,1,0⟩,-1008⟩,
  ⟨⟨1,2,0,1⟩,-128⟩,
  ⟨⟨1,1,2,0⟩,-121216⟩,
  ⟨⟨1,1,1,1⟩,-179224⟩,
  ⟨⟨1,1,0,2⟩,640⟩,
  ⟨⟨1,0,3,0⟩,-95240⟩,
  ⟨⟨1,0,2,1⟩,25472⟩,
  ⟨⟨1,0,1,2⟩,-1008⟩,
  ⟨⟨0,3,0,1⟩,4⟩,
  ⟨⟨0,2,2,0⟩,4⟩,
  ⟨⟨0,2,1,1⟩,640⟩,
  ⟨⟨0,2,0,2⟩,630⟩,
  ⟨⟨0,1,2,1⟩,252⟩,
  ⟨⟨0,1,1,2⟩,-128⟩,
  ⟨⟨0,1,0,3⟩,4⟩,
  ⟨⟨0,0,4,0⟩,126⟩,
  ⟨⟨0,0,2,2⟩,4⟩]

def list2 : Poly := [⟨⟨4,0,0,0⟩,320⟩,
  ⟨⟨3,1,0,0⟩,504⟩,
  ⟨⟨3,0,0,1⟩,8⟩,
  ⟨⟨2,2,0,0⟩,-64⟩,
  ⟨⟨2,1,1,0⟩,-8⟩,
  ⟨⟨2,0,2,0⟩,-640⟩,
  ⟨⟨2,0,1,1⟩,-504⟩,
  ⟨⟨1,3,0,0⟩,4⟩,
  ⟨⟨1,1,2,0⟩,-504⟩,
  ⟨⟨1,1,1,1⟩,128⟩,
  ⟨⟨1,1,0,2⟩,-4⟩,
  ⟨⟨1,0,2,1⟩,-8⟩,
  ⟨⟨0,2,1,1⟩,-4⟩,
  ⟨⟨0,1,3,0⟩,8⟩,
  ⟨⟨0,0,4,0⟩,320⟩,
  ⟨⟨0,0,3,1⟩,504⟩,
  ⟨⟨0,0,2,2⟩,-64⟩,
  ⟨⟨0,0,1,3⟩,4⟩]

def list3 : Poly := [⟨⟨4,0,0,0⟩,20994⟩,
  ⟨⟨3,1,0,0⟩,-640⟩,
  ⟨⟨3,0,1,0⟩,-504⟩,
  ⟨⟨3,0,0,1⟩,128⟩,
  ⟨⟨2,2,0,0⟩,-252⟩,
  ⟨⟨2,1,0,1⟩,-12⟩,
  ⟨⟨2,0,2,0⟩,12⟩,
  ⟨⟨2,0,0,2⟩,-252⟩,
  ⟨⟨1,1,1,1⟩,504⟩,
  ⟨⟨1,0,3,0⟩,-504⟩,
  ⟨⟨0,4,0,0⟩,1⟩,
  ⟨⟨0,2,2,0⟩,-252⟩,
  ⟨⟨0,1,3,0⟩,128⟩,
  ⟨⟨0,1,2,1⟩,-12⟩,
  ⟨⟨0,0,4,0⟩,20994⟩,
  ⟨⟨0,0,3,1⟩,-640⟩,
  ⟨⟨0,0,2,2⟩,-252⟩,
  ⟨⟨0,0,0,4⟩,1⟩]

def list4 : Poly := [⟨⟨4,0,0,0⟩,1⟩,
  ⟨⟨3,0,1,0⟩,-252⟩,
  ⟨⟨2,1,1,0⟩,64⟩,
  ⟨⟨2,1,0,1⟩,-2⟩,
  ⟨⟨2,0,2,0⟩,20998⟩,
  ⟨⟨2,0,1,1⟩,-320⟩,
  ⟨⟨1,2,1,0⟩,-4⟩,
  ⟨⟨1,1,2,0⟩,-320⟩,
  ⟨⟨1,1,1,1⟩,-252⟩,
  ⟨⟨1,0,3,0⟩,-252⟩,
  ⟨⟨1,0,2,1⟩,64⟩,
  ⟨⟨1,0,1,2⟩,-4⟩,
  ⟨⟨0,2,0,2⟩,1⟩,
  ⟨⟨0,1,2,1⟩,-2⟩,
  ⟨⟨0,0,4,0⟩,1⟩]

def certificate (col : Fin 5 → Poly) (i : Fin 4) (den : ℤ) : Poly :=
  mul (col 0) list0 ++ mul (col 1) list1 ++ mul (col 2) list2 ++ mul (col 3) list3 ++
  mul (col 4) list4 ++ [⟨(![⟨8,0,0,0⟩,⟨0,8,0,0⟩,⟨0,0,8,0⟩,⟨0,0,0,8⟩] : Fin 4 → Power) i,-den⟩]

def degFour (t : Term) := decide (t.power.a+t.power.b+t.power.c+t.power.d=4)
def encoded (s : Poly) : MvPolynomial (Fin 4) ℚ := Sparse.eval MvPolynomial.X s

theorem encoded_eval (v : Fin 4 → ℚ) (s : Poly) :
    (encoded s).eval v=Sparse.eval v s := by
  induction s with
  | nil => simp [encoded]
  | cons h t ih =>
    change (MvPolynomial.eval v) (value _ h+encoded t)=_
    rw [map_add,ih,eval_cons]
    simp [value,mon,map_intCast]

theorem encoded_homogeneous {s : Poly} (h : s.all degFour=true) : (encoded s).IsHomogeneous 4 := by
  induction s with
  | nil => exact MvPolynomial.isHomogeneous_zero _ _ _
  | cons t s ih =>
    have H : degFour t=true ∧ s.all degFour=true := by simpa using h
    change (value _ t+encoded s).IsHomogeneous 4
    refine MvPolynomial.IsHomogeneous.add ?_ (ih H.2)
    have E : t.power.a+t.power.b+t.power.c+t.power.d=4 := of_decide_eq_true H.1
    have A := MvPolynomial.isHomogeneous_X_pow (R:=ℚ) (0:Fin 4) t.power.a
    have B := A.mul (MvPolynomial.isHomogeneous_X_pow 1 t.power.b)
    have C := B.mul (MvPolynomial.isHomogeneous_X_pow 2 t.power.c)
    have D := (C.mul (MvPolynomial.isHomogeneous_X_pow 3 t.power.d)).C_mul (t.coefficient:ℚ)
    simpa only [value,mon,map_intCast,E] using D

theorem lists_eval {R : Type*} [CommRing R] (v : Fin 4 → R) :
    Sparse.eval v list0=delta v 0 ∧ Sparse.eval v list1=delta v 1 ∧
    Sparse.eval v list2=delta v 2 ∧ Sparse.eval v list3=delta v 3 ∧
    Sparse.eval v list4=surface (v 0) (v 1) (v 2) (v 3) := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    simp [list0,list1,list2,list3,list4,delta,delta1,delta2,delta3,delta4,surface,value,mon] <;> ring

/-- All four specialized duplication forms are homogeneous of degree four. -/
theorem forms_homogeneous (i : Fin 4) : (form i).IsHomogeneous 4 := by
  obtain ⟨A,B,C,D,_⟩ := lists_eval (MvPolynomial.X : Fin 4 → MvPolynomial (Fin 4) ℚ)
  fin_cases i
  · change (form 0).IsHomogeneous 4
    rw [show form 0=encoded list0 from A.symm]; apply encoded_homogeneous; decide +kernel
  · change (form 1).IsHomogeneous 4
    rw [show form 1=encoded list1 from B.symm]; apply encoded_homogeneous; decide +kernel
  · change (form 2).IsHomogeneous 4
    rw [show form 2=encoded list2 from C.symm]; apply encoded_homogeneous; decide +kernel
  · change (form 3).IsHomogeneous 4
    rw [show form 3=encoded list3 from D.symm]; apply encoded_homogeneous; decide +kernel

theorem column_identity {col : Fin 5 → Poly} {i : Fin 4} {den : ℤ}
    (H : zeroTest (certificate col i den)=true) {R : Type*} [CommRing R] (v : Fin 4 → R) :
    (Sparse.eval v (col 0))*delta v 0+(Sparse.eval v (col 1))*delta v 1+
    (Sparse.eval v (col 2))*delta v 2+(Sparse.eval v (col 3))*delta v 3+
    (Sparse.eval v (col 4))*surface (v 0) (v 1) (v 2) (v 3)=(den:R)*v i^8 := by
  obtain ⟨A,B,C,D,F⟩ := lists_eval v
  have E := sound v _ H
  simp only [certificate,eval_append,eval_mul,eval_cons,eval_nil,add_zero,A,B,C,D,F] at E
  fin_cases i <;> simp [value,mon] at E ⊢ <;> linear_combination E

#print axioms column_identity
end
end MagicSquareCenter.MixedKummerDuplication
