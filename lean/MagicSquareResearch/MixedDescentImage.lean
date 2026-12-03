import Mathlib.GroupTheory.IndexNSmul
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Tactic

/-! The finite local squareclass test and its implication for additive
logarithms on the Mordell-Weil group of the mixed genus-two model. -/
namespace MagicSquareCenter.MixedDescentImage

/-- Input bits are ordered as in the two-descent certificate. The four
positions of a mask select the four given squareclasses. -/
private def combine (m : BitVec 4) (a b c d : BitVec 11) : BitVec 11 :=
  (if m.getLsbD 0 then a else 0) ^^^ (if m.getLsbD 1 then b else 0) ^^^
  (if m.getLsbD 2 then c else 0) ^^^ (if m.getLsbD 3 then d else 0)

def dyadicImage (m : BitVec 4) : BitVec 11 :=
  combine m 0b00000010011 0b00000000010 0b00000000011 0b00001000011

def globalImage (m : BitVec 4) : BitVec 11 :=
  combine m 0b00000000010 0b00000010001 0b00001010010 0b00010101111

/-- After imposing the local dyadic test and positivity at the real
embeddings, four global masks remain. Their dyadic images distinguish all four. -/
theorem admissible_masks : ∀ m : BitVec 4,
    ((∃ l, dyadicImage l=globalImage m) ∧
      (m.getLsbD 3=false → m.getLsbD 0=m.getLsbD 1)) ↔
    m=0 ∨ m=3 ∨ m=4 ∨ m=7 := by decide +kernel

theorem dyadic_certificate :
    Function.Injective dyadicImage ∧ Function.Injective globalImage ∧
    globalImage 3=0b00000010011 ∧ globalImage 4=0b00001010010 := by
  have pairs : ∀ a b : BitVec 4, (dyadicImage a=dyadicImage b → a=b) ∧
      (globalImage a=globalImage b → a=b) := by decide +kernel
  exact ⟨fun _ _ h => (pairs _ _).1 h,fun _ _ h => (pairs _ _).2 h,rfl,rfl⟩

/-- For this estimate it suffices to supply a local representative for every
class and the sign relation after the fourth generator disappears. -/
structure KummerData (J : Type*) [AddCommGroup J] (T P : J) where
  mask : J → BitVec 4
  add : ∀ x y, mask (x+y)=mask x ^^^ mask y
  doubles : ∀ x, mask x=0 → ∃ z, x=2 • z
  localImage : ∀ x, ∃ l, dyadicImage l=globalImage (mask x)
  realSign : ∀ x, (mask x).getLsbD 3=false → (mask x).getLsbD 0=(mask x).getLsbD 1
  torsionImage : globalImage (mask T)=0b00000010011
  pointImage : globalImage (mask P)=0b00001010010

variable {J : Type*} [AddCommGroup J] {T P : J}

theorem four_cosets (C : KummerData J T P) (x : J) :
    ∃ z : J, x=2 • z ∨ x=T+2 • z ∨ x=P+2 • z ∨ x=(T+P)+2 • z := by
  obtain ⟨_,inj,t,p⟩ := dyadic_certificate
  have t' := inj (C.torsionImage.trans t.symm)
  have p' := inj (C.pointImage.trans p.symm)
  have same {u v : J} (h : C.mask u=C.mask v) : ∃ z, u=v+2 • z := by
    have H := C.add (u-v) v
    rw [sub_add_cancel,h] at H
    have cancel : ∀ a b : BitVec 4, b=a ^^^ b → a=0 := by decide +kernel
    have E := cancel _ _ H
    obtain ⟨z,hz⟩ := C.doubles _ E
    exact ⟨z,by rw [←hz]; abel⟩
  rcases (admissible_masks (C.mask x)).mp ⟨C.localImage x,C.realSign x⟩ with H|H|H|H
  · obtain ⟨z,E⟩ := C.doubles x H
    exact ⟨z,Or.inl E⟩
  · obtain ⟨z,E⟩ := same (H.trans t'.symm)
    exact ⟨z,Or.inr (Or.inl E)⟩
  · obtain ⟨z,E⟩ := same (H.trans p'.symm)
    exact ⟨z,Or.inr (Or.inr (Or.inl E))⟩
  · have V : C.mask (T+P)=7 := by rw [C.add,t',p']; decide
    obtain ⟨z,E⟩ := same (H.trans V.symm)
    exact ⟨z,Or.inr (Or.inr (Or.inr E))⟩

/-- An additive map from a finitely generated group to a characteristic-zero
field vanishes if its image is divisible by two. -/
private theorem vanish_of_halves {F : Type*} [Field F] [CharZero F] [Module.Finite ℤ J]
    (f : J →+ F) (halves : ∀ x, ∃ z, f x=2 • f z) (x : J) : f x=0 := by
  let A := f.toIntLinearMap.range
  have : Module.Finite ℤ A := Module.Finite.of_surjective f.toIntLinearMap.rangeRestrict
    (by rintro ⟨y, x, rfl⟩; exact ⟨x, rfl⟩)
  have : Module.Free ℤ A := Module.free_of_finite_type_torsion_free'
  have sur : Function.Surjective (nsmulAddMonoidHom (α:=A) 2) := by
    intro v
    obtain ⟨y,hy⟩ := v.property
    obtain ⟨z,hz⟩ := halves y
    refine ⟨⟨f z,⟨z,rfl⟩⟩,Subtype.ext ?_⟩
    exact hz.symm.trans hy
  have E := AddSubgroup.index_range_nsmul A 2
  rw [AddMonoidHom.range_eq_top_of_surjective _ sur,AddSubgroup.index_top] at E
  have dim : Module.finrank ℤ A=0 := by
    cases n : Module.finrank ℤ A with
    | zero => rfl
    | succ k => rw [n,pow_succ] at E; omega
  have : Subsingleton A := (Module.finrank_zero_iff (R:=ℤ)).mp dim
  have zero := Subsingleton.elim (⟨f x,⟨x,rfl⟩⟩:A) 0
  exact congrArg Subtype.val zero

/-- A logarithm of the rational group is contained in the line of the
tested divisor. The field can be the 7-adic field. -/
theorem log_line [Module.Finite ℤ J] (C : KummerData J T P) (T2 : 2 • T=0)
    {F : Type*} [Field F] [CharZero F] (u v : J →+ F) (x : J) :
    u P*v x-v P*u x=0 := by
  let f : J →+ F :=
    { toFun := fun y => u P*v y-v P*u y
      map_zero' := by simp
      map_add' := by intro a b; simp only [map_add]; ring }
  have fp : f P=0 := by dsimp [f]; ring
  have ft : f T=0 := by
    have z := congrArg f T2
    simpa [two_nsmul] using z
  apply vanish_of_halves f _ x
  intro y
  obtain ⟨z,H⟩ := four_cosets C y
  exact ⟨z,by rcases H with h|h|h|h <;> simp only [h,map_add,map_nsmul,ft,fp,zero_add,add_zero]⟩

/-- The actual abelian logarithm can be given only on the kernel of finite
reduction. Its components there are collinear with any computed multiple
of the test divisor that reduces to zero. -/
theorem reduction_log_line [Module.Finite ℤ J] (C : KummerData J T P) (T2 : 2 • T=0)
    {G : Type*} [AddCommGroup G] [Finite G] (red : J →+ G)
    {F : Type*} [Field F] [CharZero F] (u v : red.ker →+ F)
    (d x : red.ker) {n : ℕ} (hd : (d:J)=n • P) : u d*v x-v d*u x=0 := by
  let m := Nat.card G
  let intoKer : J →+ red.ker :=
    { toFun := fun y => ⟨m • y,by change red (m • y)=0; rw [map_nsmul]; exact card_nsmul_eq_zero'⟩
      map_zero' := Subtype.ext (nsmul_zero m)
      map_add' := fun a b => Subtype.ext (nsmul_add a b m) }
  let U := u.comp intoKer
  let V := v.comp intoKer
  have H := log_line C T2 U V (x:J)
  have E : U (d:J)*V (x:J)-V (d:J)*U (x:J)=0 := by
    rw [hd,map_nsmul,map_nsmul,nsmul_eq_mul,nsmul_eq_mul]
    linear_combination (n:F)*H
  have inside (y : red.ker) : intoKer (y:J)=m • y := Subtype.ext rfl
  change u (intoKer d)*v (intoKer x)-v (intoKer d)*u (intoKer x)=0 at E
  simp only [inside,map_nsmul,nsmul_eq_mul] at E
  have nz : (m:F)≠0 := by exact_mod_cast (Nat.card_pos (α:=G)).ne'
  apply mul_left_cancel₀ (pow_ne_zero 2 nz)
  rw [mul_zero]
  linear_combination E

#print axioms reduction_log_line

#print axioms admissible_masks
#print axioms four_cosets
#print axioms log_line
end MagicSquareCenter.MixedDescentImage
