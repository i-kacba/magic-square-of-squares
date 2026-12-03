import MagicSquareResearch.BinaryTraceDescent

/-! Local square-class tests for the cubic order with generator α and
relation α³ + α² + 2α + 1 = 0. -/
namespace BinaryTraceDescent

inductive SquareClass where
  | plain | theta | pi | thetaPi
  deriving DecidableEq

abbrev Coeffs (R : Type*) := R × R × R

def mulCoeffs {R : Type*} [CommRing R] (a b : Coeffs R) : Coeffs R :=
  let (u,v,w) := a
  let (r,s,t) := b
  let c₃ := v*t+w*s
  let c₄ := w*t
  (u*r-c₃+c₄, u*s+v*r-2*c₃+c₄, u*t+v*s+w*r-c₃-c₄)

def representative {R : Type*} [CommRing R] : SquareClass → Coeffs R
  | .plain => (1,0,0)
  | .theta => (1,0,1)
  | .pi => (4,2,1)
  | .thetaPi => (3,-1,2)

def squareCoeffs {R : Type*} [CommRing R] (k : SquareClass) (u v w : R) : Coeffs R :=
  mulCoeffs (representative k) (mulCoeffs (u,v,w) (u,v,w))

private theorem cast_squareCoeffs (m : ℕ) (k : SquareClass) (u v w : ℤ) :
    let a := squareCoeffs k u v w
    ((a.1 : ZMod m), (a.2.1 : ZMod m), (a.2.2 : ZMod m)) =
      squareCoeffs k (u:ZMod m) (v:ZMod m) (w:ZMod m) := by
  cases k <;> simp only [squareCoeffs, representative, mulCoeffs] <;> push_cast <;> rfl

def weightedCubic {R : Type*} [CommRing R] (d a q : R) : R :=
  a^3+d*q*(a+d*q)^2

/-- An integral representation in a specified square class. -/
def InClass (d A B : ℤ) (k : SquareClass) : Prop :=
  ∃ u v w : ℤ, squareCoeffs k u v w = (A,-d*B^2,0)

private theorem mod_class (m : ℕ) {d A B : ℤ} {k : SquareClass}
    (h : InClass d A B k) :
    ∃ u v w : ZMod m, squareCoeffs k u v w = ((A:ZMod m), -(d:ZMod m)*(B:ZMod m)^2,0) := by
  obtain ⟨u,v,w,hh⟩ := h
  refine ⟨u,v,w,?_⟩
  rw [← cast_squareCoeffs m k u v w, hh]
  push_cast
  rfl

private theorem mod_cubic (m : ℕ) {d A B C : ℤ}
    (h : C^2 = weightedCubic d A (B^2)) :
    (C:ZMod m)^2 = weightedCubic (d:ZMod m) (A:ZMod m) ((B:ZMod m)^2) := by
  simpa only [weightedCubic, Int.cast_pow, Int.cast_add, Int.cast_mul] using
    congrArg (fun z : ℤ => (z:ZMod m)) h

private def even8 (a : ZMod 8) : Prop := a=0 ∨ a=2 ∨ a=4 ∨ a=6
private instance (a : ZMod 8) : Decidable (even8 a) := inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))
private def square8 (a : ZMod 8) : Prop := a=0 ∨ a=1 ∨ a=4
private instance (a : ZMod 8) : Decidable (square8 a) := inferInstanceAs (Decidable (_ ∨ _ ∨ _))

private theorem square8_values (t : ZMod 8) : square8 (t^2) :=
  (show ∀ x : ZMod 8, square8 (x^2) by decide) t

private theorem two_dvd_of_even8 {a : ℤ} (h : even8 (a:ZMod 8)) : (2:ℤ) ∣ a := by
  have Z : (ZMod.castHom (show 2 ∣ 8 by decide) (ZMod 2)) (a:ZMod 8) = 0 := by
    rcases h with h | h | h | h <;> rw [h] <;> decide
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp (by simpa using Z)

private theorem coprime8 {A B : ℤ} (cop : IsCoprime A B) :
    ¬(even8 (A:ZMod 8) ∧ (B:ZMod 8)^2 ≠ 1) := by
  rintro ⟨a,b⟩
  have eb : even8 (B:ZMod 8) :=
    (show ∀ t : ZMod 8, t^2 ≠ 1 → even8 t by decide) _ b
  have h := (cop.of_isCoprime_of_dvd_left (two_dvd_of_even8 a)).isUnit_of_dvd (two_dvd_of_even8 eb)
  exact (by decide : ¬ (2:ℤ) ∣ 1) (isUnit_iff_dvd_one.mp h)

private def test8 (d : ZMod 8) (k : SquareClass) (u v w q : ZMod 8) : Prop :=
  let a := squareCoeffs k u v w
  ¬ (a.2.1 = -d*q ∧ a.2.2 = 0 ∧
    ¬ (even8 a.1 ∧ q ≠ 1) ∧ square8 (weightedCubic d a.1 q))

private instance (d : ZMod 8) (k : SquareClass) (u v w q : ZMod 8) :
    Decidable (test8 d k u v w q) := by unfold test8; infer_instance

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem table8 :
    ∀ u v w : ZMod 8,
      (∀ q : ZMod 8, square8 q → test8 1 .theta u v w q) ∧
      (∀ q : ZMod 8, square8 q → test8 (-5) .pi u v w q) ∧
      (∀ q : ZMod 8, square8 q → test8 (-5) .thetaPi u v w q) := by decide

private theorem of_table8 {d A B C : ℤ} {k : SquareClass} (cop : IsCoprime A B)
    (h : C^2 = weightedCubic d A (B^2))
    (tab : ∀ u v w q : ZMod 8, square8 q → test8 (d:ZMod 8) k u v w q) :
    ¬ InClass d A B k := by
  intro hit
  obtain ⟨u,v,w,H⟩ := mod_class 8 hit
  have test := tab u v w ((B:ZMod 8)^2) (square8_values _)
  unfold test8 at test
  rw [H] at test
  exact test ⟨rfl,rfl,coprime8 cop,(mod_cubic 8 h) ▸ square8_values _⟩

theorem one_not_theta {A B C : ℤ} (cop : IsCoprime A B)
    (h : C^2 = weightedCubic 1 A (B^2)) :
    ¬ InClass 1 A B .theta :=
  of_table8 cop h fun u v w q hs => by simpa using (table8 u v w).1 q hs

theorem minus_five_not_pi {A B C : ℤ} (cop : IsCoprime A B)
    (h : C^2 = weightedCubic (-5) A (B^2)) :
    ¬ InClass (-5) A B .pi :=
  of_table8 cop h fun u v w q hs => by simpa using (table8 u v w).2.1 q hs

theorem minus_five_not_thetaPi {A B C : ℤ} (cop : IsCoprime A B)
    (h : C^2 = weightedCubic (-5) A (B^2)) :
    ¬ InClass (-5) A B .thetaPi :=
  of_table8 cop h fun u v w q hs => by simpa using (table8 u v w).2.2 q hs

private theorem table5_nonzero (a c r : ZMod 5)
    (H : c^2 = a^3) (S : a = 2*r^2) : a = 0 :=
  (show ∀ a c r : ZMod 5, c^2 = a^3 → a = 2*r^2 → a=0 by decide) a c r H S

private theorem table5_nilpotent (u v w : ZMod 5)
    (h : squareCoeffs .theta u v w = (0,0,0)) : u=0 ∧ v=0 ∧ w=0 :=
  (show ∀ a b c : ZMod 5, squareCoeffs .theta a b c = (0,0,0) → a=0 ∧ b=0 ∧ c=0 by decide)
    u v w h

private theorem eval5_theta (u v w : ZMod 5) :
    let p := squareCoeffs .theta u v w
    p.1 + p.2.1 + p.2.2 = 2*(u+v+w)^2 := by
  revert u v w
  decide

theorem minus_five_not_theta {A B C : ℤ} (cop : IsCoprime A B)
    (h : C^2 = weightedCubic (-5) A (B^2)) : ¬ InClass (-5) A B .theta := by
  rintro ⟨u,v,w,H⟩
  have modH := cast_squareCoeffs 5 .theta u v w
  dsimp only at modH
  rw [H] at modH
  push_cast at modH
  have eq5 : squareCoeffs .theta (u:ZMod 5) (v:ZMod 5) (w:ZMod 5) = ((A:ZMod 5),0,0) := by
    simpa [show (5:ZMod 5)=0 by decide] using modH.symm
  have e := eval5_theta (u:ZMod 5) (v:ZMod 5) (w:ZMod 5)
  dsimp only at e
  rw [eq5] at e
  have c := mod_cubic 5 h
  have az : (A:ZMod 5) = 0 := table5_nonzero _ _ _
    (by simpa [weightedCubic, show (-5:ZMod 5)=0 by decide] using c) (by simpa using e)
  rw [az] at eq5
  obtain ⟨U,V,W⟩ := table5_nilpotent _ _ _ eq5
  obtain ⟨i,hi⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd u 5).mp U
  obtain ⟨j,hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd v 5).mp V
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd w 5).mp W
  have C₁ := congrArg (fun p : Coeffs ℤ => p.2.1) H
  rw [hi,hj,hk] at C₁
  have mul25 : (squareCoeffs .theta (5*i) (5*j) (5*k)).2.1 =
      25*(squareCoeffs .theta i j k).2.1 := by
    simp only [squareCoeffs, representative, mulCoeffs]
    ring
  change (squareCoeffs .theta (5*i) (5*j) (5*k)).2.1=-(-5)*B^2 at C₁
  rw [mul25] at C₁
  have BD : (5:ℤ) ∣ B^2 := ⟨(squareCoeffs .theta i j k).2.1, by omega⟩
  have bz : (B:ZMod 5)^2=0 := by
    have H := (ZMod.intCast_zmod_eq_zero_iff_dvd (B^2) 5).mpr BD
    simpa only [Int.cast_pow] using H
  have bd : (5:ℤ) ∣ B := (ZMod.intCast_zmod_eq_zero_iff_dvd B 5).mp ((show ∀ t : ZMod 5, t^2=0 → t=0 by decide) _ bz)
  have da := (ZMod.intCast_zmod_eq_zero_iff_dvd A 5).mp az
  have impossible := (cop.of_isCoprime_of_dvd_left da).isUnit_of_dvd bd
  exact (by decide : ¬ (5:ℤ) ∣ 1) (isUnit_iff_dvd_one.mp impossible)

/-- The residue tests complete the local part of the class argument. -/
theorem one_plain_of_classes {A B C : ℤ} (cop : IsCoprime A B)
    (h : C^2 = weightedCubic 1 A (B^2))
    (classes : InClass 1 A B .plain ∨ InClass 1 A B .theta) :
    InClass 1 A B .plain := by
  exact classes.resolve_right (one_not_theta cop h)

/-- The twist needs the dyadic tests and the independent test at five. -/
theorem minus_five_plain_of_classes {A B C : ℤ} (cop : IsCoprime A B)
    (h : C^2 = weightedCubic (-5) A (B^2))
    (classes : InClass (-5) A B .plain ∨ InClass (-5) A B .theta ∨
      InClass (-5) A B .pi ∨ InClass (-5) A B .thetaPi) :
    InClass (-5) A B .plain := by
  rcases classes with H | H | H | H
  · exact H
  · exact (minus_five_not_theta cop h H).elim
  · exact (minus_five_not_pi cop h H).elim
  · exact (minus_five_not_thetaPi cop h H).elim

#print axioms one_plain_of_classes
#print axioms minus_five_plain_of_classes
end BinaryTraceDescent

