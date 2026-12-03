
import MagicSquareResearch.SquarefreeDoublePairRows
import MagicSquareResearch.FourPrimeAllUnitFixed
import MagicSquareResearch.EFECompositeRecovery

/-! Bilinear elimination with two balanced columns in the 1:1:2:2 pattern. -/

namespace MagicSquareCenter.Witness.ResidualFourBlock

open ThreePrimeResidual ThreePrimeResidual.Physical ThreePrimeResidual.Physical.Binary
open ThreePrimeResidual.Physical.Binary.FourPrime
open ThreePrimeResidual.Physical.Binary.FourPrime.AllUnit (signedG area parallel_differences)
open ThreePrimeResidual.FullPrime (primitiveNorm proj)
open MagicSquareCenter.SquarefreeDoublePair (pattern)

def balanced (a : G) := (a*star a)^2

def coefficients (a b : G) : Fin 4 → G :=
  ![a^4*b^4,star (a^4*b^4),a^4*balanced b,balanced a*star (b^4)]

def stripped (a b Z : G) : Fin 4 → G :=
  ![coefficients a b 0*Z,coefficients a b 1*Z,
    coefficients a b 2*star Z,coefficients a b 3*star Z]

def patternWord (a b c d : G) (j : Fin 4) : G :=
  (FourPrime.word ![a,b,c,d] (pattern j))^2

theorem strip_pattern (a b c d : G) (j : Fin 4) :
    d^4*stripped a b (c^4) j =
      if j=1 ∨ j=2 then star (patternWord a b c d j) else patternWord a b c d j := by
  fin_cases j <;>
    simp [stripped,coefficients,balanced,patternWord,FourPrime.word,pattern,Fin.prod_univ_four,
      part,mul_pow,star_pow,star_mul] <;> ring

theorem strip_projection (a b c d : G) (j : Fin 4) :
    |(d^4*stripped a b (c^4) j).im|=|offset (FourPrime.word ![a,b,c,d] (pattern j))| := by
  rw [strip_pattern]
  split
  · change |(star ((FourPrime.word ![a,b,c,d] (pattern j))^2)).im| =
      |((FourPrime.word ![a,b,c,d] (pattern j))^2).im|
    rw [Zsqrtd.im_star,abs_neg]
  · rfl

def errors (B : Fin 4 → G) : G × G := (B 2-B 0-B 1,B 3-B 0+B 1)

def signedWords (B : Fin 4 → G) (p : Fin 4 → Fin 4) (s : Fin 4 → Bool) : Fin 4 → G :=
  fun i => signedG (s i) (B (p i))

def determinant (B : Fin 4 → G) : ℤ := area (errors B).1 (errors B).2

theorem determinant_needed {B : Fin 4 → G} {W : G} (hW : W≠0)
    {a b : ℤ} (h : ∀ i, (W*B i).im=directions a b i) : determinant B=0 := by
  exact parallel_differences hW h

private theorem stripped_linear (a b : G) (x y : ℤ) (i : Fin 4) :
    stripped a b ⟨x,y⟩ i =
      (x:G)*stripped a b 1 i+(y:G)*stripped a b ⟨0,1⟩ i := by
  fin_cases i <;>
    ext <;> simp [stripped,Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.re_add,Zsqrtd.im_add] <;> ring

private theorem errors_linear (a b : G) (x y : ℤ) (p : Fin 4 → Fin 4) (s : Fin 4 → Bool) :
    let F := fun Z => errors (signedWords (stripped a b Z) p s)
    (F ⟨x,y⟩).1 = (x:G)*(F 1).1+(y:G)*(F ⟨0,1⟩).1 ∧
    (F ⟨x,y⟩).2 = (x:G)*(F 1).2+(y:G)*(F ⟨0,1⟩).2 := by
  have E i : signedWords (stripped a b ⟨x,y⟩) p s i =
      (x:G)*signedWords (stripped a b 1) p s i+
      (y:G)*signedWords (stripped a b ⟨0,1⟩) p s i := by
    unfold signedWords
    rw [stripped_linear]
    cases s i
    · simp only [signedG,Bool.false_eq_true,if_false]
      ring
    · rfl
  dsimp only [errors]
  constructor
  · rw [E 0,E 1,E 2]
    ring
  · rw [E 0,E 1,E 3]
    ring

theorem determinant_quadratic (a b : G) (x y : ℤ) (p : Fin 4 → Fin 4) (s : Fin 4 → Bool) :
    let F := errors (signedWords (stripped a b 1) p s)
    let H := errors (signedWords (stripped a b ⟨0,1⟩) p s)
    determinant (signedWords (stripped a b ⟨x,y⟩) p s) =
      area F.1 F.2*x^2+(area F.1 H.2+area H.1 F.2)*x*y+area H.1 H.2*y^2 := by
  dsimp only
  obtain ⟨F,H⟩ := errors_linear a b x y p s
  unfold determinant
  rw [F,H]
  simp [area,Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.re_add,Zsqrtd.im_add]
  ring

theorem discriminant_identity (A B C x y : ℤ) (h : A*x^2+B*x*y+C*y^2=0) :
    (2*A*x+B*y)^2=(B^2-4*A*C)*y^2 := by
  linear_combination 4*A*h

theorem fourth_norm_from_error {d F : G} (hd : EFEComposite.Primitive d)
    (odd : Odd (normZ d)) (hF : F≠0) (h : (F*d^4).im=0) :
    primitiveNorm F=(normZ d).toNat^4 := by
  have hp : EFEComposite.Primitive (star d) := side_primitive hd false
  have ho : Odd (normZ (star d)) := by simpa [normZ_star] using odd
  have p := EFEComposite.primitive_norm_of_composite_error hp ho hF (S:=F)
  have cond : proj ((star d)^4) F=0 := by simpa [proj,star_pow,mul_comm] using h
  simpa only [normZ_star] using p cond

private def fixedA : G := ⟨13,4⟩
private def fixedB : G := ⟨7,2⟩
private def fixedC : G := ⟨8,3⟩

def fixedWords (u v w : Bool) : Fin 4 → G :=
  stripped (side u fixedA) (side v fixedB) ((side w fixedC)^4)

private def permFun (i j k l : Fin 4) : Fin 4 → Fin 4 := ![i,j,k,l]
private def signs (i j k l : Bool) : Fin 4 → Bool := ![i,j,k,l]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem fixed_modular_table : ∀ i j k l : Fin 4,
    i≠j → i≠k → i≠l → j≠k → j≠l → k≠l →
    ∀ a b c d u v w : Bool,
      determinant (signedWords (fixedWords u v w) (permFun i j k l) (signs a b c d))%241≠0 := by
  intro i
  fin_cases i <;> decide +kernel

def congr241 (a b : G) : Prop := (a.re:ZMod 241)=b.re ∧ (a.im:ZMod 241)=b.im

private theorem congr241_signed {a b : G} (h : congr241 a b) (s : Bool) :
    congr241 (signedG s a) (signedG s b) := by
  rcases h with ⟨h,k⟩
  cases s <;> simp [congr241,signedG,h,k]

private theorem mod_det_congr {A B : Fin 4 → G}
    (h : ∀ i, congr241 (A i) (B i)) :
    (determinant A:ZMod 241)=determinant B := by
  simp only [determinant,errors,area,Zsqrtd.re_sub,Zsqrtd.im_sub,Zsqrtd.re_add,Zsqrtd.im_add,
    Int.cast_sub,Int.cast_add,Int.cast_mul,(h 0).1,(h 0).2,(h 1).1,(h 1).2,
    (h 2).1,(h 2).2,(h 3).1,(h 3).2]

theorem excluded_stripped_residues {B : Fin 4 → G} {u v w : Bool}
    (cong : ∀ i, congr241 (B i) (fixedWords u v w i))
    (p : Equiv.Perm (Fin 4)) (s : Fin 4 → Bool) {W : G} (hn : W≠0) {a b : ℤ}
    (h : ∀ i, (W*signedWords B p s i).im=directions a b i) : False := by
  have hp : ∀ i : Fin 4, permFun (p 0) (p 1) (p 2) (p 3) i = p i := by
    intro i
    fin_cases i <;> rfl
  have hs : ∀ i : Fin 4, signs (s 0) (s 1) (s 2) (s 3) i = s i := by
    intro i
    fin_cases i <;> rfl
  have no := fixed_modular_table (p 0) (p 1) (p 2) (p 3)
    (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
    (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
    (s 0) (s 1) (s 2) (s 3) u v w
  rw [show permFun (p 0) (p 1) (p 2) (p 3) = (p : Fin 4 → Fin 4) from funext hp,
    show signs (s 0) (s 1) (s 2) (s 3) = s from funext hs] at no
  have dz := determinant_needed (B:=signedWords B p s) hn h
  have modEq := mod_det_congr (A:=signedWords B p s) (B:=signedWords (fixedWords u v w) p s)
    (fun i => congr241_signed (cong (p i)) (s i))
  rw [dz,Int.cast_zero] at modEq
  have dv := (ZMod.intCast_eq_intCast_iff' (determinant (signedWords (fixedWords u v w) p s)) 0 241).mp modEq.symm
  exact no dv

/-- All four physical placements and signs are free. The fourth block is unbounded. -/
theorem excluded_pattern_residues {A B C D : G} {u v w : Bool}
    (cong : ∀ i, congr241 (stripped A B (C^4) i) (fixedWords u v w i))
    (p : Equiv.Perm (Fin 4)) (hd : D≠0) {a b : ℤ}
    (h : ∀ i, |offset (FourPrime.word ![A,B,C,D] (pattern (p i)))| = |directions a b i|) : False := by
  have pick (i : Fin 4) :
      ∃ s : Bool, (D^4*signedG s (stripped A B (C^4) (p i))).im=directions a b i := by
    have H := (strip_projection A B C D (p i)).trans (h i)
    rcases abs_eq_abs.mp H with H|H
    · exact ⟨true,by simpa [signedG] using H⟩
    · exact ⟨false,by simpa [signedG,mul_neg,Zsqrtd.im_neg] using congrArg Neg.neg H⟩
  choose s hs using pick
  exact excluded_stripped_residues cong p s (pow_ne_zero _ hd) hs

theorem fixed_three {D : G} (u v w : Bool) (p : Equiv.Perm (Fin 4)) (hd : D≠0)
    {a b : ℤ} :
    ¬ (∀ i, |offset (FourPrime.word ![side u fixedA,side v fixedB,side w fixedC,D] (pattern (p i)))| =
      |directions a b i|) := by
  intro h
  exact excluded_pattern_residues (u:=u) (v:=v) (w:=w)
    (fun _ => ⟨rfl,rfl⟩) p hd h

theorem rational_singular_control :
    let Z : G := ⟨176,-57⟩
    let W : G := ⟨176,57⟩
    let B := signedWords (stripped (⟨11,8⟩:G) ⟨3,2⟩ Z) ![0,2,1,3] ![true,true,false,true]
    determinant B=0 ∧ ((errors B).1*W).im=0 ∧ ((errors B).2*W).im=0 ∧
      (13:ℤ)^4 < normZ Z ∧ normZ Z < (14:ℤ)^4 := by
  decide +kernel

theorem fourth_recovery_control :
    let d : G := ⟨5,2⟩
    let F : G := ⟨123,-2520⟩
    let H : G := ⟨-205,4200⟩
    d^4=⟨41,840⟩ ∧ area F H=0 ∧ (F*d^4).im=0 ∧ (H*d^4).im=0 ∧
      primitiveNorm F=29^4 := by
  decide +kernel


private theorem congr241_mul {a b c d : G} (h : congr241 a c) (k : congr241 b d) :
    congr241 (a*b) (c*d) := by
  rcases h with ⟨hr,hi⟩
  rcases k with ⟨kr,ki⟩
  constructor <;> simp only [Zsqrtd.re_mul,Zsqrtd.im_mul,Int.cast_add,Int.cast_mul,hr,hi,kr,ki]

private theorem congr241_star {a b : G} (h : congr241 a b) :
    congr241 (star a) (star b) :=
  ⟨h.1,by simpa only [Zsqrtd.im_star,Int.cast_neg] using congrArg Neg.neg h.2⟩

private theorem congr241_pow {a b : G} (h : congr241 a b) (n : ℕ) :
    congr241 (a^n) (b^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact ⟨rfl,rfl⟩
  | succ n ih => rw [pow_succ,pow_succ]; exact congr241_mul ih h

theorem stripped_congruence {A B C P Q R : G}
    (hA : congr241 A P) (hB : congr241 B Q) (hC : congr241 C R) (i : Fin 4) :
    congr241 (stripped A B (C^4) i) (stripped P Q (R^4) i) := by
  have a := congr241_pow hA 4
  have b := congr241_pow hB 4
  have c := congr241_pow hC 4
  have A₂ := congr241_pow (congr241_mul hA (congr241_star hA)) 2
  have B₂ := congr241_pow (congr241_mul hB (congr241_star hB)) 2
  fin_cases i
  · exact congr241_mul (congr241_mul a b) c
  · exact congr241_mul (congr241_star (congr241_mul a b)) c
  · exact congr241_mul (congr241_mul a B₂) (congr241_star c)
  · exact congr241_mul (congr241_mul A₂ (congr241_star b)) (congr241_star c)

theorem excluded_block_residues {A B C D : G} {u v w : Bool}
    (hA : congr241 A (side u fixedA)) (hB : congr241 B (side v fixedB))
    (hC : congr241 C (side w fixedC)) (p : Equiv.Perm (Fin 4))
    (hd : D≠0) {a b : ℤ}
    (h : ∀ i, |offset (FourPrime.word ![A,B,C,D] (pattern (p i)))| = |directions a b i|) : False :=
  excluded_pattern_residues (stripped_congruence hA hB hC) p hd h


/-- A rank-one control inside the digit pattern with deliberately overlapping norms. -/
theorem pattern_control :
    let z : G := ⟨5,2⟩
    let a := z^2
    let b := star a
    let Z := z^4
    let W := (star z)^4
    let B := stripped a b Z
    determinant B=0 ∧ (errors B).1≠0 ∧ (errors B).2≠0 ∧
      (∀ j, (W*B j).im=0) ∧ Z=⟨41,840⟩ ∧ W=⟨41,-840⟩ ∧
      primitiveNorm (errors B).1=29^4 ∧ normZ a=841 ∧ normZ b=841 := by
  decide +kernel

#print axioms pattern_control
#print axioms excluded_block_residues
#print axioms strip_pattern
#print axioms strip_projection
#print axioms determinant_needed
#print axioms determinant_quadratic
#print axioms discriminant_identity
#print axioms fourth_norm_from_error
#print axioms fixed_modular_table
#print axioms excluded_pattern_residues
#print axioms fixed_three
#print axioms rational_singular_control
#print axioms fourth_recovery_control

end MagicSquareCenter.Witness.ResidualFourBlock
