import MagicSquareResearch.WitnessCubedTwoFree

/-! A complete residue obstruction on a selected cubed-center edge. -/
namespace MagicSquareCenter.Witness.FourPrimeCubedOdd

open ThreePrimeResidual ThreePrimeResidual.Physical ThreePrimeResidual.Physical.Binary
open ThreePrimeResidual.Physical.Binary.FourPrime.AllUnit (area)
open ResidualFourBlock (determinant errors determinant_needed)

private def indices : Fin 4 → ℕ := ![0,0,0,5]
private def qPositive : Fin 4 → Bool := ![true,true,false,false]
private def rPositive : Fin 4 → Bool := ![true,false,false,true]

def raw (p q r s : G) (j : Fin 4) :=
  Physical.block p 6 (indices j) *
  Physical.block q 2 (if qPositive j then 2 else 0) *
  Physical.block r 2 (if rPositive j then 2 else 0) *
  Physical.block s 2 2

def strip (p q Z : G) : Fin 4 → G :=
  ![CubedTwoFree.cubedPart p 0*(q^4)*Z,
    CubedTwoFree.cubedPart p 0*(q^4)*star Z,
    CubedTwoFree.cubedPart p 0*star (q^4)*star Z,
    CubedTwoFree.cubedPart p 5*star (q^4)*Z]

theorem projected_word (p q r s : G) (j : Fin 4) :
    offset (raw p q r s j)=(s^4*strip p q (r^4) j).im := by
  suffices (raw p q r s j)^2=s^4*strip p q (r^4) j by
    exact congrArg Zsqrtd.im this
  fin_cases j <;>
    simp [raw,strip,indices,qPositive,rPositive,CubedTwoFree.cubedPart,
      Physical.block,mul_pow,←pow_mul,star_pow] <;> ring

def fixedP : G := ⟨8,7⟩
def qResidue : G := ⟨3,-1⟩
abbrev F := ZMod 11
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

def Congruent (a b : G) : Prop := (a.re:F)=b.re ∧ (a.im:F)=b.im

private theorem cong_mul {a b c d : G} (h : Congruent a c) (k : Congruent b d) :
    Congruent (a*b) (c*d) := by
  rcases h with ⟨hr,hi⟩
  rcases k with ⟨kr,ki⟩
  constructor <;> simp only [Zsqrtd.re_mul,Zsqrtd.im_mul,Int.cast_add,Int.cast_mul,hr,hi,kr,ki]

private theorem cong_star {a b : G} (h : Congruent a b) :
    Congruent (star a) (star b) :=
  ⟨h.1,by simpa only [Zsqrtd.im_star,Int.cast_neg] using congrArg Neg.neg h.2⟩

private theorem cong_pow {a b : G} (h : Congruent a b) (n : ℕ) :
    Congruent (a^n) (b^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact ⟨rfl,rfl⟩
  | succ n ih => rw [pow_succ,pow_succ]; exact cong_mul ih h

private theorem cong_strip (p : G) {q t Z R : G}
    (h : Congruent q t) (k : Congruent Z R) (i : Fin 4) :
    Congruent (strip p q Z i) (strip p t R i) := by
  have H := cong_pow h 4
  have P (j : ℕ) : Congruent (CubedTwoFree.cubedPart p j) (CubedTwoFree.cubedPart p j) := ⟨rfl,rfl⟩
  fin_cases i
  · exact cong_mul (cong_mul (P 0) H) k
  · exact cong_mul (cong_mul (P 0) H) (cong_star k)
  · exact cong_mul (cong_mul (P 0) (cong_star H)) (cong_star k)
  · exact cong_mul (cong_mul (P 5) (cong_star H)) k

private theorem cong_det {A B : Fin 4 → G} (h : ∀ i, Congruent (A i) (B i)) :
    (determinant A:F)=determinant B := by
  simp only [determinant,errors,area,Zsqrtd.re_sub,Zsqrtd.im_sub,Zsqrtd.re_add,Zsqrtd.im_add,
    Int.cast_sub,Int.cast_add,Int.cast_mul,(h 0).1,(h 0).2,(h 1).1,(h 1).2,
    (h 2).1,(h 2).2,(h 3).1,(h 3).2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem residue_table : ∀ x y : F, x≠0 ∨ y≠0 →
    (determinant (strip fixedP qResidue ⟨(x.val:ℤ),(y.val:ℤ)⟩):F)≠0 := by
  decide +kernel

/-- All R and S with unit R norm modulo the certificate modulus are excluded
at this signed layout, for any Q in the prescribed Gaussian residue class. -/
theorem excluded_cubed_edge {q r s : G} {a b : ℤ}
    (hq : Congruent q qResidue) (hr : (normZ r:F)≠0) (hs : s≠0)
    (aligned : ∀ j, offset (raw fixedP q r s j)=directions a b j) : False := by
  let Z := r^4
  let x : F := Z.re
  let y : F := Z.im
  have U : x≠0 ∨ y≠0 := by
    by_contra! h
    have H : (normZ Z:F)=0 := by
      simp only [normZ,Int.cast_add,Int.cast_pow]
      change x^2+y^2=0
      simp [h.1,h.2]
    rw [show Z=r^4 by rfl,normZ_pow,Int.cast_pow] at H
    exact (pow_ne_zero 4 hr) H
  have C : Congruent Z ⟨(x.val:ℤ),(y.val:ℤ)⟩ := by
    constructor
    · change x=((x.val:ℤ):F)
      rw [Int.cast_natCast,ZMod.natCast_zmod_val]
    · change y=((y.val:ℤ):F)
      rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  have z : determinant (strip fixedP q Z)=0 :=
    determinant_needed (W:=s^4) (pow_ne_zero 4 hs) (fun j => (projected_word fixedP q r s j).symm.trans (aligned j))
  have D := cong_det (cong_strip fixedP hq C)
  rw [z,Int.cast_zero] at D
  exact residue_table x y U D.symm

#print axioms projected_word
#print axioms excluded_cubed_edge

end MagicSquareCenter.Witness.FourPrimeCubedOdd

