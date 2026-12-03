import MagicSquareResearch.WitnessOneStarRankFour

/-! A complete residue exclusion for a signed pair of distinct interior corners. -/
namespace MagicSquareCenter.Witness.FourPrimeTwoSquared

open ThreePrimeResidual ThreePrimeResidual.Physical ThreePrimeResidual.Physical.Binary
open ThreePrimeResidual.Physical.Binary.FourPrime.AllUnit (area signedG)
open ResidualFourBlock (determinant errors determinant_needed)

private def pIndex : Fin 4 → ℕ := ![3,0,0,4]
private def qIndex : Fin 4 → ℕ := ![0,3,4,4]
private def rIndex : Fin 4 → ℕ := ![2,0,2,0]
def projectionSign : Fin 4 → Bool := ![true,false,false,false]

def raw (p q r s : G) (j : Fin 4) :=
  Physical.block p 4 (pIndex j) * Physical.block q 4 (qIndex j) *
    Physical.block r 2 (rIndex j) * Physical.block s 2 2

def part (p : G) (t : ℕ) := (Physical.block p 4 t)^2

def strip (p q Z : G) : Fin 4 → G :=
  ![part p 3*part q 0*Z, -(part p 0*part q 3*star Z),
    -(part p 0*part q 4*Z), -(part p 4*part q 4*star Z)]

theorem projected_word (p q r s : G) (j : Fin 4) :
    (signedG (projectionSign j) ((raw p q r s j)^2)).im =
      (s^4*strip p q (r^4) j).im := by
  suffices signedG (projectionSign j) ((raw p q r s j)^2) =
      s^4*strip p q (r^4) j from congrArg Zsqrtd.im this
  fin_cases j <;>
    simp [raw,strip,projectionSign,pIndex,qIndex,rIndex,part,Physical.block,
      signedG,mul_pow,←pow_mul,star_pow] <;> ring

private theorem strip_linear (p q : G) (x y : ℤ) (j : Fin 4) :
    strip p q ⟨x,y⟩ j=(x:G)*strip p q 1 j+(y:G)*strip p q ⟨0,1⟩ j := by
  fin_cases j <;> ext <;>
    simp [strip,Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.re_add,Zsqrtd.im_add,
      Zsqrtd.re_neg,Zsqrtd.im_neg,Zsqrtd.re_star,Zsqrtd.im_star] <;> ring

def A (p q : G) : ℤ := area (errors (strip p q 1)).1 (errors (strip p q 1)).2

def B (p q : G) : ℤ :=
  area (errors (strip p q 1)).1 (errors (strip p q ⟨0,1⟩)).2 +
    area (errors (strip p q ⟨0,1⟩)).1 (errors (strip p q 1)).2

def C (p q : G) : ℤ := area (errors (strip p q ⟨0,1⟩)).1 (errors (strip p q ⟨0,1⟩)).2

theorem determinant_form (p q Z : G) :
    determinant (strip p q Z) =
      A p q*Z.re^2+B p q*Z.re*Z.im+C p q*Z.im^2 := by
  have E : strip p q Z=fun j => (Z.re:G)*strip p q 1 j+(Z.im:G)*strip p q ⟨0,1⟩ j := by
    funext j
    exact strip_linear p q Z.re Z.im j
  rw [E]
  exact OneStarRankFour.determinant_quadratic _ _ Z.re Z.im

def fixedP : G := ⟨11,4⟩
def qResidue : G := ⟨10,12⟩
abbrev F := ZMod 43
local instance : Fact (Nat.Prime 43) := ⟨by decide⟩

def Congruent (a b : G) : Prop := (a.re:F)=b.re ∧ (a.im:F)=b.im

private theorem cong_mul {a b c d : G} (h : Congruent a c) (k : Congruent b d) :
    Congruent (a*b) (c*d) := by
  rcases h with ⟨hr,hi⟩
  rcases k with ⟨kr,ki⟩
  constructor <;> simp only [Zsqrtd.re_mul,Zsqrtd.im_mul,Int.cast_add,Int.cast_mul,hr,hi,kr,ki]

private theorem cong_star {a b : G} (h : Congruent a b) :
    Congruent (star a) (star b) :=
  ⟨h.1,by simpa only [Zsqrtd.im_star,Int.cast_neg] using congrArg Neg.neg h.2⟩

private theorem cong_neg {a b : G} (h : Congruent a b) :
    Congruent (-a) (-b) :=
  ⟨by simpa only [Zsqrtd.re_neg,Int.cast_neg] using congrArg Neg.neg h.1,
   by simpa only [Zsqrtd.im_neg,Int.cast_neg] using congrArg Neg.neg h.2⟩

private theorem cong_pow {a b : G} (h : Congruent a b) (n : ℕ) :
    Congruent (a^n) (b^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact ⟨rfl,rfl⟩
  | succ n ih => rw [pow_succ,pow_succ]; exact cong_mul ih h

private theorem cong_strip (p Z : G) {q t : G} (h : Congruent q t) (i : Fin 4) :
    Congruent (strip p q Z i) (strip p t Z i) := by
  have H (j : ℕ) : Congruent (part q j) (part t j) :=
    cong_pow (cong_mul (cong_pow h j) (cong_pow (cong_star h) (4-j))) 2
  have P (j : ℕ) : Congruent (part p j) (part p j) := ⟨rfl,rfl⟩
  have K : Congruent Z Z := ⟨rfl,rfl⟩
  fin_cases i
  · exact cong_mul (cong_mul (P 3) (H 0)) K
  · exact cong_neg (cong_mul (cong_mul (P 0) (H 3)) (cong_star K))
  · exact cong_neg (cong_mul (cong_mul (P 0) (H 4)) K)
  · exact cong_neg (cong_mul (cong_mul (P 4) (H 4)) (cong_star K))

private theorem cong_det {L H : Fin 4 → G} (h : ∀ i, Congruent (L i) (H i)) :
    (determinant L:F)=determinant H := by
  simp only [determinant,errors,area,Zsqrtd.re_sub,Zsqrtd.im_sub,Zsqrtd.re_add,Zsqrtd.im_add,
    Int.cast_sub,Int.cast_add,Int.cast_mul,(h 0).1,(h 0).2,(h 1).1,(h 1).2,
    (h 2).1,(h 2).2,(h 3).1,(h 3).2]

private def a43 : F := A fixedP qResidue
private def b43 : F := B fixedP qResidue
private def c43 : F := C fixedP qResidue

private theorem nonzero_a : a43≠0 := by decide +kernel

private theorem nonsquare_delta : ∀ t : F, t^2≠b43^2-4*a43*c43 := by
  decide +kernel

private theorem no_projective_root (x y : F) (nz : x≠0 ∨ y≠0)
    (h : a43*x^2+b43*x*y+c43*y^2=0) : False := by
  by_cases hy : y=0
  · have hx : x≠0 := nz.resolve_right (fun k => k hy)
    exact mul_ne_zero nonzero_a (pow_ne_zero 2 hx) (by simpa [hy] using h)
  · have D : (2*a43*x+b43*y)^2=(b43^2-4*a43*c43)*y^2 := by
      linear_combination 4*a43*h
    apply nonsquare_delta ((2*a43*x+b43*y)/y)
    rw [div_pow]
    exact (div_eq_iff (pow_ne_zero 2 hy)).2 D

/-- This signed layout is excluded for every Q in the given residue class
and all free R and S with unit R norm modulo 43 and S nonzero. -/
theorem excluded_two_squared_corners {q r s : G} {a b : ℤ}
    (hq : Congruent q qResidue) (hr : (normZ r:F)≠0) (hs : s≠0)
    (aligned : ∀ j, (signedG (projectionSign j) ((raw fixedP q r s j)^2)).im =
      directions a b j) : False := by
  let Z := r^4
  let x : F := Z.re
  let y : F := Z.im
  have nz : x≠0 ∨ y≠0 := by
    by_contra! h
    have H : (normZ Z:F)=0 := by
      simp only [normZ,Int.cast_add,Int.cast_pow]
      change x^2+y^2=0
      simp [h.1,h.2]
    rw [show Z=r^4 by rfl,normZ_pow,Int.cast_pow] at H
    exact (pow_ne_zero 4 hr) H
  have z : determinant (strip fixedP q Z)=0 :=
    determinant_needed (W:=s^4) (pow_ne_zero 4 hs)
      (fun j => (projected_word fixedP q r s j).symm.trans (aligned j))
  have D := cong_det (cong_strip fixedP Z hq)
  rw [z,Int.cast_zero,determinant_form fixedP qResidue] at D
  apply no_projective_root x y nz
  simpa only [a43,b43,c43,x,y,Int.cast_add,Int.cast_mul,Int.cast_pow] using D.symm

#print axioms projected_word
#print axioms determinant_form
#print axioms excluded_two_squared_corners

end MagicSquareCenter.Witness.FourPrimeTwoSquared

