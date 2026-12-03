import MagicSquareResearch.MixedDyadicSquareclassIntegral
import MagicSquareResearch.MixedDyadicDivisorsRows
import MagicSquareResearch.MixedQuarticOrderArithmetic

/-! Affine integral bases for the exact F and G quotients and the global evaluation maps. -/
namespace MagicSquareCenter.MixedDyadicSquareclass
open Polynomial MixedDyadicDivisors
open scoped QuadraticAlgebra
noncomputable section

def lead (f : Factors) (own : Bool) : O := if own then f.a else f.c
def constTerm (f : Factors) (own : Bool) : O := if own then f.b else f.d
def qfactor (f : Factors) (own : Bool) : Q[X] := if own then f.F else f.G
def width (own : Bool) : ℕ := if own then 4 else 16
def center (own : Bool) : ℤ := if own then -96571 else -427709
def rad (own : Bool) : ℕ := if own then 582812382 else 714586775

theorem qfactor_poly (f : Factors) (own : Bool) :
    qfactor f own=quad (inc (lead f own)) (inc (constTerm f own)) := by cases own <;> rfl

theorem qfactor_irred (f : Factors) (own : Bool) : Irreducible (qfactor f own) := by
  cases own
  · exact f.irreducible_G
  · exact f.irreducible_F

theorem qfactor_dvd (f : Factors) (own : Bool) : qfactor f own ∣ quartic X := by
  cases own
  · exact ⟨_,f.product.symm.trans (mul_comm _ _)⟩
  · exact ⟨_,f.product.symm⟩

abbrev Local (f : Factors) (own : Bool) := AdjoinRoot (qfactor f own)
instance (f : Factors) (own : Bool) : Fact (Irreducible (qfactor f own)) := ⟨qfactor_irred f own⟩
instance (f : Factors) (own : Bool) : CharZero (Local f own) :=
  charZero_of_injective_algebraMap (algebraMap Q _).injective

def root (f : Factors) (own : Bool) : Local f own := AdjoinRoot.root _
theorem root_rel (f : Factors) (own : Bool) : quartic (root f own)=0 := by
  have H := (AdjoinRoot.mk_eq_zero (f:=qfactor f own)).mpr (qfactor_dvd f own)
  rw [←AdjoinRoot.aeval_eq] at H
  simpa [root,quartic,map_ofNat] using H

def globalEval (f : Factors) (own : Bool) : MixedQuarticOrder.K →+* Local f own :=
  AdjoinRoot.lift (algebraMap ℚ _) (root f own) (by
    rw [MixedQuarticOrder.poly_eval₂]; exact root_rel f own)

@[simp] theorem eval_theta (f : Factors) (own : Bool) :
    globalEval f own MixedQuarticOrder.theta=root f own := AdjoinRoot.lift_root _

/-- In the integral basis (1,j), j²=m and theta=x+k*j. -/
structure Chart (f : Factors) (own : Bool) where
  x : O
  m : O
  coeff : lead f own= -2*x
  constant : constTerm f own=x^2-(width own:O)^2*m
  xNear : ∃ t : O, x=(center own:O)+32768*t
  mNear : ∃ t : O, m=(rad own:O)+256*t

theorem chart_exists (f : Factors) (own : Bool) : Nonempty (Chart f own) := by
  cases own
  · obtain ⟨t,A⟩ := f.nearC
    obtain ⟨v,B'⟩ := f.nearD
    let x : O := -427709-32768*t
    let h : O := 427709*t+16384*t^2-16*v
    refine ⟨⟨x,714586775+256*h,?_,?_,⟨-t,by simp [center,x]; ring⟩,⟨h,by simp [rad]⟩⟩⟩
    · change f.c= -2*x; rw [A]; dsimp [x]; ring
    · change f.d=x^2-(16:O)^2*_; rw [B']; dsimp [x,h]; ring
  · obtain ⟨t,A⟩ := f.nearA
    obtain ⟨v,B'⟩ := f.nearB
    let x : O := -96571-32768*t
    let h : O := 1545136*t+262144*t^2-256*v
    refine ⟨⟨x,582812382+256*h,?_,?_,⟨-t,by simp [center,x]; ring⟩,⟨h,by simp [rad]⟩⟩⟩
    · change f.a= -2*x; rw [A]; dsimp [x]; ring
    · change f.b=x^2-(4:O)^2*_; rw [B']; dsimp [x,h]; ring

variable {f : Factors} {own : Bool}

def Chart.z (C : Chart f own) : B (inc C.m) := ⟨inc C.x,(width own:Q)⟩

theorem Chart.zroot (C : Chart f own) : (qfactor f own).eval₂ (algebraMap Q _) C.z=0 := by
  rw [qfactor_poly]
  simp only [quad,eval₂_add,eval₂_pow,eval₂_X,eval₂_mul,eval₂_C,C.coeff,C.constant,
    map_sub,map_pow,map_mul,map_neg,map_natCast,map_ofNat]
  ext <;> simp [Chart.z,pow_two,Algebra.algebraMap_eq_smul_one] <;> ring

def Chart.equiv (C : Chart f own) : Local f own ≃+* B (inc C.m) := by
  let ψ := AdjoinRoot.lift (algebraMap Q _) C.z C.zroot
  apply RingEquiv.ofBijective ψ ⟨ψ.injective,?_⟩
  rintro ⟨r,s⟩
  let k : Q := width own
  have nz : k≠0 := by cases own <;> norm_num [k,width]
  let i := AdjoinRoot.of (qfactor f own)
  refine ⟨i (r-s/k*inc C.x)+i (s/k)*root f own,?_⟩
  simp only [ψ,i,root,map_add,map_mul,AdjoinRoot.lift_of,AdjoinRoot.lift_root]
  ext <;> simp [Chart.z,Algebra.algebraMap_eq_smul_one]
  dsimp [k] at *
  field_simp

@[simp] theorem Chart.equiv_root (C : Chart f own) : C.equiv (root f own)=C.z :=
  AdjoinRoot.lift_root C.zroot

@[simp] theorem Chart.equiv_base (C : Chart f own) (r : Q) :
    C.equiv (algebraMap Q _ r)=algebraMap Q _ r := AdjoinRoot.lift_of C.zroot

#print axioms chart_exists
#print axioms Chart.equiv
#print axioms globalEval
end
end MagicSquareCenter.MixedDyadicSquareclass
