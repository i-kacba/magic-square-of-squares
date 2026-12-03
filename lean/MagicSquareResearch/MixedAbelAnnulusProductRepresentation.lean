import MagicSquareResearch.MixedAbelAnnulusProductDisk

/-! A rational function and its annular expansion share a disk numerator and an invertible denominator. -/
namespace MagicSquareCenter.MixedAbelAnnulusProduct
open MixedAbelDiskDivisor (Disk FunctionField frac)
open MixedAbelPolar (diskDerivative fieldDerivative)
open MixedAbelBoundary Polynomial
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "K" => ℚ_[7]
local notation "F" => FunctionField
local instance : Algebra ℚ F := ((algebraMap Disk F).comp MixedAbelDiskDivisor.rationalScalar).toAlgebra
variable {r : Radius} {rs : r.val<1}

def Rep (rs : r.val<1) (f : F) (x : Series r) : Prop :=
  ∃ a b : Disk, b≠0 ∧ IsUnit (disk rs b) ∧ f*frac b=frac a ∧ x*disk rs b=disk rs a

theorem Rep.regular (w : Disk) : Rep rs (frac w) (disk rs w) :=
  ⟨w,1,one_ne_zero,by simp,by simp [frac],by simp⟩

theorem Rep.unique {f : F} {x y : Series r} (hx : Rep rs f x) (hy : Rep rs f y) : x=y := by
  obtain ⟨a,b,_,ub,Fx,X⟩ := hx
  obtain ⟨c,d,_,ud,Fy,Y⟩ := hy
  have E : a*d=c*b := by
    apply IsFractionRing.injective Disk F
    simp only [map_mul]
    change frac a*frac d=frac c*frac b
    rw [←Fx,←Fy]; ring
  have H := congrArg (disk rs) E
  simp only [map_mul] at H
  apply (ub.mul ud).mul_left_inj.mp
  linear_combination disk rs d*X - disk rs b*Y + H

theorem Rep.mul {f g : F} {x y : Series r} (hx : Rep rs f x) (hy : Rep rs g y) : Rep rs (f*g) (x*y) := by
  obtain ⟨a,b,bn,ub,Fx,X⟩ := hx
  obtain ⟨c,d,dn,ud,Fy,Y⟩ := hy
  refine ⟨a*c,b*d,mul_ne_zero bn dn,by rw [map_mul]; exact ub.mul ud,?_,?_⟩
  · simp only [frac,map_mul] at Fx Fy ⊢
    rw [←Fx,←Fy]; ring
  · simp only [map_mul]; rw [←X,←Y]; ring

theorem Rep.add {f g : F} {x y : Series r} (hx : Rep rs f x) (hy : Rep rs g y) : Rep rs (f+g) (x+y) := by
  obtain ⟨a,b,bn,ub,Fx,X⟩ := hx
  obtain ⟨c,d,dn,ud,Fy,Y⟩ := hy
  refine ⟨a*d+c*b,b*d,mul_ne_zero bn dn,by rw [map_mul]; exact ub.mul ud,?_,?_⟩
  · simp only [frac,map_mul,map_add] at Fx Fy ⊢
    rw [←Fx,←Fy]; ring
  · simp only [map_mul,map_add]; rw [←X,←Y]; ring

theorem Rep.neg {f : F} {x : Series r} (hx : Rep rs f x) : Rep rs (-f) (-x) := by
  obtain ⟨a,b,bn,ub,H,E⟩ := hx
  exact ⟨-a,b,bn,ub,by simpa only [frac,map_neg,neg_mul] using congrArg Neg.neg H,
    by simpa only [map_neg,neg_mul] using congrArg Neg.neg E⟩

theorem Rep.sub {f g : F} {x y : Series r} (hx : Rep rs f x) (hy : Rep rs g y) : Rep rs (f-g) (x-y) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

theorem Rep.one : Rep rs 1 1 := by simpa [frac] using (Rep.regular (rs:=rs) 1)
theorem Rep.pow {f : F} {x : Series r} (hx : Rep rs f x) (n : ℕ) : Rep rs (f^n) (x^n) := by
  induction n with
  | zero => simpa using (Rep.one (rs:=rs))
  | succ n ih => simpa only [pow_succ] using ih.mul hx

theorem Rep.derivative {f : F} {x : Series r} (H : Rep rs f x) : Rep rs (fieldDerivative f) (D x) := by
  obtain ⟨a,b,bn,ub,E,J⟩ := H
  refine ⟨diskDerivative a*b-a*diskDerivative b,b^2,pow_ne_zero _ bn,by rw [map_pow]; exact ub.pow _,?_,?_⟩
  · have L := congrArg fieldDerivative E
    simp only [fieldDerivative.leibniz,MixedAbelPolar.fieldDerivative_disk,smul_eq_mul] at L
    simp only [frac,map_pow,map_mul,map_sub] at L E ⊢
    linear_combination (algebraMap Disk F b)*L - (algebraMap Disk F (diskDerivative b))*E
  · have L := congrArg D J
    simp only [D.leibniz,D_disk,smul_eq_mul] at L
    simp only [map_pow,map_sub,map_mul]
    linear_combination disk rs b*L - disk rs (diskDerivative b)*J

theorem Rep.aeval {f : F} {x : Series r} (H : Rep rs f x) (p : ℚ[X]) :
    Rep rs (aeval f p) (aeval x p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | monomial n a =>
    simp only [aeval_monomial]
    apply Rep.mul _ (H.pow n)
    change Rep rs (frac (MixedAbelDiskDivisor.scalar (a:K))) (scalar (a:K))
    rw [←disk_scalar rs]; exact Rep.regular _

theorem Rep.finiteLog {f : F} {x : Series r} (H : Rep rs f x) (j : ℕ) :
    Rep rs (Polynomial.aeval f (logPartial j)) (finiteLog x j) := H.aeval _

#print axioms Rep.unique
#print axioms Rep.derivative
#print axioms Rep.finiteLog
end
end MagicSquareCenter.MixedAbelAnnulusProduct
