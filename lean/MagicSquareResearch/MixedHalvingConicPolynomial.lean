import MagicSquareResearch.MixedQuarticOrderField
import MagicSquareResearch.MixedKummerReal
import Mathlib.RingTheory.Norm.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-! The characteristic polynomial of the five conic branch parameters. -/
namespace MagicSquareCenter.MixedHalvingConic

open Polynomial Matrix
open MixedQuarticOrder (K theta power poly)
open MixedKummerReal (curve)
noncomputable section

private abbrev Idx := Fin power.dim
private abbrev M := Algebra.leftMulMatrix power.basis

def tau (b : ℚ) (r : K) : K := theta+algebraMap ℚ K b+r

def branchPolynomial (b r₀ : ℚ) (r : K) : ℚ[X] :=
  (X-C (b+r₀))*(M (tau b r)).charpoly

def numeratorConstant (b r₀ : ℚ) (r : K) : ℚ :=
  (-2)^5*(b+r₀)*Algebra.norm ℚ (tau b r)

theorem branchPolynomial_monic (b r₀ : ℚ) (r : K) : (branchPolynomial b r₀ r).Monic :=
  (monic_X_sub_C _).mul (Matrix.charpoly_monic _)

theorem branchPolynomial_degree (b r₀ : ℚ) (r : K) : (branchPolynomial b r₀ r).natDegree=5 := by
  unfold branchPolynomial
  rw [natDegree_mul (monic_X_sub_C _).ne_zero (Matrix.charpoly_monic _).ne_zero,
    natDegree_X_sub_C,Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin,MixedQuarticOrder.power_dim]

theorem numeratorConstant_ne_zero {b c r₀ : ℚ} {r : K} (cn : c≠0)
    (h₀ : r₀^2=b^2-c) (hθ : r^2=(theta+algebraMap ℚ K b)^2-algebraMap ℚ K c) :
    numeratorConstant b r₀ r≠0 := by
  have E₀ : (b+r₀)*(b-r₀)=c := by linear_combination -h₀
  have Eθ : tau b r*(theta+algebraMap ℚ K b-r)=algebraMap ℚ K c := by
    unfold tau
    linear_combination -hθ
  have n₀ : b+r₀≠0 := by
    intro z
    rw [z,zero_mul] at E₀
    exact cn E₀.symm
  have nθ : tau b r≠0 := by
    intro z
    rw [z,zero_mul] at Eθ
    exact cn ((algebraMap ℚ K).injective (by simpa only [map_zero] using Eθ.symm))
  exact mul_ne_zero (mul_ne_zero (by norm_num) n₀) (Algebra.norm_ne_zero_iff.mpr nθ)

private theorem theta_charpoly : (M theta).charpoly=poly ℚ := by
  change (Algebra.leftMulMatrix power.basis power.gen).charpoly=poly ℚ
  rw [charpoly_leftMulMatrix]
  exact AdjoinRoot.minpoly_powerBasis_gen_of_monic (MixedQuarticOrder.poly_monic ℚ)

private theorem eval_charpoly_over {F : Type*} [CommRing F] (f : ℚ →+* F)
    (A : Matrix Idx Idx ℚ) (t : F) :
    A.charpoly.eval₂ f t=(Matrix.scalar Idx t-f.mapMatrix A).det := by
  rw [←Polynomial.eval_map,←Matrix.charpoly_map,Matrix.eval_charpoly]
  rfl

private theorem scalar_sub_product {F : Type*} [CommRing F] (A : Matrix Idx Idx F) (x y : F) :
    (Matrix.scalar Idx x-A)*(Matrix.scalar Idx y-A)=
      Matrix.scalar Idx (x*y)-Matrix.scalar Idx (x+y)*A+A^2 := by
  rw [sub_mul,mul_sub,mul_sub,←map_mul,map_add,add_mul,pow_two]
  rw [←Matrix.scalar_comm y (fun q => Commute.all y q) A]
  abel

/-- Pair the characteristic evaluations without choosing a splitting
field. Multiplying the two scalar-minus-multiplication matrices implements
the conjugate pairs simultaneously. -/
theorem branchPolynomial_pair {F : Type*} [CommRing F] (f : ℚ →+* F)
    {b c r₀ : ℚ} {r : K}
    (h₀ : r₀^2=b^2-c) (hθ : r^2=(theta+algebraMap ℚ K b)^2-algebraMap ℚ K c)
    {x p q : F} (pq : p*q=f c) (sum : p+q=f 2*(x+f b)) :
    (branchPolynomial b r₀ r).eval₂ f p * (branchPolynomial b r₀ r).eval₂ f q =
      f (numeratorConstant b r₀ r)*(curve ℚ).eval₂ f x := by
  let μ : K →+* Matrix Idx Idx F := (f.mapMatrix).comp M.toRingHom
  let J := Matrix.scalar (α:=F) Idx
  have base (v : ℚ) : μ (algebraMap ℚ K v)=J (f v) := by
    change f.mapMatrix (M (algebraMap ℚ K v))=J (f v)
    rw [AlgHom.commutes]
    ext i j
    by_cases h : i=j <;> simp [J,Matrix.algebraMap_matrix_apply,Matrix.diagonal,h]
  have E : (tau b r)^2=(algebraMap ℚ K 2)*(theta+algebraMap ℚ K b)*tau b r-algebraMap ℚ K c := by
    unfold tau
    rw [show (algebraMap ℚ K) 2=(2:K) by norm_num]
    linear_combination hθ
  have N : (μ (tau b r))^2=J (f 2)*(μ theta+J (f b))*μ (tau b r)-J (f c) := by
    simpa only [map_pow,map_sub,map_mul,map_add,base] using congrArg μ E
  have pair : (J p-μ (tau b r))*(J q-μ (tau b r))=
      J (f (-2))*(J x-μ theta)*μ (tau b r) := by
    rw [scalar_sub_product,pq,sum,map_mul,map_add,N,map_neg f,map_neg J]
    dsimp only [J]
    noncomm_ring
  have thetaD : (J x-μ theta).det=(poly ℚ).eval₂ f x := by
    exact (eval_charpoly_over f (M theta) x).symm.trans
      (congrArg (fun L : ℚ[X] => L.eval₂ f x) theta_charpoly)
  have tauN : (μ (tau b r)).det=f (Algebra.norm ℚ (tau b r)) := by
    change (f.mapMatrix (M (tau b r))).det=_
    rw [←RingHom.map_det,Algebra.norm_eq_matrix_det power.basis]
  have d2 : (J (f (-2))).det=f ((-2:ℚ)^4) := by
    rw [map_pow]
    simp [J,Matrix.det_diagonal,MixedQuarticOrder.power_dim]
  have Q : (M (tau b r)).charpoly.eval₂ f p * (M (tau b r)).charpoly.eval₂ f q =
      f ((-2:ℚ)^4)*((poly ℚ).eval₂ f x)*f (Algebra.norm ℚ (tau b r)) := by
    rw [eval_charpoly_over,eval_charpoly_over,←Matrix.det_mul]
    change ((J p-μ (tau b r))*(J q-μ (tau b r))).det=_
    rw [pair,Matrix.det_mul,Matrix.det_mul,d2,thetaD,tauN]
  have e : (b+r₀)^2=2*b*(b+r₀)-c := by linear_combination h₀
  have eF := congrArg f e
  simp only [map_pow,map_sub,map_mul] at eF
  have P : (p-f (b+r₀))*(q-f (b+r₀))=f (-2*(b+r₀))*x := by
    rw [map_mul,map_neg]
    linear_combination pq-f (b+r₀)*sum+eF
  simp only [branchPolynomial,eval₂_mul,eval₂_sub,eval₂_X,eval₂_C,curve]
  rw [show (p-f (b+r₀))*(M (tau b r)).charpoly.eval₂ f p*
        ((q-f (b+r₀))*(M (tau b r)).charpoly.eval₂ f q)=
      ((p-f (b+r₀))*(q-f (b+r₀)))*
        ((M (tau b r)).charpoly.eval₂ f p*(M (tau b r)).charpoly.eval₂ f q) by ring,
    P,Q]
  simp only [numeratorConstant,map_mul,map_pow,map_neg]
  ring

#print axioms branchPolynomial_pair
#print axioms numeratorConstant_ne_zero
end
end MagicSquareCenter.MixedHalvingConic
