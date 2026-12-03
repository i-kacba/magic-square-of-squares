import MagicSquareResearch.MixedQuarticOrderBasis
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-! Named elements and exact norms for the quartic descent. -/
namespace MixedQuarticOrder

open Matrix Module NumberField Ideal
open scoped NumberField BigOperators

noncomputable section

set_option maxRecDepth 2500

def eta : O := expand ![4,0,-1,0]
def piOne : O := expand ![0,1,-1,0]
def piTwo : O := expand ![0,-1,0,0]

theorem theta_coords : thetaInt = expand ![3,-2,-2,-2] := by
  apply NumberField.RingOfIntegers.coe_injective
  simp [expand,Fin.sum_univ_four,candidateBasis_apply,generator,rationalColumns,
    coords,Algebra.smul_def,map_ofNat,Matrix.cons_val_two,Matrix.cons_val_three]
  ring

theorem eta_formula : (eta:K) =
    (5*theta^3 - 81*theta^2 + 659*theta + 409)/64 := by
  simp [eta,expand,Fin.sum_univ_four,candidateBasis_apply,generator,rationalColumns,
    coords,Algebra.smul_def,map_ofNat,Matrix.cons_val_two,Matrix.cons_val_three]
  ring

theorem piOne_formula : (piOne:K) =
    (7*theta^3 - 115*theta^2 + 929*theta + 171)/64 := by
  simp [piOne,expand,Fin.sum_univ_four,candidateBasis_apply,generator,rationalColumns,
    coords,Algebra.smul_def,map_ofNat,Matrix.cons_val_two,Matrix.cons_val_three]
  ring

theorem piTwo_formula : (piTwo:K) =
    (-theta^3 + 17*theta^2 - 135*theta - 9)/32 := by
  simp [piTwo,expand,Fin.sum_univ_four,candidateBasis_apply,generator,rationalColumns,
    coords,Algebra.smul_def,map_ofNat,Matrix.cons_val_two,Matrix.cons_val_three]
  ring

theorem expand_one : expand ![1,0,0,0] = 1 := by
  apply NumberField.RingOfIntegers.coe_injective
  simp [expand,Fin.sum_univ_four,candidateBasis_apply,generator,rationalColumns,
    coords,Matrix.cons_val_two,Matrix.cons_val_three]

theorem norm_theta : Algebra.norm ℤ thetaInt = 1 := by
  rw [theta_coords,norm_expand]
  decide

theorem norm_eta : Algebra.norm ℤ eta = 1 := by
  rw [eta,norm_expand]
  decide

theorem norms_dyadic : Algebra.norm ℤ piOne = -2 ∧ Algebra.norm ℤ piTwo = -2 := by
  rw [piOne,piTwo,norm_expand,norm_expand]
  decide

theorem norm_negative_one : Algebra.norm ℤ (-1:O)=1 := by
  apply (Int.cast_injective (α:=ℚ))
  rw [Algebra.coe_norm_int]
  rw [show ((-1:O):K)=algebraMap ℚ K (-1) by simp]
  rw [Algebra.norm_algebraMap,degree]
  norm_num

theorem units_named : IsUnit (-1:O) ∧ IsUnit thetaInt ∧ IsUnit eta := by
  refine ⟨isUnit_one.neg,?_,?_⟩ <;> apply NumberField.isUnit_iff_norm.mpr
  · change |Algebra.norm ℚ (thetaInt:K)| = 1
    rw [← Algebra.coe_norm_int,norm_theta]
    norm_num
  · change |Algebra.norm ℚ (eta:K)| = 1
    rw [← Algebra.coe_norm_int,norm_eta]
    norm_num

theorem repr_expand (v : Fin 4 → ℤ) (i : Fin 4) :
    candidateBasis.repr (expand v:K) i=(v i:ℚ) := by
  have E : (expand v:K)=∑ j, (v j:ℚ) • candidateBasis j := by
    change algebraMap O K (expand v)=_
    simp only [expand,map_sum,map_zsmul,coe_integralGenerator]
    apply Finset.sum_congr rfl
    intro j _
    simp [Algebra.smul_def]
  rw [E]
  simp only [map_sum,Finsupp.finsetSum_apply,map_smul,Finsupp.smul_apply,Basis.repr_self]
  simp [Finsupp.single_apply,smul_eq_mul]

theorem expand_mul (v w : Fin 4 → ℤ) : expand v*expand w = expand (mulMatrix v *ᵥ w) := by
  apply NumberField.RingOfIntegers.coe_injective
  change (algebraMap O K (expand v*expand w)) = _
  rw [map_mul]
  apply candidateBasis.repr.injective
  ext i
  have E := congrFun (Algebra.leftMulMatrix_mulVec_repr candidateBasis (expand v:K) (expand w:K)) i
  rw [←E,leftMul_expand,repr_expand]
  simp [Matrix.mulVec,dotProduct,repr_expand,Int.cast_sum,Matrix.map_apply]

def dyadicUnit : O := expand ![16,-14,15,6]

theorem dyadic_product : (piOne*piTwo)^2=2*dyadicUnit := by
  have H : (2:O)=expand ![2,0,0,0] := by
    apply NumberField.RingOfIntegers.coe_injective
    simp [expand,Fin.sum_univ_four,candidateBasis_apply,generator,rationalColumns,
      coords,Matrix.cons_val_two,Matrix.cons_val_three]
  rw [H,piOne,piTwo,dyadicUnit,pow_two,expand_mul,expand_mul,expand_mul]
  apply congrArg expand
  funext i
  fin_cases i <;> decide

theorem dyadic_unit : IsUnit dyadicUnit := by
  have A := congrArg (Algebra.norm ℤ : O →* ℤ) dyadic_product
  rw [map_pow,map_mul,map_mul,norms_dyadic.1,norms_dyadic.2] at A
  have two : Algebra.norm ℤ (2:O)=16 := by
    apply (Int.cast_injective (α:=ℚ))
    rw [Algebra.coe_norm_int]
    change Algebra.norm ℚ (algebraMap ℚ K 2)=_
    rw [Algebra.norm_algebraMap,degree]
    norm_num
  rw [two] at A
  have N : Algebra.norm ℤ dyadicUnit=1 := by nlinarith only [A]
  apply NumberField.isUnit_iff_norm.mpr
  change |Algebra.norm ℚ (dyadicUnit:K)| = 1
  rw [←Algebra.coe_norm_int,N]
  norm_num

theorem prime_of_prime_norm {p : ℕ} (hp : p.Prime) {x : O}
    (N : (Algebra.norm ℤ x).natAbs=p) : Prime x := by
  apply Ideal.prime_of_irreducible_absNorm_span
  · intro E
    exact hp.ne_zero (by simpa [E] using N.symm)
  · rw [Ideal.absNorm_span_singleton,N]
    exact (Nat.irreducible_iff_nat_prime _).mpr hp

theorem dyadic_primes : Prime piOne ∧ Prime piTwo := by
  constructor <;> apply prime_of_prime_norm Nat.prime_two <;> simp [norms_dyadic.1,norms_dyadic.2]

theorem eq_span_of_mem_prime_norm {p : ℕ} (hp : p.Prime) {P : Ideal O}
    (hP : P.IsPrime) {x : O} (hx : x∈P) (N : (Algebra.norm ℤ x).natAbs=p) :
    P=Ideal.span {x} := by
  have prime := prime_of_prime_norm hp N
  have H := (Ideal.span_singleton_prime prime.ne_zero).mpr prime
  have nonzero : Ideal.span {x} ≠ (⊥ : Ideal O) := by simp [prime.ne_zero]
  exact ((H.isMaximal nonzero).eq_of_le hP.ne_top
    ((Ideal.span_singleton_le_iff_mem P).mpr hx)).symm

def piThree : O := expand ![-3,2,-2,-1]

theorem norm_piThree : Algebra.norm ℤ piThree = 3 := by
  rw [piThree,norm_expand]
  decide

theorem prime_above_three {P : Ideal O} (hP : P.IsPrime) (three : (3:O)∈P) :
    P=Ideal.span {piThree} := by
  let u := expand ![2999,-2664,2844,1140]
  have H : (3:O)=expand ![3,0,0,0] := by
    apply NumberField.RingOfIntegers.coe_injective
    simp [expand,Fin.sum_univ_four,candidateBasis_apply,generator,rationalColumns,
      coords,Matrix.cons_val_two,Matrix.cons_val_three]
  have E : piThree^4=3*u := by
    dsimp only [u]
    rw [H,piThree,show (4:ℕ)=2*2 by decide,pow_mul,pow_two,pow_two,
      expand_mul,expand_mul,expand_mul]
    apply congrArg expand
    funext j
    fin_cases j <;> decide
  have T : piThree^4∈P := E ▸ P.mul_mem_right u three
  exact eq_span_of_mem_prime_norm (by decide : Nat.Prime 3) hP
    (hP.mem_of_pow_mem 4 T) (by rw [norm_piThree]; decide)

theorem prime_above_two {P : Ideal O} (hP : P.IsPrime) (two : (2:O)∈P) :
    P=Ideal.span {piOne} ∨ P=Ideal.span {piTwo} := by
  have M : (piOne*piTwo)^2 ∈ P := dyadic_product ▸ P.mul_mem_right dyadicUnit two
  have pm := hP.mem_of_pow_mem 2 M
  have eq {p : O} (prime : Prime p) (hp : p∈P) : P=Ideal.span {p} := by
    have H := (Ideal.span_singleton_prime prime.ne_zero).mpr prime
    have nonzero : Ideal.span {p} ≠ (⊥ : Ideal O) := by simp [prime.ne_zero]
    exact ((H.isMaximal nonzero).eq_of_le hP.ne_top
      ((Ideal.span_singleton_le_iff_mem P).mpr hp)).symm
  exact (hP.mem_or_mem pm).imp (eq dyadic_primes.1) (eq dyadic_primes.2)

theorem dyadic_ideal_norms :
    Ideal.absNorm (Ideal.span {piOne})=2 ∧ Ideal.absNorm (Ideal.span {piTwo})=2 := by
  rw [Ideal.absNorm_span_singleton,Ideal.absNorm_span_singleton,norms_dyadic.1,norms_dyadic.2]
  decide

theorem dyadic_ideals_distinct : Ideal.span {piOne} ≠ Ideal.span {piTwo} := by
  intro E
  let P := Ideal.span {piOne}
  have L : piOne∈P := Ideal.subset_span (by simp)
  have R : piTwo∈P := by
    change piTwo ∈ Ideal.span {piOne}
    rw [E]
    exact Ideal.subset_span (by simp)
  have S : piOne+piTwo=expand ![0,0,-1,0] := by
    apply NumberField.RingOfIntegers.coe_injective
    simp [piOne,piTwo,expand,Fin.sum_univ_four,candidateBasis_apply,generator,rationalColumns,
      coords,Algebra.smul_def,Matrix.cons_val_two,Matrix.cons_val_three]
  have H := Ideal.absNorm_dvd_norm_of_mem (P.add_mem L R)
  have N : Algebra.norm ℤ (expand ![0,0,-1,0]) = -23 := by rw [norm_expand]; decide
  change (Ideal.absNorm (Ideal.span {piOne}):ℤ) ∣ _ at H
  rw [S,N,dyadic_ideal_norms.1] at H
  exact (by decide : ¬(2:ℤ)∣-23) H

theorem dyadic_ideal_factorization :
    Ideal.span {(2:O)}=(Ideal.span {piOne})^2*(Ideal.span {piTwo})^2 := by
  rw [Ideal.span_singleton_pow,Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton,
    ←mul_pow,dyadic_product]
  apply Ideal.span_singleton_eq_span_singleton.mpr
  exact ⟨dyadic_unit.unit,by rw [dyadic_unit.unit_spec]⟩

#print axioms norm_theta
#print axioms norm_eta
#print axioms units_named
#print axioms dyadic_unit
#print axioms prime_above_two
#print axioms dyadic_ideals_distinct
#print axioms dyadic_ideal_factorization
#print axioms prime_above_three
end
end MixedQuarticOrder
