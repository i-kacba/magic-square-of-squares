import MagicSquareResearch.MixedDescentValuations
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.FractionalIdeal.Norm

/-! The rational coordinate of a closed-point descent evaluation has
absolute norm in the trivial squareclass, at every point degree. -/
namespace MagicSquareCenter.MixedDescentValuations

open IsDedekindDomain NumberField
open scoped NumberField nonZeroDivisors BigOperators
noncomputable section

private theorem ideal_square_of_values {R : Type*} [CommRing R] [IsDedekindDomain R]
    (a : R) (S : ∀ v : HeightOneSpectrum R, IsSquare (v.intValuation a)) :
    IsSquare (Ideal.span {a}) := by
  classical
  by_cases hn : a=0
  · subst a
    rw [Ideal.span_singleton_zero]
    exact ⟨0,by simp⟩
  let I := Ideal.span {a}
  have nz : I≠0 := by simpa [I] using hn
  change IsSquare I
  rw [←Ideal.finprod_heightOneSpectrum_factorization nz,finprod_def,
    dif_pos (Ideal.hasFiniteMulSupport nz)]
  apply Finset.isSquare_prod
  intro v _
  obtain ⟨z,hz⟩ := (S v).exists_sq
  rw [v.intValuation_if_neg hn] at hz
  have E := congrArg WithZero.log hz
  rw [WithZero.log_exp,WithZero.log_pow] at E
  let n := (Associates.mk v.asIdeal).count (Associates.mk I).factors
  change -(n:ℤ)=2 • WithZero.log z at E
  have even : n=2*(n/2) := by simp only [two_nsmul] at E; omega
  change IsSquare (v.asIdeal^n)
  exact (isSquare_iff_exists_sq _).mpr ⟨v.asIdeal^(n/2),by rw [←pow_mul]; congr 1; omega⟩

private theorem integral_norm_square {K : Type*} [Field K] [NumberField K]
    (a : 𝓞 K) (S : ∀ v : HeightOneSpectrum (𝓞 K), IsSquare (v.valuation K (a:K))) :
    IsSquare |Algebra.norm ℚ (a:K)| := by
  have H := ideal_square_of_values a (fun v => by simpa only [v.valuation_of_algebraMap] using S v)
  obtain ⟨I,hI⟩ := H.exists_sq
  rw [←FractionalIdeal.absNorm_span_singleton (R:=𝓞 K),
    ←FractionalIdeal.coeIdeal_span_singleton,hI,FractionalIdeal.coeIdeal_pow,map_pow]
  exact (isSquare_iff_exists_sq _).mpr ⟨_,rfl⟩

/-- Finiteness of the class group and principality of the square-root ideal
are unnecessary here: taking its absolute ideal norm gives the rational square. -/
theorem absolute_norm_square_of_local_values {K : Type*} [Field K] [NumberField K]
    (x : K) (S : ∀ v : HeightOneSpectrum (𝓞 K), IsSquare (v.valuation K x)) :
    IsSquare |Algebra.norm ℚ x| := by
  obtain ⟨a,b,hb,hx⟩ := IsFractionRing.div_surjective (𝓞 K) x
  have bn : (b:K)≠0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have E : ((a*b:𝓞 K):K)=x*(b:K)^2 := by
    change (↑a:K)*(↑b:K)=x*(b:K)^2
    rw [←hx]
    field_simp [bn]
  have H := integral_norm_square (a*b) (fun v => by
    rw [E,map_mul,map_pow]
    exact (S v).mul ((isSquare_iff_exists_sq _).mpr ⟨_,rfl⟩))
  obtain ⟨s,hs⟩ := H.exists_sq
  rw [E,map_mul,map_pow,abs_mul,abs_pow] at hs
  have nz : |Algebra.norm ℚ (b:K)|≠0 := abs_ne_zero.mpr ((Algebra.norm_ne_zero_iff).mpr bn)
  exact (isSquare_iff_exists_sq _).mpr ⟨s/|Algebra.norm ℚ (b:K)|,by
    rw [div_pow,eq_div_iff (pow_ne_zero _ nz)]
    exact hs⟩

theorem closed_point_abscissa {K : Type*} [Field K] [NumberField K] {x y : K}
    (eqn : y^2=quintic x) : IsSquare |Algebra.norm ℚ x| :=
  absolute_norm_square_of_local_values x (fun v => abscissa_value (v.valuation K) eqn)

/-- The first coordinate of the descent on a finite integral combination
of closed points, with the regularized value D(0)=1 at the branch point. -/
theorem divisor_abscissa {ι : Type*} (S : Finset ι) (K : ι → Type*)
    [∀ i, Field (K i)] [∀ i, NumberField (K i)] [∀ i, DecidableEq (K i)]
    (x y : (i : ι) → K i) (n : ι → ℤ) (eqn : ∀ i ∈ S, y i ^ 2 = quintic (x i)) :
    IsSquare |∏ i ∈ S, (Algebra.norm ℚ (if x i=0 then 1 else x i)) ^ n i| := by
  rw [Finset.abs_prod]
  apply Finset.isSquare_prod
  intro i hi
  rw [abs_zpow]
  apply IsSquare.zpow
  split
  · simp
  · exact closed_point_abscissa (eqn i hi)

#print axioms divisor_abscissa

#print axioms closed_point_abscissa
end
end MagicSquareCenter.MixedDescentValuations
