import MagicSquareResearch.MixedKummerRelativeNorm
import MagicSquareResearch.MixedQuarticOrderField

/-! The second descent coordinate at good primes of the quartic field. -/
namespace MagicSquareCenter.MixedKummerRelative

open IsDedekindDomain NumberField MixedDescentValuations
open MixedQuarticOrder (K theta thetaInt theta_relation coe_thetaInt)
open scoped NumberField BigOperators
noncomputable section

/-- All places away from 2, 3 and 37 are good. At 37 the sole possible
exception lies on the repeated factor X-11. -/
def GoodPlace (v : HeightOneSpectrum (𝓞 K)) : Prop :=
  ((2:𝓞 K)∉v.asIdeal ∧ (3:𝓞 K)∉v.asIdeal ∧ (37:𝓞 K)∉v.asIdeal) ∨
    ((37:𝓞 K)∈v.asIdeal ∧ thetaInt-11∉v.asIdeal)

theorem quartic_37_decomposition {R : Type*} [CommRing R] (x : R) :
    MixedQuarticOrder.quartic x=(x-11)^2*(x^2+6*x+26)+37*(3*x^2-2*x-85) := by
  unfold MixedQuarticOrder.quartic
  ring

/-- In characteristic 37 the simple quadratic factor is X²+6X+26.
An ideal on this factor cannot also contain theta-11. -/
theorem goodPlace_quadratic37 (v : HeightOneSpectrum (𝓞 K))
    (p : (37:𝓞 K)∈v.asIdeal) (factor : thetaInt^2+6*thetaInt+26∈v.asIdeal) :
    GoodPlace v := by
  refine Or.inr ⟨p,?_⟩
  intro bad
  have E : thetaInt^2+6*thetaInt+26-(thetaInt-11)*(thetaInt+17)=213 := by ring
  have A : (213:𝓞 K)∈v.asIdeal := E ▸ v.asIdeal.sub_mem factor
    (v.asIdeal.mul_mem_right (thetaInt+17) bad)
  have B := v.asIdeal.sub_mem (v.asIdeal.mul_mem_left (4:𝓞 K) A)
    (v.asIdeal.mul_mem_left (23:𝓞 K) p)
  norm_num at B
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr B)

/-- Above 37 the good places are exactly those on the simple factor. -/
theorem goodPlace_at_37_iff (v : HeightOneSpectrum (𝓞 K)) (p : (37:𝓞 K)∈v.asIdeal) :
    GoodPlace v ↔ thetaInt^2+6*thetaInt+26∈v.asIdeal := by
  refine ⟨?_,goodPlace_quadratic37 v p⟩
  intro good
  have away : thetaInt-11∉v.asIdeal := by
    rcases good with h|h
    · exact (h.2.2 p).elim
    · exact h.2
  have root : MixedQuarticOrder.quartic thetaInt=0 := by
    apply RingOfIntegers.coe_injective
    simpa [MixedQuarticOrder.quartic,map_ofNat] using theta_relation
  have E := quartic_37_decomposition thetaInt
  rw [root] at E
  have R : (thetaInt-11)^2*(thetaInt^2+6*thetaInt+26)=
      -(37*(3*thetaInt^2-2*thetaInt-85)) := by linear_combination -E
  have M : (thetaInt-11)^2*(thetaInt^2+6*thetaInt+26)∈v.asIdeal := by
    rw [R]
    exact v.asIdeal.neg_mem (v.asIdeal.mul_mem_right _ p)
  apply (v.isPrime.mem_or_mem M).resolve_left
  intro sq
  rw [pow_two] at sq
  exact away ((v.isPrime.mem_or_mem sq).elim id id)

variable {L : Type*} [Field L] [NumberField L] [Algebra K L]

private theorem branch_root : quintic (algebraMap K L theta)=0 := by
  have E : quintic theta=0 := by
    change theta*MixedQuarticOrder.quartic theta=0
    rw [theta_relation,mul_zero]
  simpa only [quintic,map_mul,map_add,map_sub,map_pow,map_one,map_ofNat,map_zero]
    using congrArg (algebraMap K L) E

private theorem lift_good (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    (hov : w.asIdeal.LiesOver v.asIdeal) (good : GoodPlace v) :
    let V := w.valuation L
    (V (2:L)=1 ∧ V (3:L)=1 ∧ V (37:L)=1) ∨
      (V (37:L)<1 ∧ ¬V (algebraMap K L theta-11)<1) := by
  let _ : w.asIdeal.LiesOver v.asIdeal := hov
  have mem (a : 𝓞 K) :
      algebraMap (𝓞 K) (𝓞 L) a∈w.asIdeal ↔ a∈v.asIdeal := by
    rw [w.asIdeal.over_def v.asIdeal]
    rfl
  have unit (a : 𝓞 K) (H : a∉v.asIdeal) :
      w.valuation L (algebraMap K L (a:K))=1 := by
    change w.valuation L ((algebraMap (𝓞 K) (𝓞 L) a : 𝓞 L):L)=1
    rw [w.valuation_of_algebraMap,w.intValuation_eq_one_iff]
    exact fun h => H ((mem a).mp h)
  have small (a : 𝓞 K) (H : a∈v.asIdeal) :
      w.valuation L (algebraMap K L (a:K))<1 := by
    change w.valuation L ((algebraMap (𝓞 K) (𝓞 L) a : 𝓞 L):L)<1
    rw [w.valuation_of_algebraMap,w.intValuation_lt_one_iff_mem]
    exact (mem a).mpr H
  rcases good with ⟨h2,h3,h37⟩|⟨h37,away⟩
  · exact Or.inl ⟨by simpa [map_ofNat] using unit 2 h2,by simpa [map_ofNat] using unit 3 h3,
      by simpa [map_ofNat] using unit 37 h37⟩
  · have H : w.valuation L (algebraMap K L theta-11)=1 := by
      simpa [map_sub,map_ofNat] using unit (thetaInt-11) away
    exact Or.inr ⟨by simpa [map_ofNat] using small 37 h37,by rw [H]; exact lt_irrefl _⟩

/-- A closed point on the base-changed curve has an even local exponent
in its normed second descent coordinate. The formula includes the regularized
value when its abscissa is the branch root. -/
theorem closed_point_beta [DecidableEq L] (v : HeightOneSpectrum (𝓞 K))
    (good : GoodPlace v) {x y : L} (eqn : y^2=quintic x) :
    IsSquare (v.valuation K (Algebra.norm K (branchEvaluation x (algebraMap K L theta)))) :=
  norm_parity v _ (fun w hov =>
    good_branch_evaluation (w.valuation L) eqn branch_root (lift_good v w hov good))

/-- The second coordinate on a finite integral combination of closed
points of the curve over K. The residue fields may have any degree. -/
theorem divisor_beta {ι : Type*} (S : Finset ι) (L : ι → Type*)
    [∀ i, Field (L i)] [∀ i, NumberField (L i)] [∀ i, Algebra K (L i)]
    [∀ i, DecidableEq (L i)] (x y : (i : ι) → L i) (n : ι → ℤ)
    (eqn : ∀ i ∈ S, y i ^ 2=quintic (x i))
    (v : HeightOneSpectrum (𝓞 K)) (good : GoodPlace v) :
    IsSquare (v.valuation K (∏ i ∈ S,
      (Algebra.norm K (branchEvaluation (x i) (algebraMap K (L i) theta)))^n i)) := by
  rw [map_prod]
  apply Finset.isSquare_prod
  intro i hi
  rw [map_zpow₀]
  exact (closed_point_beta v good (eqn i hi)).zpow (n i)

#print axioms goodPlace_at_37_iff
#print axioms closed_point_beta
#print axioms divisor_beta

end
end MagicSquareCenter.MixedKummerRelative
