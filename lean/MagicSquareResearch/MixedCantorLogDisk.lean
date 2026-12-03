import MagicSquareResearch.MixedCantorLog
import MagicSquareResearch.MixedChabautyDisk

/-! The rank-one and Abel–Jacobi hypotheses needed to deduce disk uniqueness
from the certified direction and the two analytic disk charts. -/
namespace MagicSquareCenter.MixedCantorLog

open scoped PowerSeries
open MixedChabautyDisk
noncomputable section

local instance primeSevenAtLogDisk : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "Z₇" => ℤ_[7]
local notation "Q₇" => ℚ_[7]

private def pairForm (a b : Z₇) : (Z₇ × Z₇) →+ Z₇ where
  toFun z := a*z.1+b*z.2
  map_zero' := by simp
  map_add' x y := by
    change a*(x.1+y.1)+b*(x.2+y.2) = (a*x.1+b*x.2)+(a*y.1+b*y.2)
    ring

private theorem annihilates_of_common_multiple {K : Type*} [AddCommGroup K]
    (log : K →+ (Z₇×Z₇)) {A B : K} {a b : Z₇}
    (ann : a*(log A).1+b*(log A).2=0)
    (relation : ∃ m n : ℤ, m≠0 ∧ m • B=n • A) :
    a*(log B).1+b*(log B).2=0 := by
  obtain ⟨m,n,hm,h⟩ := relation
  have E := congrArg (⇑((pairForm a b).comp log)) h
  change ((pairForm a b).comp log) (m • B) = ((pairForm a b).comp log) (n • A) at E
  rw [map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul] at E
  change (m:Z₇)*(a*(log B).1+b*(log B).2)=(n:Z₇)*(a*(log A).1+b*(log A).2) at E
  rw [ann, mul_zero] at E
  exact (mul_eq_zero.mp E).resolve_left (Int.cast_ne_zero.mpr hm)

/-- In the genuine Jacobian, the common-multiple hypothesis follows from rank
one with non-torsion anchor. The two Abel–Jacobi hypotheses identify the local
primitives of the same regular differential with its abelian integral. -/
theorem disk_uniqueness_of_rank_one_log {K : Type*} [AddCommGroup K]
    (log : K →+ (Z₇×Z₇)) (anchor : K) (direction : reduceDirection (log anchor)=(4,3))
    (rankOne : ∀ B : K, ∃ m n : ℤ, m≠0 ∧ m • B=n • anchor)
    (affineLaw : ∀ (a b : Z₇) (t W : Z₇⟦X⟧),
      t.constantCoeff=0 →
      Polynomial.aeval t (zeroPolynomial Z₇)=(PowerSeries.X:Z₇⟦X⟧)^2 →
      W*(2*PowerSeries.X)=(PowerSeries.C a+PowerSeries.C b*t)*PowerSeries.derivative Z₇ t →
      ∀ x w : ℚ, w^2=x*MixedPairHalf.D x → 7∣x.num.natAbs →
      ∃ B : K, primitive (coefficients W) (w:Q₇)=
        7*((a*(log B).1+b*(log B).2 : Z₇) : Q₇))
    (infinityLaw : ∀ (a b : Z₇) (t W : Z₇⟦X⟧),
      t.constantCoeff=0 →
      Polynomial.aeval t (infinityPolynomial Z₇)=(PowerSeries.X:Z₇⟦X⟧)^2 →
      W*(2*PowerSeries.X)=(PowerSeries.C (-b)+PowerSeries.C (-a)*t)*PowerSeries.derivative Z₇ t →
      ∀ x w : ℚ, w^2=x*MixedPairHalf.D x → 7∣x.den →
      ∃ B : K, primitive (coefficients W) ((w:Q₇)/(x:Q₇)^3)=
        7*((a*(log B).1+b*(log B).2 : Z₇) : Q₇)) :
    MixedGenusTwo.DiskUniqueness := by
  obtain ⟨a,b,ha,hb,ann⟩ := exists_unit_annihilator (log anchor) direction
  obtain ⟨t,W,ht,hg,hw,heq⟩ := zero_chart a b
  obtain ⟨v,V,hv,hf,hV,hVe⟩ := infinity_chart a b
  refine disk_uniqueness_of_primitive_vanishing W V (by simpa only [hw] using ha)
    (by simpa only [hV] using hb.neg) ?_ ?_
  · intro x w Y hx
    obtain ⟨B,hB⟩ := affineLaw a b t W ht hg heq x w Y hx
    rw [hB, annihilates_of_common_multiple log ann (rankOne B)]
    simp
  · intro x w Y hx
    obtain ⟨B,hB⟩ := infinityLaw a b v V hv hf hVe x w Y hx
    rw [hB, annihilates_of_common_multiple log ann (rankOne B)]
    simp

#print axioms disk_uniqueness_of_rank_one_log

end
end MagicSquareCenter.MixedCantorLog

