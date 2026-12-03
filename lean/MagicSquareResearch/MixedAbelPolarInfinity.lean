import MagicSquareResearch.MixedAbelPolarCharts
import MagicSquareResearch.MixedAbelDiskDivisorComplete

namespace MagicSquareCenter.MixedAbelPolar
open MixedAbelDiskDivisor MixedCantorLog MixedAbelRelation MixedCantorGeometry
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "K" => ℚ_[7]

/-- At infinity the moving pole uses y/x³ and the opposite order is
at the center, where the normalized reciprocal coordinate vanishes. -/
theorem infinity_polar_data (S : InfinityChart)
    (P : LocalPair seed 32 16 23 14) (Q : LocalPair eleven 39 44 23 7)
    {x y : ℚ} (h : y^2=x*MixedPairHalf.D x) (loc : 7∣x.den)
    (m n : ℤ) (f : (FractionRing Affine)ˣ)
    (rel : anchor^n*toPrincipalIdeal Affine (FractionRing Affine) f=(diskDivisor h false)^m)
    {R : ℝ} (rp : (1:ℝ)/7<R) (rs : R<1) :
    ∃ q : O, (q:K)=(y:K)/(x:K)^3 ∧ PolarData (infinityFunction S f) q m R := by
  obtain ⟨q,u,hy,_,_,fac⟩ := infinity_relation S P Q h loc m n f rel
  refine ⟨q,hy,polar_of_factor _ u q m fac (lt_trans (by norm_num) rp) rs ?_⟩
  rw [hy]
  exact (MixedChabautyDisk.infinity_parameter h loc).1.trans rp.le

#print axioms infinity_polar_data
end
end MagicSquareCenter.MixedAbelPolar
