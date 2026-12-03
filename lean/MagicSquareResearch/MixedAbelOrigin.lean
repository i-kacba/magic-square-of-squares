import MagicSquareResearch.MixedAbelAnchor
import MagicSquareResearch.MixedKummerSeedOrder

/-! The origin gives a trivial moving divisor and forces the anchor multiple to vanish. -/
namespace MagicSquareCenter.MixedAbelRelation
open MixedCantorLog MixedCantorGeometry MixedChabautyDisk
open scoped PowerSeries
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "K" => ℚ_[7]

theorem origin_anchor_exponent (z : Bool) (loc : inDisk z 0)
    (h : (0:ℚ)^2=0*MixedPairHalf.D 0) (m n : ℤ) (f : (FractionRing Affine)ˣ)
    (rel : anchor^n*toPrincipalIdeal Affine (FractionRing Affine) f=(diskDivisor h z)^m) : n=0 := by
  cases z with
  | false => norm_num [inDisk] at loc
  | true =>
    have chart : pointChart 0 0=branch := by simp [pointChart,branch]
    have div : diskDivisor h true=1 := by simp [diskDivisor,chart]
    rw [div,one_zpow] at rel
    have H := congrArg Additive.ofMul (ClassGroup.mk_eq_mk.mpr ⟨f,rel⟩)
    simp only [map_zpow,map_one,ofMul_zpow,ofMul_one] at H
    change n • idealImage anchor=0 at H
    rw [anchor_image,←mul_smul] at H
    have nonzero (k : ℤ) (E : k • classOf seed=0) : k=0 := by
      cases k with
      | ofNat a =>
        cases a with
        | zero => rfl
        | succ a => exact False.elim (MixedKummerPicard.seed_multiple_ne_zero (a+1) (Nat.succ_pos a) E)
      | negSucc a =>
        have N : (a+1) • classOf seed=0 := by simpa only [negSucc_zsmul,neg_eq_zero] using E
        exact False.elim (MixedKummerPicard.seed_multiple_ne_zero _ (by omega) N)
    have := nonzero _ H
    omega

/-- All six finite abscissae are distinct in the remaining reciprocity calculation. -/
theorem disk_uniqueness_of_nonzero_reciprocity
    (periods : ∀ (P : LocalPair seed 32 16 23 14) (Q : LocalPair eleven 39 44 23 7)
      (z : Bool) (a b : O) (t W : O⟦X⟧), differential z a b t W →
      ∀ (x y : ℚ) (h : y^2=x*MixedPairHalf.D x), inDisk z x → x≠0 →
      ∀ (m n : ℤ) (f : (FractionRing Affine)ˣ),
      anchor^n*toPrincipalIdeal Affine (FractionRing Affine) f=(diskDivisor h z)^m →
      (m:K)*primitive (coefficients W) (parameter z x y)=
        (n:K)*((a:K)*anchorIntegral P Q 0+(b:K)*anchorIntegral P Q 1)) :
    MixedGenusTwo.DiskUniqueness := by
  apply disk_uniqueness_of_reciprocity
  intro P Q z a b t W form x y h loc m n f rel
  by_cases zero : x=0
  · subst x
    have hy : y=0 := by simpa only [zero_mul,pow_eq_zero_iff (by decide : 2≠0)] using h
    subst y
    rw [origin_anchor_exponent z loc h m n f rel]
    cases z <;> simp [parameter,primitive,tailTerm]
  · exact periods P Q z a b t W form x y h loc zero m n f rel

#print axioms origin_anchor_exponent
#print axioms disk_uniqueness_of_nonzero_reciprocity
end
end MagicSquareCenter.MixedAbelRelation
