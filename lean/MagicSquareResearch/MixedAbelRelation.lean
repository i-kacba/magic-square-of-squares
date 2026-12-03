import MagicSquareResearch.MixedDescentRank
import MagicSquareResearch.MixedMumfordNormalClass

/-! Principal functions for the divisor relations used by Chabauty at seven. -/
namespace MagicSquareCenter.MixedAbelRelation
open Polynomial MixedCantorLog MixedCantorGeometry MixedMumfordNormal MixedDescentImage
open scoped nonZeroDivisors
noncomputable section

/-- An invertible fractional ideal of the affine coordinate ring. -/
abbrev IdealUnit := (FractionalIdeal Affine⁰ (FractionRing Affine))ˣ

def chartIdeal (A : Chart) (v : Valid A) : IdealUnit := (mumford_isUnit v.1 v.2.2.2.2).unit

def idealImage (B : IdealUnit) : AffinePicard := Additive.ofMul (ClassGroup.mk (FractionRing Affine) B)

theorem ideal_chart (A : Chart) (v : Valid A) : idealImage (chartIdeal A v)=classOf A :=
  semiClass_of_valid (semi_of_valid v) v

/-- This particular divisor has degree zero in each residue disk of its support. -/
def anchor : IdealUnit := chartIdeal eleven eleven_valid / chartIdeal seed seed_valid

theorem anchor_image : idealImage anchor=(10:ℤ) • classOf seed := by
  change Additive.ofMul (ClassGroup.mk (FractionRing Affine) (_ / _))=_
  rw [_root_.map_div,ofMul_div]
  change idealImage (chartIdeal eleven eleven_valid)-idealImage (chartIdeal seed seed_valid)=_
  rw [ideal_chart,ideal_chart,MixedCantorGeometry.eleven_class]
  simp only [ofNat_zsmul]
  abel

def pointChart (x y : ℚ) : Chart := ⟨X-C x,C y⟩

theorem point_valid {x y : ℚ} (h : y^2=x*MixedPairHalf.D x) : Valid (pointChart x y) := by
  refine ⟨monic_X_sub_C x,by simp [pointChart],by simp [pointChart],by simp [pointChart],?_⟩
  apply dvd_iff_isRoot.mpr
  simpa only [pointChart,IsRoot,eval_sub,eval_pow,eval_C,curve_eval,sub_eq_zero] using h.symm

/-- The branch point represents the center of the zero disk. The unit ideal
represents infinity, which is absent from the affine curve. -/
def diskDivisor {x y : ℚ} (h : y^2=x*MixedPairHalf.D x) (atZero : Bool) : IdealUnit :=
  chartIdeal (pointChart x y) (point_valid h) /
    (if atZero then chartIdeal branch branch_valid else 1)

/-- The rational function realizes the relation on the actual affine curve.
Its divisor at infinity is determined by the finite part. -/
theorem principal_multiple [Module.Finite ℤ AffinePicard]
    (C : KummerData AffinePicard (classOf branch) (classOf seed)) (B : IdealUnit) :
    ∃ (m n : ℤ) (f : (FractionRing Affine)ˣ), m≠0 ∧
      (anchor^n)*toPrincipalIdeal Affine (FractionRing Affine) f=B^m := by
  have two : 2 • classOf branch=0 := by simpa only [two_nsmul] using classOf_branch_two
  obtain ⟨r,⟨k,hk⟩,all⟩ := common_multiplier C two
  obtain ⟨n,E⟩ := all (idealImage B)
  let m := 10*(2*r)
  have h : m • idealImage B=n • idealImage anchor := by
    rw [anchor_image]
    dsimp only [m]
    rw [mul_smul,E,smul_comm]
  have eq : ClassGroup.mk (FractionRing Affine) (anchor^n)=
      ClassGroup.mk (FractionRing Affine) (B^m) := by
    apply Additive.ofMul.injective
    simpa only [map_zpow,ofMul_zpow,idealImage] using h.symm
  obtain ⟨f,F⟩ := ClassGroup.mk_eq_mk.mp eq
  exact ⟨m,n,f,by dsimp [m]; omega,F⟩

#print axioms principal_multiple
#print axioms point_valid
end
end MagicSquareCenter.MixedAbelRelation
