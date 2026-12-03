import MagicSquareResearch.MixedAbelDiskDivisorFunction

/-! Mapping the cleared ideal equality retains all signed multiplicities. -/
namespace MagicSquareCenter.MixedAbelDiskDivisor

open MixedCantorLog MixedAbelKernel
open MixedCantorGeometry (Affine mumford)
open MixedAbelRelation (pointChart)
open scoped PowerSeries
noncomputable section

local instance primeSevenAtDivisorFactor : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "K" => ℚ_[7]
local notation "T" => (PowerSeries.X : Series)

abbrev frac (a : Disk) : FunctionField := algebraMap Disk FunctionField a

private theorem frac_ne_zero {a : Disk} (h : a≠0) : frac a≠0 := by
  simpa only [map_zero] using (IsFractionRing.injective Disk FunctionField).ne h

private theorem signed_ratio (a : FunctionField) (an : a≠0) (n : ℤ) :
    a^n.toNat/a^(-n).toNat=a^n := by
  rw [←zpow_natCast,←zpow_natCast,←zpow_sub₀ an,
    show (n.toNat:ℤ)-((-n).toNat:ℤ)=n by omega]

/-- Equality of the restricted ordinary ideals gives an equality of
functions up to an actual unit of the bounded disk ring. -/
theorem factor_of_ideal_equality {a b e s p c : Disk} (bn : b≠0)
    (en : e≠0) (sn : s≠0) (pn : p≠0) (cn : c≠0) (m n : ℤ)
    (eq : scalarIdeal a *
      ((scalarIdeal e)^n.toNat*(scalarIdeal s)^(-n).toNat *
        ((scalarIdeal c)^m.toNat*(scalarIdeal p)^(-m).toNat)) =
      scalarIdeal b *
      ((scalarIdeal s)^n.toNat*(scalarIdeal e)^(-n).toNat *
        ((scalarIdeal p)^m.toNat*(scalarIdeal c)^(-m).toNat))) :
    ∃ u : Diskˣ, frac a/frac b =
      frac (u:Disk)*((frac s)^n/(frac e)^n)*((frac p)^m/(frac c)^m) := by
  let L := e^n.toNat*s^(-n).toNat*(c^m.toNat*p^(-m).toNat)
  let R := s^n.toNat*e^(-n).toNat*(p^m.toNat*c^(-m).toNat)
  have assoc : Associated (b*R) (a*L) := by
    apply Ideal.span_singleton_eq_span_singleton.mp
    simpa only [scalarIdeal,Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton,L,R]
      using eq.symm
  obtain ⟨u,hu⟩ := assoc
  have lu : L≠0 := by
    apply mul_ne_zero (mul_ne_zero (pow_ne_zero _ en) (pow_ne_zero _ sn))
    exact mul_ne_zero (pow_ne_zero _ cn) (pow_ne_zero _ pn)
  have E := congrArg (algebraMap Disk FunctionField) hu
  simp only [map_mul] at E
  have F : frac a/frac b = frac (u:Disk)*(frac R/frac L) := by
    field_simp [frac_ne_zero bn,frac_ne_zero lu]
    linear_combination -E
  refine ⟨u,F.trans ?_⟩
  have rat : frac R/frac L =
      (frac s)^n/(frac e)^n*((frac p)^m/(frac c)^m) := by
    have H (x : Disk) (xn : x≠0) (k : ℤ) :=
      signed_ratio (frac x) (frac_ne_zero xn) k
    simp only [R,L,map_mul,map_pow]
    rw [←H s sn n,←H e en n,←H p pn m,←H c cn m]
    field_simp [frac_ne_zero en,frac_ne_zero sn,frac_ne_zero pn,frac_ne_zero cn]
  rw [rat,mul_assoc]

/-- Transfer a cleared relation on the original affine curve. The only
inputs on the disk are the four actual images of divisor ideals. -/
theorem restrict_cleared_relation (S : FiniteChart)
    (param : ∃ t : O, S.x=PowerSeries.C t+T ∨ S.y=PowerSeries.C t+T)
    {a b : Affine} (bn : b≠0) {x y : ℚ} (C₀ : Ideal Affine)
    {e s p c : Disk} (en : e≠0) (sn : s≠0) (pn : p≠0) (cn : c≠0)
    (m n : ℤ)
    (Ein : (mumford eleven).map (restrictFinite S)=scalarIdeal e)
    (Sin : (mumford seed).map (restrictFinite S)=scalarIdeal s)
    (Pin : (mumford (pointChart x y)).map (restrictFinite S)=scalarIdeal p)
    (Cin : C₀.map (restrictFinite S)=scalarIdeal c)
    (relation :
      Ideal.span {a} * (((mumford eleven)^n.toNat*(mumford seed)^(-n).toNat) *
        (C₀^m.toNat*(mumford (pointChart x y))^(-m).toNat)) =
      Ideal.span {b} * (((mumford seed)^n.toNat*(mumford eleven)^(-n).toNat) *
        ((mumford (pointChart x y))^m.toNat*C₀^(-m).toNat))) :
    ∃ u : Diskˣ, restrictFunction S param
      (algebraMap Affine (FractionRing Affine) a / algebraMap Affine (FractionRing Affine) b) =
      frac (u:Disk)*((frac s)^n/(frac e)^n)*((frac p)^m/(frac c)^m) := by
  have E := congrArg (Ideal.map (restrictFinite S)) relation
  have M : scalarIdeal (restrictFinite S a) *
      ((scalarIdeal e)^n.toNat*(scalarIdeal s)^(-n).toNat *
        ((scalarIdeal c)^m.toNat*(scalarIdeal p)^(-m).toNat)) =
      scalarIdeal (restrictFinite S b) *
      ((scalarIdeal s)^n.toNat*(scalarIdeal e)^(-n).toNat *
        ((scalarIdeal p)^m.toNat*(scalarIdeal c)^(-m).toNat)) := by
    simpa only [Ideal.map_mul,Ideal.map_pow,Ideal.map_span,Set.image_singleton,
      Ein,Sin,Pin,Cin,scalarIdeal] using E
  have nonzero : restrictFinite S b≠0 := by
    simpa only [map_zero] using (restrict_injective S param).ne bn
  obtain ⟨u,hu⟩ := factor_of_ideal_equality nonzero en sn pn cn m n M
  refine ⟨u,?_⟩
  simpa only [map_div₀,restrictFunction_apply] using hu

#print axioms factor_of_ideal_equality
#print axioms restrict_cleared_relation
end
end MagicSquareCenter.MixedAbelDiskDivisor
