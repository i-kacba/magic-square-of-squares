import MagicSquareResearch.MixedAbelThreeDisks
import MagicSquareResearch.MixedAbelIdenticalFractionInfinity
import MagicSquareResearch.MixedAbelAnnulusProduct

/-! A disk logarithm of the actual normalized rational restriction. -/
namespace MagicSquareCenter.MixedAbelActualExpansions

open MixedAbelRelation (DiskLogExpansion)
open MixedAbelIdenticalFraction (PreparedFraction ofScalar ofSeries)
open MixedAbelDiskDivisor (Disk FunctionField frac factor)
open MixedAbelAnnulusProduct
open MixedAbelBoundary (logPartial)
open MixedAbelPolar (logarithmic_polar_data splitCoefficients)
open scoped PowerSeries
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "K" => ℚ_[7]
local notation "F" => FunctionField
local instance : Algebra ℚ F :=
  ((algebraMap Disk F).comp MixedAbelDiskDivisor.rationalScalar).toAlgebra

/-- All charts use the image of the same scalar unit. -/
def normalize (c : Kˣ) (f : F) : F := f / ofScalar (c : K)

theorem normalize_factorization (c : Kˣ) (f : F) (u : Diskˣ) (q : O) (m : ℤ)
    (fac : f = frac (u : Disk) * (frac (factor q) ^ m / frac (factor 0) ^ m)) :
    ∃ v : Diskˣ, normalize c f =
      frac (v : Disk) * (frac (factor q) ^ m / frac (factor 0) ^ m) := by
  let cD := Units.map MixedAbelDiskDivisor.scalar.toMonoidHom c
  refine ⟨u * cD⁻¹, ?_⟩
  have inv : frac (↑(cD⁻¹) : Disk) = (ofScalar (c : K))⁻¹ := by
    change (↑(Units.map (algebraMap Disk F).toMonoidHom (cD⁻¹)) : F) = _
    rw [map_inv]
    exact Units.val_inv_eq_inv_val _
  change f / ofScalar (c : K) =
    frac ((u : Disk) * (↑(cD⁻¹) : Disk)) *
      (frac (factor q) ^ m / frac (factor 0) ^ m)
  have mul : frac ((u : Disk) * (↑(cD⁻¹) : Disk)) = frac (u : Disk) * frac (↑(cD⁻¹) : Disk) :=
    map_mul (algebraMap Disk F) _ _
  rw [fac, mul, inv, div_eq_mul_inv]
  ac_rfl

/-- The polar pair and the represented finite logarithms belong to one
rational restriction. The parameter is kept integral for centered residues. -/
structure ActualExpansion (f : F) (W : O⟦X⟧) (m : ℤ) (q : K) where
  integralParameter : O
  parameter_eq : (integralParameter : K) = q
  radius : Radius
  radius_lt_one : radius.val < 1
  surrounds : ‖(integralParameter : K)‖ < radius.val
  increment : Series radius
  rep : Rep radius_lt_one (f - 1) increment
  unit : Diskˣ
  factorization : f = frac (unit : Disk) *
    (frac (factor integralParameter) ^ m / frac (factor 0) ^ m)
  expansion : DiskLogExpansion W m q
  radius_eq : expansion.radius = radius.val
  multiplier_eq : expansion.multiplier = (-increment).coeff
  logCoefficients_eq : ∀ j n,
    expansion.logCoefficients j n = (finiteLog increment j).coeff (-((n : ℤ) + 1))

theorem ActualExpansion.finiteLog_rep {f : F} {W : O⟦X⟧} {m : ℤ} {q : K}
    (E : ActualExpansion f W m q) (j : ℕ) :
    Rep E.radius_lt_one (Polynomial.aeval (f - 1) (logPartial j)) (finiteLog E.increment j) :=
  E.rep.finiteLog j

theorem ActualExpansion.residue_eq {f : F} {W : O⟦X⟧} {m : ℤ} {q : K}
    (E : ActualExpansion f W m q) (j : ℕ) :
    E.expansion.residue j = ∑' n : ℕ, MixedChabautyDisk.coefficients W n *
      (finiteLog E.increment j).coeff (-((n : ℤ) + 1)) := by
  simp only [DiskLogExpansion.residue, E.logCoefficients_eq]

/-- Enlarge the radius to surround the polar pair while retaining smallness
of the increment and the representation of the rational function. -/
theorem of_prepared {f : F} {A B N W : O⟦X⟧} {m : ℤ} {q : K}
    (p : PreparedFraction (f - 1) A B) (hA : A = PowerSeries.C (7 : O) * N)
    (hB : B.map (IsLocalRing.residue O) ≠ 0)
    (a : O) (aq : (a : K) = q) (small : ‖q‖ < 1) (u : Diskˣ)
    (fac : f = frac (u : Disk) * (frac (factor a) ^ m / frac (factor 0) ^ m)) :
    Nonempty (ActualExpansion f W m q) := by
  subst q
  have bn : ofSeries B ≠ 0 := by
    intro E
    apply hB
    have H := MixedAbelIdenticalFraction.ofSeries_injective (E.trans (map_zero ofSeries).symm)
    rw [H, map_zero]
  have eq : (f - 1) * ofSeries B = ofSeries A := (eq_div_iff bn).mp p.1
  obtain ⟨r, hr, h, _, _, _, surround, rep, _, bound, tail⟩ :=
    small_prepared_rep f A B N hA hB eq ‖(a : K)‖ small
  obtain ⟨w, M, der, M0, bounded, polar⟩ :=
    logarithmic_polar_data f u a m fac r.property hr surround.le
  let D : DiskLogExpansion W m (a : K) :=
    { multiplier := (-h).coeff
      logDerivative := splitCoefficients w m (a : K)
      radius := r.val
      bound := M
      radius_pos := r.property
      radius_lt_one := hr
      bound_nonneg := M0
      tail := by simpa only [neg_coeff, norm_neg] using tail
      small := by simpa only [MixedAbelBoundary.gaussBound, neg_coeff, norm_neg] using bound
      bounded := bounded
      polar := polar
      logCoefficients := fun j n => (finiteLog h j).coeff (-((n : ℤ) + 1))
      derivative := actual_finite_log rep w m a surround der }
  exact ⟨⟨a, rfl, r, hr, surround, h, rep, u, fac, D, rfl, rfl, fun _ _ => rfl⟩⟩

#print axioms normalize_factorization
#print axioms ActualExpansion.finiteLog_rep
#print axioms ActualExpansion.residue_eq
#print axioms of_prepared

end
end MagicSquareCenter.MixedAbelActualExpansions
