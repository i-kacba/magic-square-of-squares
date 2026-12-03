import MagicSquareResearch.AxisRankPhysicalSecant
import MagicSquareResearch.AxisRankSupersingular
import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point

/-! Reduction to infinity of the individual physical endpoint differences. -/

namespace MagicSquareAxisRankPhysicalSecant

open MagicSquareAxisRankProgression (E)
open WeierstrassCurve

/-- An integral homogeneous representative of the group difference. -/
def secantRep (m u y y₀ : ℤ) : Fin 3 → ℤ :=
  ![u*secantA m u y y₀, -secantB m u y y₀, u^3]

/-- Dehomogenizing the representative over `ℚ` recovers the group difference. -/
theorem secant_represents_difference {D m u y y₀ : ℤ} (hD : D ≠ 0) (hu : u ≠ 0)
    (hy : y^2=(m+u)^3-D^2*(m+u)) (hy₀ : y₀^2=m^3-D^2*m) :
    let W := (E (D : ℚ)).toProjective
    let R : Fin 3 → ℚ := fun j => secantRep m u y y₀ j
    W.Nonsingular R ∧ Projective.Point.toAffine W R = intPoint hD hy - intPoint hD hy₀ := by
  dsimp
  obtain ⟨hn, he⟩ := physical_difference hD hu hy hy₀
  let R : Fin 3 → ℚ := fun j => secantRep m u y y₀ j
  have huq : (u : ℚ) ≠ 0 := by exact_mod_cast hu
  have hz : R 2 ≠ 0 := by simpa [R, secantRep] using pow_ne_zero 3 huq
  have hx : R 0 / R 2 = (secantA m u y y₀ : ℚ)/(u : ℚ)^2 := by
    simp [R, secantRep]
    field_simp [huq]
  have hy' : R 1 / R 2 = -(secantB m u y y₀ : ℚ)/(u : ℚ)^3 := by
    simp [R, secantRep]
  have hR : (E (D : ℚ)).toProjective.Nonsingular R := by
    apply (Projective.nonsingular_of_Z_ne_zero hz).mpr
    rw [hx, hy']
    exact hn
  change (E (D : ℚ)).toProjective.Nonsingular R ∧ _
  refine ⟨hR, ?_⟩
  change Projective.Point.toAffine (E (D : ℚ)).toProjective R = _
  rw [Projective.Point.toAffine_of_Z_ne_zero hR hz, he, Affine.Point.some.injEq]
  exact ⟨hx, hy'⟩

/-- The representative is primitive at `p` and its reduction is a nonsingular
point at infinity on the reduction of the physical model. -/
theorem secant_reduces_to_infinity {p : ℕ} [Fact p.Prime] (hp : 2 < p) {D m u y y₀ : ℤ}
    (hpu : (p : ℤ) ∣ u) (hy₀ : ¬ (p : ℤ) ∣ y₀) (hori : (p : ℤ) ∣ y-y₀) :
    let W := (MagicSquareAxisRankSupersingular.curve (D : ZMod p)).toProjective
    let R : Fin 3 → ZMod p := fun j => secantRep m u y y₀ j
    R 1 ≠ 0 ∧ W.Nonsingular R ∧ Projective.Point.toAffine W R = 0 := by
  let W := (MagicSquareAxisRankSupersingular.curve (D : ZMod p)).toProjective
  let R : Fin 3 → ZMod p := fun j => secantRep m u y y₀ j
  have hu := (ZMod.intCast_zmod_eq_zero_iff_dvd u p).mpr hpu
  have hB := mt (ZMod.intCast_zmod_eq_zero_iff_dvd (secantB m u y y₀) p).mp
    (secant_denominator_unit hp hpu hy₀ hori)
  have hrep : R = (-(secantB m u y y₀ : ZMod p)) • ![0, 1, 0] := by
    rw [Projective.smul_fin3]
    funext j
    fin_cases j <;> simp [R, secantRep, hu]
  have hunit := (neg_ne_zero.mpr hB).isUnit
  change R 1 ≠ 0 ∧ W.Nonsingular R ∧ Projective.Point.toAffine W R = 0
  rw [hrep, Projective.Point.toAffine_smul _ hunit, Projective.Point.toAffine_zero,
    Projective.nonsingular_smul _ hunit]
  exact ⟨by simpa [Projective.smul_fin3_ext] using hB, Projective.nonsingular_zero, rfl⟩

#print axioms secant_represents_difference
#print axioms secant_reduces_to_infinity

end MagicSquareAxisRankPhysicalSecant
