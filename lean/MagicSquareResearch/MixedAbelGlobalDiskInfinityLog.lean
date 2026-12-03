import MagicSquareResearch.MixedAbelGlobalDiskInfinity
import MagicSquareResearch.MixedAbelGlobalDiskFunction
import MagicSquareResearch.MixedAbelGlobalDiskLog

/-! The finite logarithm residue at the center of the infinity disk. -/
namespace MagicSquareCenter.MixedAbelGlobalDisk

open Polynomial MixedAbelGlobalResidue MixedAbelDiskDivisor MixedAbelPolar MixedAbelTraceSupport
open MixedAbelSpecialization (modelPolynomial modelPolynomial_degree)
open MixedAbelIdenticalFraction (ofScalar reciprocalFunction)
open MixedAbelRelation (differential)
open scoped PowerSeries LaurentSeries

noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "Q₇" => ℚ_[7]
local notation "F" => FractionRing MixedCantorGeometry.Affine
local instance : Algebra ℚ FunctionField := (ofScalar.comp (Rat.castHom Q₇)).toAlgebra

def infinityLogDifferential {a b : O} {v W : O⟦X⟧} (form : differential false a b v W)
    (f : F) (c : Q₇ˣ) (N : ℕ) : FunctionField :=
  aeval (reciprocalFunction ⟨v,form.1,form.2.1⟩ f/ofScalar (c:Q₇)-1)
    (MixedAbelBoundary.logPartial N)*frac (includeSeries W)

/-- The Laurent residue of the actual finite logarithm at w=0 agrees
with the trace residue at infinity. -/
theorem strict_infinity_disk_trace (a b : O) (v W : O⟦X⟧) (form : differential false a b v W)
    (hq : ‖(0:O)‖<1) (f : F) (c : Q₇ˣ) (N : ℕ) :
    let R := logApprox f c N
    let A := RatFunc.C (integralMap a)+RatFunc.C (integralMap b)*RatFunc.X
    residue (localExpansion 0 hq (infinityLogDifferential form f c N))=resInfinity (R.im*A) := by
  let S : InfinityChart := ⟨v,form.1,form.2.1⟩
  let z := shifted (K:=Q₇) 0 hq v
  let R := logApprox f c N
  have m : (modelPolynomial Q₇).Monic := by
    change (modelPolynomial Q₇).coeff (modelPolynomial Q₇).natDegree=1
    rw [modelPolynomial_degree]
    simp [modelPolynomial,coeff_X_pow,coeff_C_mul,coeff_X]
  obtain ⟨U,U0,H⟩ := exists_infinity_chart _ m (modelPolynomial_degree Q₇)
  obtain ⟨s,s0,s1,X,Y,G⟩ := shifted_infinity_disk_residue v W form.1 form.2.1 a b form.2.2
    U (U0.symm ▸ one_ne_zero) H hq R.re R.im
  let L := laurentSubst s s0 s1
  let e := L.comp (squareSubst.comp infinity)
  let y := (T:Q₇⸨X⸩)/(ps z)^3
  have Y' : L (((T:Q₇⸨X⸩)^5)⁻¹*squareSubst (ps U))=y := Y
  have Q : y^2=e (pRat (modelPolynomial Q₇)) := by
    rw [←Y',←map_pow,H]
    rfl
  obtain ⟨hX,hY⟩ := infinity_expansion_xy S 0 hq
  have wE : ps (shifted (K:=Q₇) 0 hq PowerSeries.X)=(T:Q₇⸨X⸩) := by
    rw [shifted_X,map_zero,map_zero,add_zero,ps_X]
  rw [wE] at hY
  have P := localExpansion_logApprox e y Q (reciprocalFunction S) 0 hq
    (hX.trans X.symm) hY f c N
  have J : localExpansion 0 hq (frac (includeSeries W))=ps (shifted (K:=Q₇) 0 hq W) := by
    simpa only [extendLaurent_self] using (localExpansion_integral (K:=Q₇) 0 hq W)
  rw [infinityLogDifferential,map_mul,J,←P]
  exact G

#print axioms strict_infinity_disk_trace

end
end MagicSquareCenter.MixedAbelGlobalDisk
