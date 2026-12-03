import MagicSquareResearch.MixedAbelMovingReciprocalSheet
import MagicSquareResearch.MixedAbelGlobalDiskLog
import MagicSquareResearch.MixedAbelIdenticalFractionOrder

/-! The centered residue of a finite logarithm at the noncentral rational point of the infinity disk. -/
namespace MagicSquareCenter.MixedAbelMovingReciprocal
open MixedAbelGlobalDisk MixedAbelGlobalResidue MixedAbelDiskDivisor MixedAbelPolar MixedAbelTraceSupport
open MixedAbelRelation (differential)
open MixedAbelSpecialization (modelPolynomial)
open MixedAbelIdenticalFraction (ofScalar reciprocalFunction)
open MixedCantorGeometry (Affine)
open Polynomial hiding factor
open scoped PowerSeries LaurentSeries
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "Q₇" => ℚ_[7]
local notation "F" => FractionRing Affine
local instance : Algebra ℚ FunctionField := (ofScalar.comp (Rat.castHom Q₇)).toAlgebra

def logDifferential {a b : O} {v W : O⟦X⟧} (form : differential false a b v W)
    (f : F) (c : Q₇ˣ) (N : ℕ) : FunctionField :=
  aeval (reciprocalFunction (chart form) f/ofScalar (c:Q₇)-1) (MixedAbelBoundary.logPartial N) *
    frac (includeSeries W)

def sheetResidue {K : Type*} [Field K] [CharZero K] [Algebra Q₇ K]
    (x : ℚ) (a b : O) (B : K⟦X⟧) (f : F) (c : Kˣ) (N : ℕ) : K :=
  let p := logApprox f c N
  residue (sheet (finite (x:K) p.re) (finite (x:K) p.im)
    (finite (x:K) (RatFunc.C (integralMap a)+RatFunc.C (integralMap b)*RatFunc.X)) (ps B))

theorem moving_log_residue {x y : ℚ} (curve : y^2=x*MixedPairHalf.D x) (hx : 7∣x.den)
    (a b : O) (v W : O⟦X⟧) (form : differential false a b v W)
    (q : O) (hq : ‖q‖<1) (eq : (q:Q₇)=(y:Q₇)/(x:Q₇)^3)
    (B : Q₇⟦X⟧) (yc : B.constantCoeff=(y:Q₇)) (H : (ps B)^2=finite (x:Q₇) (pRat (modelPolynomial Q₇)))
    (f : F) (c : Q₇ˣ) (N : ℕ) :
    (localExpansion q hq (logDifferential form f c N)).coeff (-1)=sheetResidue x a b B f c N := by
  obtain ⟨e,z,hy,A,B',R⟩ := moving_sheet curve hx a b v W form q hq eq B yc H
  have P := localExpansion_logApprox e z hy (reciprocalFunction (chart form)) q hq
    (by simpa only [localInfinityExpansion,RingHom.comp_apply,extendLaurent_self] using A)
    (by simpa only [localInfinityExpansion,RingHom.comp_apply,extendLaurent_self] using B') f c N
  let p := logApprox f c N
  have G := R p.re p.im
  change residue (pairExpansion e z hy p*ps (shifted (K:=Q₇) q hq W))=_ at G
  have J : localExpansion q hq (frac (includeSeries W))=ps (shifted (K:=Q₇) q hq W) := by
    simpa only [extendLaurent_self] using (localExpansion_integral (K:=Q₇) q hq W)
  change residue (localExpansion q hq (logDifferential form f c N))=_
  rw [logDifferential,map_mul,J,←P]
  exact G

variable {K : Type*} [Field K] [CharZero K] [Algebra Q₇ K]

omit [CharZero K] in
private theorem extended_scalar (c : Q₇) :
    extendLaurent (K:=K) (MixedAbelGlobalResidue.scalar c)=MixedAbelGlobalResidue.scalar (algebraMap Q₇ K c) := by
  rw [←ps_C,extended_ps,PowerSeries.map_C,ps_C]

/-- Comparison after extension of the residue field, for a chosen global
finite sheet with the actual ordinate at its center. -/
theorem moving_log_residue_over {x y : ℚ} (curve : y^2=x*MixedPairHalf.D x) (hx : 7∣x.den)
    (a b : O) (v W : O⟦X⟧) (form : differential false a b v W)
    (q : O) (hq : ‖q‖<1) (eq : (q:Q₇)=(y:Q₇)/(x:Q₇)^3)
    (B : K⟦X⟧) (yc : B.constantCoeff=(y:K)) (H : (ps B)^2=finite (x:K) (pRat (modelPolynomial K)))
    (f : F) (c : Q₇ˣ) (N : ℕ) :
    algebraMap Q₇ K ((localExpansion q hq (logDifferential form f c N)).coeff (-1)) =
      sheetResidue x a b B f (Units.map (algebraMap Q₇ K).toMonoidHom c) N := by
  let D := localInfinityExpansion (K:=K) (chart form) q hq
  let k := Units.map (algebraMap Q₇ K).toMonoidHom c
  obtain ⟨e,z,hy,A,B',R⟩ := moving_sheet curve hx a b v W form q hq eq B yc H
  have P := logApprox_expansion e z hy D A B' f k N
  let E := (extendLaurent (K:=K)).comp (localExpansion q hq)
  have scalar_eq : E (ofScalar (c:Q₇))=MixedAbelGlobalResidue.scalar (k:K) := by
    change extendLaurent (K:=K) (localExpansion q hq (ofScalar (c:Q₇)))=_
    rw [localExpansion_scalar,extended_scalar]; rfl
  have C : E.comp (algebraMap ℚ FunctionField)=algebraMap ℚ K⸨X⸩ := RingHom.ext_rat _ _
  have log_eq :
      E (aeval (reciprocalFunction (chart form) f/ofScalar (c:Q₇)-1) (MixedAbelBoundary.logPartial N))=
      pairExpansion e z hy (logApprox f k N) := by
    rw [P,aeval_def,aeval_def,hom_eval₂,C,map_sub,map_div₀,map_one,scalar_eq]
    rfl
  have W_eq : E (frac (includeSeries W))=ps (shifted (K:=K) q hq W) := localExpansion_integral q hq W
  let p := logApprox f k N
  have G := R p.re p.im
  change residue (pairExpansion e z hy p*ps (shifted (K:=K) q hq W))=_ at G
  change algebraMap Q₇ K (residue (localExpansion q hq _))=_
  rw [←extended_residue]
  change residue (E (logDifferential form f c N))=_
  rw [logDifferential,map_mul,log_eq,W_eq]
  exact G

/-- The nonintegral rational point selects an integral parameter and a signed
finite sheet. Both choices work simultaneously for all finite logarithms. -/
theorem rational_moving_residue {x y : ℚ} (curve : y^2=x*MixedPairHalf.D x) (hx : 7∣x.den)
    (a b : O) (v W : O⟦X⟧) (form : differential false a b v W) :
    ∃ B : K⟦X⟧, B.constantCoeff=(y:K) ∧ (ps B)^2=finite (x:K) (pRat (modelPolynomial K)) ∧
      ∀ (f : F) (c : Q₇ˣ) (N : ℕ),
      algebraMap Q₇ K ((localExpansion (movingParameter curve hx) (moving_small curve hx)
        (aeval (infinityFunction (chart form) f/ofScalar (c:Q₇)-1) (MixedAbelBoundary.logPartial N)*
          frac (includeSeries W))).coeff (-1))=
        sheetResidue x a b B f (Units.map (algebraMap Q₇ K).toMonoidHom c) N := by
  obtain ⟨B,hB,H⟩ := moving_sheet_exists (K:=K) curve hx a b v W form
  refine ⟨B,hB,H,fun f c N => ?_⟩
  simpa only [logDifferential,MixedAbelIdenticalFraction.reciprocalFunction_eq_infinityFunction] using
    moving_log_residue_over curve hx a b v W form (movingParameter curve hx) (moving_small curve hx)
      rfl B hB H f c N

#print axioms rational_moving_residue
#print axioms moving_log_residue
#print axioms moving_log_residue_over
end
end MagicSquareCenter.MixedAbelMovingReciprocal
