import MagicSquareResearch.MixedAbelDiskDivisorChart
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Algebraic.Integral

/-! The finite restrictions are injective, so rational functions pull back. -/
namespace MagicSquareCenter.MixedAbelDiskDivisor

open Polynomial MixedCantorLog MixedAbelKernel
open MixedCantorGeometry (Affine)
open scoped PowerSeries LaurentSeries
noncomputable section

local instance primeSevenAtDivisorFunction : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "K" => ℚ_[7]
local notation "T" => (PowerSeries.X : Series)
private abbrev L := K⸨X⸩
private abbrev Z : L := HahnSeries.single (1:ℤ) 1

private def seriesMap : Series →+* L :=
  (HahnSeries.ofPowerSeries ℤ K).comp (PowerSeries.map PadicInt.Coe.ringHom)

private theorem seriesMap_injective : Function.Injective seriesMap := by
  intro p q h
  have F : Function.Injective (PadicInt.Coe.ringHom (p:=7)) := by
    intro a b E
    apply Subtype.ext
    exact E
  apply PowerSeries.map_injective PadicInt.Coe.ringHom F
  exact HahnSeries.ofPowerSeries_injective h

private def laurentMap : Disk →+* L :=
  IsLocalization.Away.lift uniformizer
    (isUnit_iff_ne_zero.mpr (fun e =>
      (by norm_num : (7:O)≠0) (by
        have h := seriesMap_injective (e.trans (map_zero seriesMap).symm)
        simpa [uniformizer] using congrArg PowerSeries.constantCoeff h)))

private theorem laurent_include (p : Series) : laurentMap (includeSeries p)=seriesMap p :=
  IsLocalization.Away.lift_eq _ _ _

private theorem seriesMap_param (c : O) :
    seriesMap (PowerSeries.C c+T)=Z+algebraMap K L (c:K) := by
  rw [map_add]
  simp only [seriesMap,RingHom.comp_apply,PowerSeries.map_C,PowerSeries.map_X,
    HahnSeries.ofPowerSeries_X,HahnSeries.algebraMap_apply']
  exact add_comm (HahnSeries.ofPowerSeries ℤ K (PowerSeries.C (c:K))) Z

private theorem z_transcendental : Transcendental K Z := by
  let f : K[X] →+* L := (HahnSeries.ofPowerSeries ℤ K).comp Polynomial.coeToPowerSeries.ringHom
  have E : (aeval Z : K[X] →ₐ[K] L).toRingHom=f := by
    apply Polynomial.ringHom_ext
    · intro a
      change (aeval Z : K[X] →ₐ[K] L) (C a)=f (C a)
      rw [aeval_C,HahnSeries.algebraMap_apply']
      simp only [f,RingHom.comp_apply,Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_C,PowerSeries.algebraMap_eq]
    · simp [f,Polynomial.coeToPowerSeries.ringHom_apply,HahnSeries.ofPowerSeries_X]
  rw [transcendental_iff_injective]
  change Function.Injective ((aeval Z : K[X] →ₐ[K] L).toRingHom)
  rw [E]
  exact HahnSeries.ofPowerSeries_injective.comp (Polynomial.coe_injective K)

private theorem parameter_transcendental (c : O) :
    Transcendental ℚ (laurentMap (includeSeries (PowerSeries.C c+T))) := by
  rw [laurent_include,seriesMap_param]
  have E := z_transcendental.aeval (X+C (c:K)) (by simp) (by simp)
  have H : Transcendental K (Z+algebraMap K L (c:K)) := by
    simpa only [map_add,aeval_X,aeval_C] using E
  intro A
  obtain ⟨p,pn,hp⟩ := A
  apply H
  refine ⟨p.map (algebraMap ℚ K),fun W => pn ((Polynomial.map_injective _
    (algebraMap ℚ K).injective) (W.trans (Polynomial.map_zero _).symm)),?_⟩
  rw [aeval_def,eval₂_map,RingHom.ext_rat
    ((algebraMap K L).comp (algebraMap ℚ K)) (algebraMap ℚ L)]
  exact hp

private theorem laurent_eval (p : ℚ[X]) (x : Series) :
    laurentMap (evalIn x p)=aeval (laurentMap (includeSeries x)) p := by
  change laurentMap (p.eval₂ rationalScalar (includeSeries x))=_
  rw [hom_eval₂,aeval_def,RingHom.ext_rat (laurentMap.comp rationalScalar) (algebraMap ℚ L)]

theorem restrict_injective (S : FiniteChart)
    (param : ∃ c : O, S.x=PowerSeries.C c+T ∨ S.y=PowerSeries.C c+T) :
    Function.Injective (restrictFinite S) := by
  let f := (laurentMap.comp (restrictFinite S))
  let x := laurentMap (includeSeries S.x)
  have Xtr : Transcendental ℚ x := by
    obtain ⟨c,h|h⟩ := param
    · simpa only [x,h] using parameter_transcendental c
    · have Ytr : Transcendental ℚ (laurentMap (includeSeries S.y)) := by
        simpa only [h] using parameter_transcendental c
      have E : (laurentMap (includeSeries S.y))^2=aeval x curve := by
        rw [←map_pow,←map_pow,S.equation,←eval_curve,laurent_eval]
      have ts := Ytr.pow (by decide : 0<2)
      rw [E] at ts
      exact (transcendental_aeval_iff.mp ts).1
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w wz
    have H : (aeval x) (QuadraticAlgebra.norm w)=0 := by
      rw [←laurent_eval,←restrictFinite_base]
      change f (algebraMap ℚ[X] Affine (QuadraticAlgebra.norm w))=0
      rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star,map_mul,wz,zero_mul]
    have N : QuadraticAlgebra.norm w=0 :=
      (transcendental_iff_injective.mp Xtr) (H.trans (map_zero _).symm)
    have E := QuadraticAlgebra.algebraMap_norm_eq_mul_star w
    rw [N,map_zero] at E
    rcases mul_eq_zero.mp E.symm with W|W
    · exact W
    · simpa using congrArg star W
  exact fun a b E => hf (congrArg laurentMap E)

abbrev FunctionField := FractionRing Disk

def restrictFunction (S : FiniteChart)
    (param : ∃ c : O, S.x=PowerSeries.C c+T ∨ S.y=PowerSeries.C c+T) :
    FractionRing Affine →+* FunctionField :=
  IsFractionRing.lift (g:=(algebraMap Disk FunctionField).comp (restrictFinite S))
    ((IsFractionRing.injective Disk FunctionField).comp (restrict_injective S param))

theorem restrictFunction_apply (S : FiniteChart)
    (param : ∃ c : O, S.x=PowerSeries.C c+T ∨ S.y=PowerSeries.C c+T) (a : Affine) :
    restrictFunction S param (algebraMap Affine (FractionRing Affine) a)=
      algebraMap Disk FunctionField (restrictFinite S a) := by
  rw [restrictFunction,IsFractionRing.lift_algebraMap]
  rfl

#print axioms restrict_injective
#print axioms restrictFunction_apply
end
end MagicSquareCenter.MixedAbelDiskDivisor
