import MagicSquareResearch.MixedChabautyDiskCharts
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.RingTheory.PowerSeries.Evaluation
import Mathlib.Analysis.SpecificLimits.Normed

/-! Evaluation of the integral charts on the full maximal-ideal disk. -/

namespace MagicSquareCenter.MixedChabautyDisk

open scoped PowerSeries
open Filter Topology

local instance primeSevenAtEvaluation : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "Z₇" => ℤ_[7]

private def ballIdeal (r : Set.Ioi (0 : ℝ)) : Ideal Z₇ where
  carrier := {z | ‖z‖ < (r:ℝ)}
  zero_mem' := by
    change ‖(0:Z₇)‖<(r:ℝ)
    rw [norm_zero]
    exact r.property
  add_mem' := fun {x y} hx hy =>
    (PadicInt.nonarchimedean x y).trans_lt (max_lt hx hy)
  smul_mem' := by
    intro a x hx
    change ‖a*x‖<(r:ℝ)
    rw [norm_mul]
    have H : ‖a‖*‖x‖≤‖x‖ := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (PadicInt.norm_le_one a) (norm_nonneg x)
    exact H.trans_lt hx

local instance linearTopologySeven : IsLinearTopology Z₇ Z₇ := by
  apply IsLinearTopology.mk_of_hasBasis Z₇ (p := fun _ : Set.Ioi (0:ℝ) => True)
    (s := ballIdeal)
  refine Metric.nhds_basis_ball.to_hasBasis ?_ ?_
  · intro r hr
    refine ⟨⟨r,hr⟩,trivial,?_⟩
    intro z hz
    simpa [ballIdeal,Metric.mem_ball] using hz
  · intro r _
    refine ⟨(r:ℝ),r.property,?_⟩
    intro z hz
    simpa [ballIdeal,Metric.mem_ball] using hz

private theorem hasEval_of_norm (q : Z₇) (hq : ‖q‖<1) : PowerSeries.HasEval q :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq

noncomputable def evaluate (q : Z₇) (hq : ‖q‖<1) : Z₇⟦X⟧ →ₐ[Z₇] Z₇ :=
  PowerSeries.aeval (hasEval_of_norm q hq)

@[simp] theorem evaluate_X (q : Z₇) (hq : ‖q‖<1) :
    evaluate q hq (PowerSeries.X:Z₇⟦X⟧)=q := by
  rw [evaluate,←Polynomial.coe_X,PowerSeries.aeval_coe,Polynomial.aeval_X]

theorem hasSum_evaluate (q : Z₇) (hq : ‖q‖<1) (W : Z₇⟦X⟧) :
    HasSum (fun n => PowerSeries.coeff n W*q^n) (evaluate q hq W) := by
  simpa only [evaluate,smul_eq_mul] using
    (PowerSeries.hasSum_aeval (hasEval_of_norm q hq) W :
      HasSum (fun n => PowerSeries.coeff n W • q^n) (evaluate q hq W))

private theorem unique_small_root (G : Polynomial Z₇)
    (G0 : G.coeff 0=0) (G1 : G.coeff 1=1) {q u v : Z₇}
    (hq : ‖q‖<1) (hu : ‖u‖<1) (hv : ‖v‖<1)
    (U : Polynomial.aeval u G=q^2) (V : Polynomial.aeval v G=q^2) :
    u=v := by
  let F := G-Polynomial.C (q^2)
  have fEval (z : Z₇) : Polynomial.aeval z F=Polynomial.aeval z G-q^2 := by simp [F]
  have atZero : Polynomial.aeval (0:Z₇) G=0 := by
    change G.eval 0=0
    rwa [←Polynomial.coeff_zero_eq_eval_zero]
  have derivativeZero : Polynomial.aeval (0:Z₇) F.derivative=1 := by
    rw [show F.derivative=G.derivative by simp [F]]
    change G.derivative.eval 0=1
    rw [←Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_derivative]
    simpa using G1
  have E : ‖Polynomial.aeval (0:Z₇) F‖<‖Polynomial.aeval (0:Z₇) F.derivative‖^2 := by
    rw [fEval,atZero,zero_sub,norm_neg,norm_pow,derivativeZero,norm_one,one_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
  obtain ⟨z,_,_,_,unique⟩ := hensels_lemma E
  have eq {p : Z₇} (h : ‖p‖<1) (H : Polynomial.aeval p G=q^2) : p=z := by
    apply unique
    · simp [fEval,H]
    · simpa [derivativeZero] using h
  exact (eq hu U).trans (eq hv V).symm

/-- At every small parameter, evaluating the formal coordinate gives the unique
small root of the local equation. The evaluated coefficient also satisfies the
pullback identity with the evaluated formal derivative of the coordinate. -/
theorem evaluate_chart (G : Polynomial Z₇) (G0 : G.coeff 0=0) (G1 : G.coeff 1=1)
    (a b : Z₇) {x W : Z₇⟦X⟧} (x0 : x.constantCoeff=0)
    (E : Polynomial.aeval x G=(PowerSeries.X:Z₇⟦X⟧)^2)
    (F : W*(2*PowerSeries.X)=(PowerSeries.C a+PowerSeries.C b*x)*
      PowerSeries.derivative Z₇ x) (q : Z₇) (hq : ‖q‖<1) :
    let ev := evaluate q hq
    (∀ v : Z₇, ‖v‖<1 → Polynomial.aeval v G=q^2 → ev x=v) ∧
      ev W*(2*q)=(a+b*ev x)*ev (PowerSeries.derivative Z₇ x) := by
  let ev := evaluate q hq
  have evX : ev (PowerSeries.X:Z₇⟦X⟧)=q := evaluate_X q hq
  have root : Polynomial.aeval (ev x) G=q^2 := by
    rw [Polynomial.aeval_algHom_apply ev x G,E,map_pow,evX]
  have small : ‖ev x‖<1 := by
    obtain ⟨r,hr⟩ := PowerSeries.X_dvd_iff.mpr x0
    rw [hr,map_mul,evX,norm_mul]
    have H : ‖q‖*‖ev r‖≤‖q‖ := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (PadicInt.norm_le_one (ev r)) (norm_nonneg q)
    exact H.trans_lt hq
  have evC (c : Z₇) : ev (PowerSeries.C c)=c := by
    change ev (algebraMap Z₇ Z₇⟦X⟧ c)=c
    exact ev.commutes c
  refine ⟨fun v hv V => unique_small_root G G0 G1 hq small hv root V,?_⟩
  have H := congrArg (fun e => ev e) F
  simpa only [map_mul,map_add,map_ofNat,evX,evC] using H

#print axioms hasSum_evaluate
#print axioms evaluate_chart

end MagicSquareCenter.MixedChabautyDisk
