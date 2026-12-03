import MagicSquareResearch.MixedAbelKernelSeries
import MagicSquareResearch.MixedAbelRecenter
import MagicSquareResearch.MixedAbelSpecializationCurve

/-! Recenter the disk equations and differentials before extending coefficients
to the field in which the global Laurent charts are normalized. -/
namespace MagicSquareCenter.MixedAbelGlobalDisk

open Polynomial MixedAbelKernel MixedChabautyDisk
open scoped PowerSeries PowerSeries.WithPiTopology MvPowerSeries.WithPiTopology
noncomputable section

section Analytic

variable {O : Type*} [CommRing O] [UniformSpace O] [IsUniformAddGroup O]
    [IsTopologicalRing O] [T2Space O] [CompleteSpace O] [IsLinearTopology O O]

omit [IsUniformAddGroup O] [T2Space O] [CompleteSpace O] in
private theorem can_recenter (q : O) (hq : PowerSeries.HasEval q) :
    PowerSeries.HasEval ((PowerSeries.X : O⟦X⟧)+PowerSeries.C q) :=
  PowerSeries.HasEval.X.add (hq.map (PowerSeries.WithPiTopology.continuous_C (R:=O)))

/-- Translation of integral series in the topology of their coefficients. -/
def recenter (q : O) (hq : PowerSeries.HasEval q) : O⟦X⟧ →ₐ[O] O⟦X⟧ :=
  PowerSeries.aeval (can_recenter q hq)

theorem recenter_X (q : O) (hq : PowerSeries.HasEval q) :
    recenter q hq PowerSeries.X=PowerSeries.X+PowerSeries.C q := by
  simpa only [recenter,Polynomial.coe_X,aeval_X] using
    (PowerSeries.aeval_coe (can_recenter q hq) (Polynomial.X : O[X]))

theorem recenter_C (q : O) (hq : PowerSeries.HasEval q) (c : O) :
    recenter q hq (PowerSeries.C c)=PowerSeries.C c := (recenter q hq).commutes c

theorem recenter_constant (q : O) (hq : PowerSeries.HasEval q) (f : O⟦X⟧) :
    (recenter q hq f).constantCoeff=PowerSeries.aeval hq f := by
  let e : O⟦X⟧ →ₐ[O] O :=
    { toRingHom := PowerSeries.constantCoeff
      commutes' := PowerSeries.constantCoeff_C }
  have he : Continuous (e.comp (recenter q hq)) :=
    (PowerSeries.WithPiTopology.continuous_constantCoeff O).comp
      (PowerSeries.continuous_aeval (can_recenter q hq))
  have E := PowerSeries.aeval_unique he
  have P : (e.comp (recenter q hq)) PowerSeries.X=q := by
    change (recenter q hq PowerSeries.X).constantCoeff=q
    rw [recenter_X]
    simp
  change (e.comp (recenter q hq)) f = _
  rw [←E]
  have same (a : O) (ha : PowerSeries.HasEval a) (H : a=q) :
      PowerSeries.aeval (R:=O) ha=PowerSeries.aeval (R:=O) hq := by
    subst a
    rfl
  exact DFunLike.congr_fun (same _ _ P) f

omit [IsUniformAddGroup O] [T2Space O] [CompleteSpace O] [IsLinearTopology O O] in
private theorem derivative_continuous : Continuous (PowerSeries.derivative O : O⟦X⟧ → O⟦X⟧) := by
  rw [continuous_iff_continuousAt]
  intro f
  rw [ContinuousAt,PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  simp only [PowerSeries.coeff_derivative]
  exact ((PowerSeries.WithPiTopology.continuous_coeff O (n+1)).mul continuous_const).continuousAt

theorem recenter_derivative (q : O) (hq : PowerSeries.HasEval q) (f : O⟦X⟧) :
    PowerSeries.derivative O (recenter q hq f)=recenter q hq (PowerSeries.derivative O f) := by
  let e := recenter q hq
  have he : Continuous (e : O⟦X⟧ → O⟦X⟧) := PowerSeries.continuous_aeval (can_recenter q hq)
  have D : PowerSeries.derivative O ∘ e=e ∘ PowerSeries.derivative O := by
    apply (PowerSeries.WithPiTopology.denseRange_toPowerSeries O).equalizer
      (derivative_continuous.comp he) (he.comp derivative_continuous)
    funext p
    have H (r : O[X]) : e (r:O⟦X⟧)=aeval (PowerSeries.X+PowerSeries.C q) r :=
      PowerSeries.aeval_coe (can_recenter q hq) r
    change PowerSeries.derivative O (e (p:O⟦X⟧))=e (PowerSeries.derivative O (p:O⟦X⟧))
    rw [H,PowerSeries.derivative_coe,H,Derivation.comp_aeval_eq]
    simp
  exact congrFun D f

end Analytic

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "Q₇" => ℚ_[7]
local instance : IsLinearTopology O O := MixedChabautyDisk.linearTopologySeven

private theorem can_shift_seven (q : O) (hq : ‖q‖<1) : PowerSeries.HasEval q :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq

theorem shift_eq_recenter (q : O) (hq : ‖q‖<1) :
    MixedAbelDiskPole.shift q hq=recenter q (can_shift_seven q hq) := rfl

theorem shift_constant (q : O) (hq : ‖q‖<1) (f : O⟦X⟧) :
    (MixedAbelDiskPole.shift q hq f).constantCoeff=evaluate q hq f :=
  recenter_constant q (can_shift_seven q hq) f

theorem shift_derivative (q : O) (hq : ‖q‖<1) (f : O⟦X⟧) :
    PowerSeries.derivative O (MixedAbelDiskPole.shift q hq f)=
      MixedAbelDiskPole.shift q hq (PowerSeries.derivative O f) :=
  recenter_derivative q (can_shift_seven q hq) f

theorem mapDerivative {A B : Type*} [CommRing A] [CommRing B]
    (i : A →+* B) (f : A⟦X⟧) :
    PowerSeries.derivative B (f.map i)=(PowerSeries.derivative A f).map i := by
  ext n
  simp only [PowerSeries.coeff_derivative,PowerSeries.coeff_map,map_mul,map_add,map_natCast,map_one]

theorem mapAeval {A B : Type*} [CommRing A] [CommRing B]
    (i : A →+* B) (g : A[X]) (f : A⟦X⟧) :
    (aeval f g).map i=aeval (f.map i) (g.map i) := by
  apply Polynomial.map_aeval_eq_aeval_map
  ext c
  simp only [RingHom.comp_apply,PowerSeries.algebraMap_eq,PowerSeries.map_C]

theorem mapConstant {A B : Type*} [CommRing A] [CommRing B]
    (i : A →+* B) (f : A⟦X⟧) : (f.map i).constantCoeff=i f.constantCoeff := by
  simp only [←PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_map]

variable {K : Type*} [Field K] [Algebra Q₇ K]

def integralMap : O →+* K := (algebraMap Q₇ K).comp PadicInt.Coe.ringHom

def shifted (q : O) (hq : ‖q‖<1) : O⟦X⟧ →+* K⟦X⟧ :=
  (PowerSeries.map (integralMap (K:=K))).comp (MixedAbelDiskPole.shift q hq).toRingHom

theorem shifted_C (q : O) (hq : ‖q‖<1) (c : O) :
    shifted (K:=K) q hq (PowerSeries.C c)=PowerSeries.C (integralMap c) := by
  change ((MixedAbelDiskPole.shift q hq) (PowerSeries.C c)).map integralMap=_
  rw [shift_eq_recenter,recenter_C,PowerSeries.map_C]

theorem shifted_X (q : O) (hq : ‖q‖<1) :
    shifted (K:=K) q hq PowerSeries.X=PowerSeries.X+PowerSeries.C (integralMap q) := by
  change ((MixedAbelDiskPole.shift q hq) PowerSeries.X).map integralMap=_
  rw [shift_eq_recenter,recenter_X,map_add,PowerSeries.map_X,PowerSeries.map_C]

theorem shifted_constant (q : O) (hq : ‖q‖<1) (f : O⟦X⟧) :
    (shifted (K:=K) q hq f).constantCoeff=integralMap (evaluate q hq f) := by
  exact (mapConstant _ _).trans (congrArg integralMap (shift_constant q hq f))

theorem shifted_aeval (q : O) (hq : ‖q‖<1) (G : O[X]) (f : O⟦X⟧) :
    shifted (K:=K) q hq (aeval f G)=aeval (shifted (K:=K) q hq f) (G.map (integralMap (K:=K))) := by
  change (MixedAbelDiskPole.shift q hq (aeval f G)).map integralMap=_
  rw [←Polynomial.aeval_algHom_apply,mapAeval]
  rfl

theorem shifted_derivative (q : O) (hq : ‖q‖<1) (f : O⟦X⟧) :
    shifted (K:=K) q hq (PowerSeries.derivative O f)=
      PowerSeries.derivative K (shifted q hq f) := by
  change (MixedAbelDiskPole.shift q hq (PowerSeries.derivative O f)).map integralMap=_
  rw [←shift_derivative,←mapDerivative]
  rfl

theorem shifted_parameter (q : O) (hq : ‖q‖<1) (b : O) :
    shifted (K:=K) q hq (PowerSeries.C b+PowerSeries.X)=
      PowerSeries.C (integralMap (b+q))+PowerSeries.X := by
  rw [map_add,shifted_C,shifted_X,map_add,map_add]
  ring

/-- Shift the ordinary chart and its two basis differentials to an arbitrary
small parameter. Both center coordinates are the evaluated coordinates. -/
theorem shifted_ordinary {P : DiskPair} (S : SeriesAt P) (q : O) (hq : ‖q‖<1) (j : ℕ) :
    let e := shifted (K:=K) q hq
    let x : K⟦X⟧ := PowerSeries.C (integralMap (P.xOrd+q))+PowerSeries.X
    let y := e S.yOrd
    y.constantCoeff=integralMap (evaluate q hq S.yOrd) ∧
    y^2=aeval x (g.map (integralMap (K:=K))) ∧
    e (ordForm S j)*(2*y)=x^j*PowerSeries.derivative K x := by
  dsimp only
  let e := shifted (K:=K) q hq
  have X : e (PowerSeries.C P.xOrd+PowerSeries.X)=
      PowerSeries.C (integralMap (P.xOrd+q))+PowerSeries.X :=
    shifted_parameter q hq P.xOrd
  have H := congrArg e S.ordEquation
  rw [map_pow,shifted_aeval,X] at H
  have D (f : O⟦X⟧) : e (PowerSeries.derivative O f)=PowerSeries.derivative K (e f) :=
    shifted_derivative q hq f
  have W := congrArg e (ord_pullback S j)
  simp only [map_mul,map_ofNat,map_pow,D,X] at W
  exact ⟨shifted_constant _ _ _,H,by rw [mul_comm]; exact W⟩

/-- Shift the y-parameter chart even when the new ordinate is nonzero. -/
theorem shifted_branch {P : DiskPair} (S : SeriesAt P) (q : O) (hq : ‖q‖<1) (j : ℕ) :
    let e := shifted (K:=K) q hq
    let x := e S.xBranch
    let y : K⟦X⟧ := PowerSeries.C (integralMap (P.yBranch+q))+PowerSeries.X
    x.constantCoeff=integralMap (evaluate q hq S.xBranch) ∧
    y^2=aeval x (g.map (integralMap (K:=K))) ∧
    e (branchForm S j)*(2*y)=x^j*PowerSeries.derivative K x := by
  dsimp only
  let e := shifted (K:=K) q hq
  have Y : e (PowerSeries.C P.yBranch+PowerSeries.X)=
      PowerSeries.C (integralMap (P.yBranch+q))+PowerSeries.X :=
    shifted_parameter q hq P.yBranch
  have H := congrArg e S.branchEquation
  rw [map_pow,shifted_aeval,Y] at H
  have D (f : O⟦X⟧) : e (PowerSeries.derivative O f)=PowerSeries.derivative K (e f) :=
    shifted_derivative q hq f
  have W := congrArg e (branch_pullback S j)
  simp only [map_mul,map_ofNat,map_pow,D,Y] at W
  exact ⟨shifted_constant _ _ _,H,by rw [mul_comm]; exact W⟩

theorem evaluate_mod (q : O) (hq : ‖q‖<1) (f : O⟦X⟧) :
    MixedCantorLog.residue7 (evaluate q hq f)=MixedCantorLog.residue7 f.constantCoeff := by
  obtain ⟨r,R⟩ := PowerSeries.X_dvd_iff.mpr (show
    (f-PowerSeries.C f.constantCoeff).constantCoeff=0 by simp)
  have E := congrArg (fun z => MixedCantorLog.residue7 (evaluate q hq z)) R
  have C : evaluate q hq (PowerSeries.C f.constantCoeff)=f.constantCoeff :=
    (evaluate q hq).commutes f.constantCoeff
  simpa only [map_sub,map_mul,C,evaluate_X,
    (MixedCantorLog.residue_eq_zero_iff_small _).mpr hq,zero_mul,sub_eq_zero] using E

theorem integralMap_injective : Function.Injective (integralMap (K:=K)) :=
  (algebraMap Q₇ K).injective.comp (fun _ _ h => Subtype.ext h)

theorem ordinary_shift_ordinate_nonzero {P : DiskPair} (S : SeriesAt P) (q : O) (hq : ‖q‖<1) :
    integralMap (K:=K) (evaluate q hq S.yOrd)≠0 := by
  apply (map_ne_zero_iff _ integralMap_injective).mpr
  intro Z
  have E := evaluate_mod q hq S.yOrd
  rw [Z,map_zero,S.yOrd_center,P.yOrd_mod] at E
  exact (by decide : (0:ZMod 7)≠2) E

theorem branch_shift_simple {P : DiskPair} (S : SeriesAt P) (q : O) (hq : ‖q‖<1) :
    (g.map (integralMap (K:=K))).derivative.eval (integralMap (K:=K) (evaluate q hq S.xBranch))≠0 := by
  rw [Polynomial.derivative_map,Polynomial.eval_map,Polynomial.eval₂_at_apply]
  change integralMap (K:=K) (g.derivative.eval (evaluate q hq S.xBranch))≠0
  apply (map_ne_zero_iff _ integralMap_injective).mpr
  intro Z
  have E : MixedCantorLog.residue7 (g.derivative.eval (evaluate q hq S.xBranch)) =
      MixedCantorLog.modelDerivative (2:ZMod 7) := by
    rw [eval_g_derivative,residue_derivative,evaluate_mod,S.xBranch_center,P.xBranch_mod]
  rw [Z,map_zero] at E
  exact (by decide +kernel : MixedCantorLog.modelDerivative (2:ZMod 7)≠0) E.symm

theorem mapped_g_model : g.map (integralMap (K:=K))=MixedAbelSpecialization.modelPolynomial K := by
  have E : g=MixedAbelSpecialization.modelPolynomial O := by
    unfold g MixedAbelSpecialization.modelPolynomial
    simp only [MixedCantorLog.poly,map_zero,map_one,map_ofNat,map_neg]
    ring
  rw [E,MixedAbelSpecialization.map_modelPolynomial]

theorem evaluate_zero (hq : ‖(0:O)‖<1) (f : O⟦X⟧) :
    evaluate 0 hq f=f.constantCoeff := by
  rw [←(hasSum_evaluate 0 hq f).tsum_eq,tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

theorem shifted_reciprocal (q : O) (hq : ‖q‖<1) (v W : O⟦X⟧) (a b : O)
    (E : aeval v (infinityPolynomial O)=PowerSeries.X^2)
    (hw : W*(2*PowerSeries.X)=(PowerSeries.C (-b)+PowerSeries.C (-a)*v)*PowerSeries.derivative O v) :
    let e := shifted (K:=K) q hq
    let V := e v
    let Y : K⟦X⟧ := PowerSeries.C (integralMap q)+PowerSeries.X
    V.constantCoeff=integralMap (evaluate q hq v) ∧
      Y^2=aeval V (infinityPolynomial K) ∧
      e W*(2*Y)=(PowerSeries.C (-integralMap b)+PowerSeries.C (-integralMap a)*V)*PowerSeries.derivative K V := by
  dsimp only
  let e := shifted (K:=K) q hq
  have Y : e PowerSeries.X=PowerSeries.C (integralMap q)+PowerSeries.X := by
    rw [shifted_X,add_comm]
  have H := congrArg e E
  have G : (infinityPolynomial O).map (integralMap (K:=K))=infinityPolynomial K := by
    simp [infinityPolynomial]
  rw [shifted_aeval,map_pow,G,Y] at H
  have C (d : O) : e (PowerSeries.C d)=PowerSeries.C (integralMap d) := shifted_C q hq d
  have D : e (PowerSeries.derivative O v)=PowerSeries.derivative K (e v) := shifted_derivative q hq v
  have F := congrArg e hw
  simp only [map_mul,map_add,map_ofNat,map_neg,C,D,Y] at F
  exact ⟨shifted_constant _ _ _,H.symm,by simpa only [map_neg] using F⟩

#print axioms shift_constant
#print axioms recenter_derivative
#print axioms shifted_ordinary
#print axioms shifted_branch
#print axioms shifted_reciprocal
#print axioms ordinary_shift_ordinate_nonzero
#print axioms branch_shift_simple

end
end MagicSquareCenter.MixedAbelGlobalDisk
