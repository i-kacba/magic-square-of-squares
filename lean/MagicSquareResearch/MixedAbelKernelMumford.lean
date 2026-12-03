import MagicSquareResearch.MixedCantorLog

/-! Integral Mumford coordinates on the two disks at (4,2) and (2,0). -/
namespace MagicSquareCenter.MixedAbelKernel

open Polynomial MixedCantorLog
noncomputable section

local instance primeSevenAtAbel : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "Z₇" => ℤ_[7]

theorem unit_of_residue {z : Z₇} (h : residue7 z≠0) : IsUnit z := by
  apply PadicInt.isUnit_iff.mpr
  exact le_antisymm z.property (le_of_not_gt (fun hz => h ((residue_eq_zero_iff_small z).mpr hz)))

theorem hensel_residue (F : Z₇[X]) {a : Z₇} (hF : residue7 (F.eval a)=0)
    (hD : IsUnit (F.derivative.eval a)) :
    ∃! z : Z₇, F.eval z=0 ∧ residue7 z=residue7 a := by
  have E : ‖F.derivative.eval a‖=1 := PadicInt.isUnit_iff.mp hD
  have H (z : Z₇) : ‖z-a‖<1 ↔ residue7 z=residue7 a := by
    rw [←residue_eq_zero_iff_small, map_sub, sub_eq_zero]
  have small : ‖F.aeval a‖<‖F.derivative.aeval a‖^2 := by
    change ‖F.eval a‖<‖F.derivative.eval a‖^2
    simpa only [E,one_pow] using (residue_eq_zero_iff_small _).mp hF
  obtain ⟨z,hz,dist,_,unique⟩ := hensels_lemma small
  change F.eval z=0 at hz
  change ‖z-a‖<‖F.derivative.eval a‖ at dist
  refine ⟨z,⟨hz,(H z).mp (E ▸ dist)⟩,?_⟩
  intro w hw
  apply unique w hw.1
  change ‖w-a‖<‖F.derivative.eval a‖
  rw [E]
  exact (H w).mpr hw.2

def g : Z₇[X] := poly [0,1,80,126,-16,1]

@[simp] theorem eval_g (x : Z₇) : g.eval x=model x := by
  simp only [g,poly,model,eval_add,eval_mul,eval_C,eval_X,eval_zero]
  ring

@[simp] theorem eval_g_derivative (x : Z₇) : g.derivative.eval x=modelDerivative x :=
  model_derivative x

theorem residue_model (x : Z₇) : residue7 (model x)=model (residue7 x) := by
  simp only [model,map_mul,map_add,map_sub,map_pow,map_one,map_ofNat]

theorem residue_derivative (x : Z₇) :
    residue7 (modelDerivative x)=modelDerivative (residue7 x) := by
  simp only [modelDerivative,map_mul,map_add,map_sub,map_pow,map_one,map_ofNat]

@[ext] structure DiskPair where
  xOrd : Z₇
  yOrd : Z₇
  xBranch : Z₇
  yBranch : Z₇
  ordCurve : yOrd^2=model xOrd
  branchCurve : yBranch^2=model xBranch
  xOrd_mod : residue7 xOrd=4
  yOrd_mod : residue7 yOrd=2
  xBranch_mod : residue7 xBranch=2
  yBranch_mod : residue7 yBranch=0

def quadratic (a b : Z₇) : Z₇[X] := X^2+C b*X+C a
def linear (c d : Z₇) : Z₇[X] := C d*X+C c

@[ext] structure IntegralChart where
  a : Z₇
  b : Z₇
  c : Z₇
  d : Z₇
  a_mod : residue7 a=1
  b_mod : residue7 b=1
  c_mod : residue7 c=5
  d_mod : residue7 d=1
  valid : quadratic a b∣g-(linear c d)^2

theorem DiskPair.gap_unit (P : DiskPair) : IsUnit (P.xOrd-P.xBranch) := by
  apply unit_of_residue
  rw [map_sub,P.xOrd_mod,P.xBranch_mod]
  decide

private def slope (P : DiskPair) : Z₇ := (P.yOrd-P.yBranch) * ↑P.gap_unit.unit⁻¹
private def intercept (P : DiskPair) : Z₇ := P.yOrd-slope P*P.xOrd

private theorem slope_mul (P : DiskPair) :
    slope P*(P.xOrd-P.xBranch)=P.yOrd-P.yBranch := by
  rw [←P.gap_unit.unit_spec]
  simp [slope,mul_assoc]

private theorem ordinate_ord (P : DiskPair) : slope P*P.xOrd+intercept P=P.yOrd := by
  simp [intercept]

private theorem ordinate_branch (P : DiskPair) :
    slope P*P.xBranch+intercept P=P.yBranch := by
  unfold intercept
  linear_combination -(slope_mul P)

private theorem abscissa_factor (P : DiskPair) :
    quadratic (P.xOrd*P.xBranch) (-(P.xOrd+P.xBranch))=
      (X-C P.xOrd)*(X-C P.xBranch) := by
  simp [quadratic,map_add,map_neg,map_mul]
  ring

private theorem slope_mod (P : DiskPair) : residue7 (slope P)=1 := by
  have h := congrArg residue7 (slope_mul P)
  rw [map_mul,map_sub,map_sub,P.xOrd_mod,P.xBranch_mod,P.yOrd_mod,P.yBranch_mod] at h
  apply mul_right_cancel₀ (by decide : (4-2:ZMod 7)≠0)
  rw [one_mul]
  exact h.trans (by decide)

def DiskPair.toChart (P : DiskPair) : IntegralChart where
  a := P.xOrd*P.xBranch
  b := -(P.xOrd+P.xBranch)
  c := intercept P
  d := slope P
  a_mod := by rw [map_mul,P.xOrd_mod,P.xBranch_mod]; decide
  b_mod := by rw [map_neg,map_add,P.xOrd_mod,P.xBranch_mod]; decide
  c_mod := by rw [intercept,map_sub,map_mul,P.yOrd_mod,slope_mod,P.xOrd_mod]; decide
  d_mod := slope_mod P
  valid := by
    rw [abscissa_factor]
    apply (isCoprime_X_sub_C_of_isUnit_sub P.gap_unit).mul_dvd
    · apply dvd_iff_isRoot.mpr
      simp only [IsRoot,eval_g,eval_sub,eval_pow,linear,eval_add,eval_mul,eval_C,eval_X]
      rw [ordinate_ord,P.ordCurve,sub_self]
    · apply dvd_iff_isRoot.mpr
      simp only [IsRoot,eval_g,eval_sub,eval_pow,linear,eval_add,eval_mul,eval_C,eval_X]
      rw [ordinate_branch,P.branchCurve,sub_self]

theorem chart_roots (A : IntegralChart) :
    (∃! x : Z₇, x^2+A.b*x+A.a=0 ∧ residue7 x=4) ∧
    (∃! x : Z₇, x^2+A.b*x+A.a=0 ∧ residue7 x=2) := by
  have lift (n : ℕ) (root : (n:ZMod 7)^2+1*n+1=0) (simple : 2*(n:ZMod 7)+1≠0) :
      ∃! x : Z₇, x^2+A.b*x+A.a=0 ∧ residue7 x=n := by
    let F := quadratic A.a A.b
    have H (x : Z₇) : F.eval x=x^2+A.b*x+A.a := by simp [F,quadratic]
    have D (x : Z₇) : F.derivative.eval x=2*x+A.b := by
      simp [F,quadratic,derivative_mul]; norm_num
    have hz : residue7 (F.eval (n:Z₇))=0 := by
      rw [H,map_add,map_add,map_pow,map_mul,map_natCast,A.b_mod,A.a_mod]
      exact root
    have hd : IsUnit (F.derivative.eval (n:Z₇)) := by
      apply unit_of_residue
      rwa [D,map_add,map_mul,map_ofNat,map_natCast,A.b_mod]
    simpa only [H,map_natCast] using hensel_residue F hz hd
  exact ⟨lift 4 (by decide) (by decide),lift 2 (by decide) (by decide)⟩

private theorem same_chart (P : DiskPair) (A : IntegralChart)
    (rx : P.xOrd^2+A.b*P.xOrd+A.a=0) (rz : P.xBranch^2+A.b*P.xBranch+A.a=0)
    (vx : A.d*P.xOrd+A.c=P.yOrd) (vz : A.d*P.xBranch+A.c=P.yBranch) :
    P.toChart=A := by
  have hb : -(P.xOrd+P.xBranch)=A.b := by
    apply P.gap_unit.mul_right_cancel
    linear_combination rz-rx
  have ha : P.xOrd*P.xBranch=A.a := by
    rw [←hb] at rx
    linear_combination -rx
  have hd : slope P=A.d := by
    apply P.gap_unit.mul_right_cancel
    linear_combination slope_mul P-vx+vz
  have hc : intercept P=A.c := by
    rw [intercept,hd,←vx]
    ring
  exact IntegralChart.ext ha hb hc hd

/-- Conversion in both directions. Each chart has exactly the two labelled
Hensel roots and the corresponding ordinates. -/
theorem chart_bijective : Function.Bijective DiskPair.toChart := by
  constructor
  · intro P Q E
    have rootOrd (R : DiskPair) : R.xOrd^2+R.toChart.b*R.xOrd+R.toChart.a=0 := by
      change R.xOrd^2+(-(R.xOrd+R.xBranch))*R.xOrd+R.xOrd*R.xBranch=0
      ring
    have rootBranch (R : DiskPair) : R.xBranch^2+R.toChart.b*R.xBranch+R.toChart.a=0 := by
      change R.xBranch^2+(-(R.xOrd+R.xBranch))*R.xBranch+R.xOrd*R.xBranch=0
      ring
    obtain ⟨⟨x,_,hx⟩,⟨z,_,hz⟩⟩ := chart_roots Q.toChart
    have eqx : P.xOrd=Q.xOrd := (hx _ ⟨E ▸ rootOrd P,P.xOrd_mod⟩).trans
      (hx _ ⟨rootOrd Q,Q.xOrd_mod⟩).symm
    have eqz : P.xBranch=Q.xBranch := (hz _ ⟨E ▸ rootBranch P,P.xBranch_mod⟩).trans
      (hz _ ⟨rootBranch Q,Q.xBranch_mod⟩).symm
    have Ec := congrArg IntegralChart.c E
    have Ed := congrArg IntegralChart.d E
    change intercept P=intercept Q at Ec
    change slope P=slope Q at Ed
    exact DiskPair.ext eqx (by rw [←ordinate_ord P,←ordinate_ord Q,Ec,Ed,eqx])
      eqz (by rw [←ordinate_branch P,←ordinate_branch Q,Ec,Ed,eqz])
  · intro A
    obtain ⟨⟨x,⟨xr,xm⟩,_⟩,⟨z,⟨zr,zm⟩,_⟩⟩ := chart_roots A
    have onCurve {w : Z₇} (wr : w^2+A.b*w+A.a=0) : (A.d*w+A.c)^2=model w := by
      obtain ⟨T,E⟩ := A.valid
      have er : (quadratic A.a A.b).eval w=0 := by simpa [quadratic] using wr
      have identity := congrArg (eval w) E
      simp only [eval_sub,eval_g,eval_pow,eval_mul,er,zero_mul,linear,eval_add,eval_C,
        eval_X,sub_eq_zero] at identity
      exact identity.symm
    let P : DiskPair := ⟨x,A.d*x+A.c,z,A.d*z+A.c,onCurve xr,onCurve zr,xm,
      by rw [map_add,map_mul,A.d_mod,A.c_mod,xm]; decide,zm,
      by rw [map_add,map_mul,A.d_mod,A.c_mod,zm]; decide⟩
    exact ⟨P,same_chart P A xr zr rfl rfl⟩

def diskMumfordEquiv : DiskPair ≃ IntegralChart := Equiv.ofBijective DiskPair.toChart chart_bijective

def pairOfLocal {A : Chart} {x₄ y₄ x₂ y₂ : ZMod 49}
    (P : LocalPair A x₄ y₄ x₂ y₂)
    (xo : (ZMod.cast x₄ : ZMod 7)=4) (yo : (ZMod.cast y₄ : ZMod 7)=2)
    (xb : (ZMod.cast x₂ : ZMod 7)=2) (yb : (ZMod.cast y₂ : ZMod 7)=0) : DiskPair where
  xOrd := P.xOrd
  yOrd := P.d*P.xOrd+P.c
  xBranch := P.xBranch
  yBranch := P.d*P.xBranch+P.c
  ordCurve := P.onCurveOrd
  branchCurve := P.onCurveBranch
  xOrd_mod := by rwa [←residue_compatible,P.xOrd_residue]
  yOrd_mod := by rwa [←residue_compatible,P.yOrd_residue]
  xBranch_mod := by rwa [←residue_compatible,P.xBranch_residue]
  yBranch_mod := by rwa [←residue_compatible,P.yBranch_residue]

def seedCenter (P : LocalPair seed 32 16 23 14) : DiskPair :=
  pairOfLocal P (by decide) (by decide) (by decide) (by decide)

def elevenCenter (Q : LocalPair eleven 39 44 23 7) : DiskPair :=
  pairOfLocal Q (by decide) (by decide) (by decide) (by decide)

theorem local_coefficients {A : Chart} {x₄ y₄ x₂ y₂ : ZMod 49}
    (P : LocalPair A x₄ y₄ x₂ y₂)
    (xo : (ZMod.cast x₄ : ZMod 7)=4) (yo : (ZMod.cast y₄ : ZMod 7)=2)
    (xb : (ZMod.cast x₂ : ZMod 7)=2) (yb : (ZMod.cast y₂ : ZMod 7)=0) :
    let T := (pairOfLocal P xo yo xb yb).toChart
    T.a=P.a ∧ T.b=P.b ∧ T.c=P.c ∧ T.d=P.d := by
  let R := pairOfLocal P xo yo xb yb
  have hb : -(P.xOrd+P.xBranch)=P.b := by
    apply R.gap_unit.mul_right_cancel
    change -(P.xOrd+P.xBranch)*(P.xOrd-P.xBranch)=P.b*(P.xOrd-P.xBranch)
    linear_combination P.rootBranch-P.rootOrd
  have ha : P.xOrd*P.xBranch=P.a := by
    linear_combination -P.rootOrd-P.xOrd*hb
  have hd : slope R=P.d := by
    apply R.gap_unit.mul_right_cancel
    have H := slope_mul R
    change slope R*(P.xOrd-P.xBranch)=(P.d*P.xOrd+P.c)-(P.d*P.xBranch+P.c) at H
    change slope R*(P.xOrd-P.xBranch)=P.d*(P.xOrd-P.xBranch)
    exact H.trans (by ring)
  refine ⟨ha,hb,?_,hd⟩
  change intercept R=P.c
  rw [intercept,hd]
  change P.d*P.xOrd+P.c-P.d*P.xOrd=P.c
  ring

#print axioms chart_bijective
#print axioms local_coefficients
end
end MagicSquareCenter.MixedAbelKernel
