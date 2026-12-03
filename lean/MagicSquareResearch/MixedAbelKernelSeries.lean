import MagicSquareResearch.MixedAbelKernelMumford
import MagicSquareResearch.MixedChabautyDiskEvaluation

/-! Regular parameters and differential coefficients on the seed disks. -/
namespace MagicSquareCenter.MixedAbelKernel

open Polynomial MixedCantorLog MixedChabautyDisk
open scoped PowerSeries
noncomputable section

local instance primeSevenAtAbelSeries : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "Z₇" => ℤ_[7]
local notation "Q₇" => ℚ_[7]
local notation "T" => (PowerSeries.X : Z₇⟦X⟧)

theorem residue_seven : residue7 (7:Z₇)=0 := by
  rw [map_ofNat]
  decide

theorem norm_seven_padic : ‖(7:Q₇)‖=(1:ℝ)/7 := by
  simpa only [Nat.cast_ofNat,one_div] using (Padic.norm_p (p:=7))

theorem small_seven (z : Z₇) : ‖7*z‖<1 :=
  (residue_eq_zero_iff_small _).mp (by rw [map_mul,residue_seven,zero_mul])

theorem ordUnit (P : DiskPair) : IsUnit (2*P.yOrd) :=
  unit_of_residue (by rw [map_mul,map_ofNat,P.yOrd_mod]; decide)

theorem branchUnit (P : DiskPair) : IsUnit (modelDerivative P.xBranch) :=
  unit_of_residue (by rw [residue_derivative,P.xBranch_mod,ordinary_and_branch.2]; decide)

private theorem formal_solution (F : Z₇[X]) (f0 : F.coeff 0=0) (f1 : IsUnit (F.coeff 1))
    (M : Z₇⟦X⟧) (M0 : M.constantCoeff=0) :
    ∃ z : Z₇⟦X⟧, z.constantCoeff=0 ∧ aeval z F=M := by
  let f : Z₇⟦X⟧ := F
  have f0' : f.constantCoeff=0 := by
    rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simpa [f] using f0
  have f1' : IsUnit (f.coeff 1) := by simpa [f] using f1
  let I := f.substInvOfIsUnit f1'
  have I0 : I.constantCoeff=0 := by simp [I]
  let z := I.subst M
  have z0 : z.constantCoeff=0 := PowerSeries.constantCoeff_subst_eq_zero M0 _ I0
  refine ⟨z,z0,?_⟩
  rw [←PowerSeries.subst_coe (.of_constantCoeff_zero z0)]
  change f.subst (I.subst M)=M
  rw [←PowerSeries.subst_comp_subst_apply (.of_constantCoeff_zero I0)
    (.of_constantCoeff_zero M0),f.subst_substInvOfIsUnit_right f0' f1',
    PowerSeries.subst_X (.of_constantCoeff_zero M0)]

private theorem g_aeval_constant (x : Z₇⟦X⟧) (F : Z₇[X]) :
    (aeval x F).constantCoeff=F.eval x.constantCoeff := by
  let c : Z₇⟦X⟧ →ₐ[Z₇] Z₇ :=
    { toRingHom := PowerSeries.constantCoeff
      commutes' := fun r => by change (PowerSeries.C r).constantCoeff=r; simp }
  exact (Polynomial.aeval_algHom_apply c x F).symm

structure SeriesAt (P : DiskPair) where
  yOrd : Z₇⟦X⟧
  xBranch : Z₇⟦X⟧
  yOrd_center : yOrd.constantCoeff=P.yOrd
  xBranch_center : xBranch.constantCoeff=P.xBranch
  ordEquation : yOrd^2=aeval (PowerSeries.C P.xOrd+T) g
  branchEquation : (PowerSeries.C P.yBranch+T)^2=aeval xBranch g

theorem seriesAt_exists (P : DiskPair) : Nonempty (SeriesAt P) := by
  let M := aeval (PowerSeries.C P.xOrd+T) g-PowerSeries.C (model P.xOrd)
  have M0 : M.constantCoeff=0 := by
    simp [M,g_aeval_constant]
  let F : Z₇[X] := X^2+C (2*P.yOrd)*X
  have F0 : F.coeff 0=0 := by simp [F,coeff_X_pow]
  have F1 : IsUnit (F.coeff 1) := by
    simpa [F,coeff_X_pow,coeff_C_mul,coeff_X] using ordUnit P
  obtain ⟨dy,dy0,dyEq⟩ := formal_solution F F0 F1 M M0
  let N := (PowerSeries.C P.yBranch+T)^2-PowerSeries.C (model P.xBranch)
  have N0 : N.constantCoeff=0 := by simp [N,P.branchCurve]
  let G := g.comp (X+C P.xBranch)-C (model P.xBranch)
  have G0 : G.coeff 0=0 := by simp [G,coeff_zero_eq_eval_zero,eval_comp]
  have G1 : IsUnit (G.coeff 1) := by
    have H : G.derivative.eval 0=modelDerivative P.xBranch := by simp [G,derivative_comp,eval_comp]
    rw [←coeff_zero_eq_eval_zero,coeff_derivative] at H
    have E : G.coeff 1=modelDerivative P.xBranch := by simpa using H
    rw [E]
    exact branchUnit P
  obtain ⟨dx,dx0,dxEq⟩ := formal_solution G G0 G1 N N0
  refine ⟨⟨PowerSeries.C P.yOrd+dy,PowerSeries.C P.xBranch+dx,by simp [dy0],
    by simp [dx0],?_,?_⟩⟩
  · have H : dy^2+PowerSeries.C (2*P.yOrd)*dy=M := by simpa [F] using dyEq
    dsimp [M] at H
    rw [←P.ordCurve,map_mul,map_ofNat,map_pow] at H
    linear_combination H
  · rw [show PowerSeries.C P.xBranch+dx=dx+PowerSeries.C P.xBranch by ring]
    have H : aeval (dx+PowerSeries.C P.xBranch) g-PowerSeries.C (model P.xBranch)=N := by
      simpa [G,aeval_comp] using dxEq
    dsimp [N] at H
    linear_combination -H

def seriesAt (P : DiskPair) : SeriesAt P := Classical.choice (seriesAt_exists P)

private theorem evaluate_C' (q : Z₇) (hq : ‖q‖<1) (c : Z₇) :
    evaluate q hq (PowerSeries.C c)=c := (evaluate q hq).commutes c

private theorem residue_evaluate (q : Z₇) (hq : ‖q‖<1) (W : Z₇⟦X⟧) :
    residue7 (evaluate q hq W)=residue7 W.constantCoeff := by
  have H : (W-PowerSeries.C W.constantCoeff).constantCoeff=0 := by simp
  obtain ⟨R,E⟩ := PowerSeries.X_dvd_iff.mpr H
  have F := congrArg (fun S => residue7 (evaluate q hq S)) E
  simpa only [map_sub,map_mul,evaluate_C',evaluate_X,
    (residue_eq_zero_iff_small _).mpr hq,zero_mul,sub_eq_zero] using F

/-- The parameter pair is divided by seven. The two evaluated formal
coordinates give actual points on the full product of residue disks. -/
def pointAt {P : DiskPair} (S : SeriesAt P) (r : Z₇×Z₇) : DiskPair :=
  let U := evaluate (7*r.1) (small_seven r.1)
  let V := evaluate (7*r.2) (small_seven r.2)
  { xOrd := P.xOrd+7*r.1
    yOrd := U S.yOrd
    xBranch := V S.xBranch
    yBranch := P.yBranch+7*r.2
    ordCurve := by
      have E := congrArg U S.ordEquation
      simpa only [map_pow,←aeval_algHom_apply U,show ∀ x : Z₇, aeval x g=model x from fun x => eval_g x,map_add,evaluate_C',evaluate_X,U] using E
    branchCurve := by
      have E := congrArg V S.branchEquation
      simpa only [map_pow,←aeval_algHom_apply V,show ∀ x : Z₇, aeval x g=model x from fun x => eval_g x,map_add,evaluate_C',evaluate_X,V] using E
    xOrd_mod := by rw [map_add,map_mul,residue_seven,zero_mul,add_zero,P.xOrd_mod]
    yOrd_mod := by rw [residue_evaluate,S.yOrd_center,P.yOrd_mod]
    xBranch_mod := by rw [residue_evaluate,S.xBranch_center,P.xBranch_mod]
    yBranch_mod := by rw [map_add,map_mul,residue_seven,zero_mul,add_zero,P.yBranch_mod] }

theorem pointAt_eq_of_changes {P Q : DiskPair} (S : SeriesAt P) (r : Z₇×Z₇)
    (ord : Q.xOrd-P.xOrd=7*r.1) (branch : Q.yBranch-P.yBranch=7*r.2) :
    pointAt S r=Q := by
  let B := pointAt S r
  have ox : B.xOrd=Q.xOrd := by
    change P.xOrd+7*r.1=Q.xOrd
    rw [←ord]
    ring
  have by' : B.yBranch=Q.yBranch := by
    change P.yBranch+7*r.2=Q.yBranch
    rw [←branch]
    ring
  let F : Z₇[X] := X^2-C (model Q.xOrd)
  have ordRoot {A : DiskPair} (h : A.xOrd=Q.xOrd) : F.eval A.yOrd=0 := by
    simp [F,h,A.ordCurve]
  have hF : residue7 (F.eval P.yOrd)=0 := by
    rw [show F.eval P.yOrd=P.yOrd^2-model Q.xOrd by simp [F],map_sub,map_pow,
      P.yOrd_mod,residue_model,Q.xOrd_mod]
    decide +kernel
  have hD : IsUnit (F.derivative.eval P.yOrd) := by
    have H : F.derivative.eval P.yOrd=2*P.yOrd := by simp [F]; norm_num
    rw [H]
    exact ordUnit P
  obtain ⟨y,_,uniqueY⟩ := hensel_residue F hF hD
  have oy : B.yOrd=Q.yOrd := (uniqueY _ ⟨ordRoot ox,B.yOrd_mod.trans P.yOrd_mod.symm⟩).trans
    (uniqueY _ ⟨ordRoot rfl,Q.yOrd_mod.trans P.yOrd_mod.symm⟩).symm
  let G : Z₇[X] := g-C (Q.yBranch^2)
  have branchRoot {A : DiskPair} (h : A.yBranch=Q.yBranch) : G.eval A.xBranch=0 := by
    simp [G,←h,A.branchCurve]
  have hG : residue7 (G.eval P.xBranch)=0 := by
    rw [show G.eval P.xBranch=model P.xBranch-Q.yBranch^2 by simp [G],
      map_sub,residue_model,P.xBranch_mod,map_pow,Q.yBranch_mod]
    decide +kernel
  have hE : IsUnit (G.derivative.eval P.xBranch) := by
    simpa only [G,derivative_sub,derivative_C,sub_zero,eval_g_derivative] using branchUnit P
  obtain ⟨x,_,uniqueX⟩ := hensel_residue G hG hE
  have bx : B.xBranch=Q.xBranch :=
    (uniqueX _ ⟨branchRoot by',B.xBranch_mod.trans P.xBranch_mod.symm⟩).trans
      (uniqueX _ ⟨branchRoot rfl,Q.xBranch_mod.trans P.xBranch_mod.symm⟩).symm
  exact DiskPair.ext ox oy bx by'

theorem pointAt_bijective {P : DiskPair} (S : SeriesAt P) : Function.Bijective (pointAt S) := by
  constructor
  · intro r s E
    apply Prod.ext
    · have h := congrArg DiskPair.xOrd E
      change P.xOrd+7*r.1=P.xOrd+7*s.1 at h
      exact mul_left_cancel₀ (by norm_num : (7:Z₇)≠0) (add_left_cancel h)
    · have h := congrArg DiskPair.yBranch E
      change P.yBranch+7*r.2=P.yBranch+7*s.2 at h
      exact mul_left_cancel₀ (by norm_num : (7:Z₇)≠0) (add_left_cancel h)
  · intro Q
    have hx : (7:Z₇)∣Q.xOrd-P.xOrd := (PadicInt.norm_lt_one_iff_dvd _).mp
      ((residue_eq_zero_iff_small _).mp (by rw [map_sub,Q.xOrd_mod,P.xOrd_mod,sub_self]))
    have hy : (7:Z₇)∣Q.yBranch-P.yBranch := (PadicInt.norm_lt_one_iff_dvd _).mp
      ((residue_eq_zero_iff_small _).mp (by rw [map_sub,Q.yBranch_mod,P.yBranch_mod,sub_self]))
    obtain ⟨r,hr⟩ := hx
    obtain ⟨s,hs⟩ := hy
    exact ⟨(r,s),pointAt_eq_of_changes S (r,s) hr hs⟩

private theorem ordinaryDenConstant {P : DiskPair} (S : SeriesAt P) :
    (2*S.yOrd).constantCoeff=(ordUnit P).unit := by
  rw [IsUnit.unit_spec]
  simp only [map_mul,map_ofNat,S.yOrd_center]

private theorem branchDenConstant {P : DiskPair} (S : SeriesAt P) :
    (aeval S.xBranch g.derivative).constantCoeff=(branchUnit P).unit := by
  rw [IsUnit.unit_spec,g_aeval_constant,S.xBranch_center,eval_g_derivative]

def ordForm {P : DiskPair} (S : SeriesAt P) (j : ℕ) : Z₇⟦X⟧ :=
  (PowerSeries.C P.xOrd+T)^j * PowerSeries.invOfUnit (2*S.yOrd) (ordUnit P).unit

def branchForm {P : DiskPair} (S : SeriesAt P) (j : ℕ) : Z₇⟦X⟧ :=
  S.xBranch^j * PowerSeries.invOfUnit (aeval S.xBranch g.derivative) (branchUnit P).unit

theorem ordForm_const {P : DiskPair} (S : SeriesAt P) (j : ℕ) :
    (ordForm S j).constantCoeff=P.xOrd^j * ↑(ordUnit P).unit⁻¹ := by
  simp [ordForm,PowerSeries.constantCoeff_invOfUnit]

theorem branchForm_const {P : DiskPair} (S : SeriesAt P) (j : ℕ) :
    (branchForm S j).constantCoeff=P.xBranch^j * ↑(branchUnit P).unit⁻¹ := by
  simp [branchForm,PowerSeries.constantCoeff_invOfUnit,S.xBranch_center]

theorem ord_pullback {P : DiskPair} (S : SeriesAt P) (j : ℕ) :
    2*S.yOrd*ordForm S j=(PowerSeries.C P.xOrd+T)^j *
      PowerSeries.derivative Z₇ (PowerSeries.C P.xOrd+T) := by
  simp only [map_add,PowerSeries.derivative_C,PowerSeries.derivative_X,zero_add,mul_one,ordForm]
  calc
    _ = (PowerSeries.C P.xOrd+T)^j *
        (PowerSeries.invOfUnit (2*S.yOrd) (ordUnit P).unit * (2*S.yOrd)) := by ring
    _ = _ := by rw [PowerSeries.invOfUnit_mul _ _ (ordinaryDenConstant S),mul_one]

theorem branch_pullback {P : DiskPair} (S : SeriesAt P) (j : ℕ) :
    2*(PowerSeries.C P.yBranch+T)*branchForm S j=
      S.xBranch^j*PowerSeries.derivative Z₇ S.xBranch := by
  have E := congrArg (PowerSeries.derivative Z₇) S.branchEquation
  rw [Derivation.comp_aeval_eq (a := S.xBranch) (PowerSeries.derivative Z₇) g] at E
  simp only [PowerSeries.derivative_pow,map_add,PowerSeries.derivative_C,
    PowerSeries.derivative_X,zero_add,show (2:ℕ)-1=1 by decide,pow_one,smul_eq_mul,
    Nat.cast_ofNat,mul_one] at E
  rw [E,branchForm]
  calc
    _ = S.xBranch^j * ((PowerSeries.invOfUnit (aeval S.xBranch g.derivative) (branchUnit P).unit*
      aeval S.xBranch g.derivative) * PowerSeries.derivative Z₇ S.xBranch) := by ring
    _ = _ := by rw [PowerSeries.invOfUnit_mul _ _ (branchDenConstant S),one_mul]

#print axioms seriesAt_exists
#print axioms pointAt_bijective
#print axioms ord_pullback
#print axioms branch_pullback
end
end MagicSquareCenter.MixedAbelKernel
