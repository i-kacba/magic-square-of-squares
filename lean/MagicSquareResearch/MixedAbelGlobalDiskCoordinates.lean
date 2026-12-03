import MagicSquareResearch.MixedAbelGlobalResidueCharts
import MagicSquareResearch.MixedAbelResidueParameter
import Mathlib.RingTheory.PowerSeries.Derivative

/-! Formal parameter changes at a specified point of a hyperelliptic chart. -/
namespace MagicSquareCenter.MixedAbelGlobalDisk

open Polynomial
open scoped PowerSeries

noncomputable section

variable {K : Type*} [Field K]

local notation "T" => (PowerSeries.X : K⟦X⟧)

def subAt (s : K⟦X⟧) (s0 : s.constantCoeff=0) : K⟦X⟧ →ₐ[K] K⟦X⟧ :=
  PowerSeries.substAlgHom (.of_constantCoeff_zero s0)

theorem subAt_eq (s : K⟦X⟧) (s0 : s.constantCoeff=0) (f : K⟦X⟧) :
    subAt s s0 f=f.subst s :=
  congrFun (PowerSeries.coe_substAlgHom (.of_constantCoeff_zero s0)) f

@[simp] theorem subAt_X (s : K⟦X⟧) (s0 : s.constantCoeff=0) : subAt s s0 T=s :=
  (subAt_eq s s0 _).trans (PowerSeries.subst_X (.of_constantCoeff_zero s0))

@[simp] theorem subAt_C (s : K⟦X⟧) (s0 : s.constantCoeff=0) (c : K) :
    subAt s s0 (PowerSeries.C c)=PowerSeries.C c := (subAt s s0).commutes c

theorem subAt_const (s : K⟦X⟧) (s0 : s.constantCoeff=0) (f : K⟦X⟧) :
    (subAt s s0 f).constantCoeff=f.constantCoeff := by
  obtain ⟨v,V⟩ := PowerSeries.X_dvd_iff.mpr (show
    (f-PowerSeries.C f.constantCoeff).constantCoeff=0 by simp)
  have E : f=PowerSeries.C f.constantCoeff+T*v := by linear_combination V
  have H := congrArg (fun z => (subAt s s0 z).constantCoeff) E
  simpa only [map_add,map_mul,subAt_C,subAt_X,PowerSeries.constantCoeff_C,s0,zero_mul,add_zero] using H

theorem parameter_unit {s : K⟦X⟧} (s0 : s.constantCoeff=0) (s1 : s.coeff 1≠0) :
    ∃ u : K⟦X⟧ˣ, s=T*(u:K⟦X⟧) := by
  obtain ⟨v,E⟩ := PowerSeries.X_dvd_iff.mpr s0
  have C : s.coeff 1=v.constantCoeff := by
    rw [E,show (1:ℕ)=0+1 by decide,PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have V := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr (C ▸ s1))
  exact ⟨V.unit,by rw [IsUnit.unit_spec]; exact E⟩

private def psConstant : K⟦X⟧ →ₐ[K] K where
  toRingHom := PowerSeries.constantCoeff
  commutes' a := PowerSeries.constantCoeff_C a

theorem constant_aeval (x : K⟦X⟧) (g : K[X]) :
    (aeval x g).constantCoeff=g.eval x.constantCoeff :=
  (Polynomial.aeval_algHom_apply psConstant x g).symm

/-- At a point where g' is nonzero, a chosen value of g determines
the formal abscissa with a fixed constant coefficient. -/
theorem abscissa_unique (g : K[X]) {x z : K⟦X⟧} {c : K}
    (xc : x.constantCoeff=c) (zc : z.constantCoeff=c) (d : g.derivative.eval c≠0)
    (h : aeval x g=aeval z g) : x=z := by
  let G := g.comp (X+C c)-C (g.eval c)
  let F : K⟦X⟧ := G
  let v : K⟦X⟧ := x-PowerSeries.C c
  let w : K⟦X⟧ := z-PowerSeries.C c
  have v0 : v.constantCoeff=0 := by simp [v,xc]
  have w0 : w.constantCoeff=0 := by simp [w,zc]
  have F0 : F.constantCoeff=0 := by
    rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply]
    change PowerSeries.coeff 0 (G:K⟦X⟧)=0
    rw [Polynomial.coeff_coe,coeff_zero_eq_eval_zero]
    simp [G,eval_comp]
  have F1 : IsUnit (F.coeff 1) := by
    change IsUnit (PowerSeries.coeff 1 (G:K⟦X⟧))
    rw [Polynomial.coeff_coe]
    have H : G.derivative.eval 0=g.derivative.eval c := by
      simp [G,derivative_comp,eval_comp]
    rw [←coeff_zero_eq_eval_zero,coeff_derivative] at H
    have H' : G.coeff 1=g.derivative.eval c := by simpa using H
    exact isUnit_iff_ne_zero.mpr (H'.symm ▸ d)
  let I := F.substInvOfIsUnit F1
  have E : F.subst v=F.subst w := by
    rw [PowerSeries.subst_coe (.of_constantCoeff_zero v0),PowerSeries.subst_coe (.of_constantCoeff_zero w0)]
    simp only [G,map_sub,map_add,aeval_comp,aeval_X,aeval_C,PowerSeries.algebraMap_eq]
    dsimp only [v,w]
    rw [sub_add_cancel,sub_add_cancel,h]
  have J := congrArg (fun f : K⟦X⟧ => I.subst f) E
  have key (l : K⟦X⟧) (l0 : l.constantCoeff=0) : I.subst (F.subst l)=l := by
    rw [←PowerSeries.subst_comp_subst_apply (.of_constantCoeff_zero F0) (.of_constantCoeff_zero l0),
      F.subst_substInvOfIsUnit_left F0 F1,PowerSeries.subst_X (.of_constantCoeff_zero l0)]
  have V : v=w := (key v v0).symm.trans (J.trans (key w w0))
  exact sub_left_inj.mp V

variable [CharZero K]

theorem ordinate_unique {y z : K⟦X⟧} {b : K} (yb : y.constantCoeff=b)
    (zb : z.constantCoeff=b) (bn : b≠0) (h : y^2=z^2) : y=z := by
  have E : (y-z)*(y+z)=0 := by linear_combination h
  rcases mul_eq_zero.mp E with A|B
  · exact sub_eq_zero.mp A
  · have H := congrArg PowerSeries.constantCoeff B
    rw [map_add,map_zero,yb,zb,←two_mul] at H
    exact False.elim (mul_ne_zero (by norm_num) bn H)

/-- Away from ordinate zero on the y-parameter disk, x-c is a uniformizer.
The exact linear coefficient follows by differentiating the curve equation. -/
theorem nonzero_ordinate_parameter (g : K[X]) {x : K⟦X⟧} {c b : K}
    (xc : x.constantCoeff=c) (bn : b≠0)
    (h : (PowerSeries.C b+T)^2=aeval x g) :
    (x-PowerSeries.C c).constantCoeff=0 ∧
    g.derivative.eval c * x.coeff 1=2*b ∧
    ∃ u : K⟦X⟧ˣ, x-PowerSeries.C c=T*(u:K⟦X⟧) := by
  have E := congrArg (PowerSeries.derivative K) h
  rw [Derivation.comp_aeval_eq (a := x) (PowerSeries.derivative K) g] at E
  have D := congrArg PowerSeries.constantCoeff E
  have F : g.derivative.eval c * x.coeff 1=2*b := by
    simp only [PowerSeries.derivative_pow,map_add,PowerSeries.derivative_C,PowerSeries.derivative_X,zero_add,
      show (2:ℕ)-1=1 by decide,pow_one,Nat.cast_ofNat,mul_one,
      smul_eq_mul,map_mul,map_ofNat,PowerSeries.constantCoeff_C,PowerSeries.constantCoeff_X,add_zero,
      constant_aeval,xc,←PowerSeries.coeff_zero_eq_constantCoeff_apply (PowerSeries.derivative K x),
      PowerSeries.coeff_derivative,zero_add] at D
    linear_combination -D
  have Q : (x-PowerSeries.C c).constantCoeff=0 := by simp [xc]
  refine ⟨Q,F,parameter_unit Q ?_⟩
  have X1 : x.coeff 1≠0 := by
    intro Z
    rw [Z,mul_zero] at F
    exact mul_ne_zero (by norm_num) bn F.symm
  simpa only [map_sub,PowerSeries.coeff_C,one_ne_zero,if_false,sub_zero] using X1

/-- Match a chosen sign of the ordinary global ordinate with a chart
written using a formal unit in x-c. This includes an ordinary point of a
disk whose reduction is a branch point. -/
theorem ordinary_matches (g : K[X]) {x y Y : K⟦X⟧} {c b : K} (bn : b≠0)
    (yb : y.constantCoeff=b) (Yb : Y.constantCoeff=b)
    (h : y^2=aeval x g) (H : Y^2=aeval (PowerSeries.C c+T) g)
    (u : K⟦X⟧ˣ) (hu : x=PowerSeries.C c+T*(u:K⟦X⟧)) :
    let s := T*(u:K⟦X⟧)
    let e := subAt s (by simp [s])
    e (PowerSeries.C c+T)=x ∧ e Y=y := by
  dsimp only
  let s := T*(u:K⟦X⟧)
  let e := subAt s (by simp [s])
  have X : e (PowerSeries.C c+T)=x := by
    simp only [e,map_add,subAt_C,subAt_X]
    exact hu.symm
  have E : (e Y)^2=aeval x g := by
    calc
      _ = e (Y^2) := (map_pow e Y 2).symm
      _ = e (aeval (PowerSeries.C c+T) g) := congrArg e H
      _ = _ := (Polynomial.aeval_algHom_apply e _ g).symm.trans (congrArg (fun z => aeval z g) X)
  exact ⟨X,ordinate_unique ((subAt_const _ _ _).trans Yb) yb bn (E.trans h.symm)⟩

omit [CharZero K] in
/-- At a branch point the inverse of the global ordinate s U(s²)
constructs the change of parameter. Its constant term is zero and
its linear coefficient is the inverse of U(0). -/
theorem ramified_matches (g : K[X]) {c : K} {x U : K⟦X⟧}
    (xc : x.constantCoeff=c) (simple : g.derivative.eval c≠0) (U0 : U.constantCoeff≠0)
    (h : T^2=aeval x g)
    (H : (T*(U.subst (T^2)))^2=aeval (PowerSeries.C c+T^2) g) :
    ∃ u : K⟦X⟧ˣ,
      let e := subAt (T*(u:K⟦X⟧)) (by simp)
      e (PowerSeries.C c+T^2)=x ∧ e (T*U.subst (T^2))=T := by
  let Y : K⟦X⟧ := T*U.subst (T^2)
  have Y0 : Y.constantCoeff=0 := by simp [Y]
  have Y1 : IsUnit (Y.coeff 1) := by
    apply isUnit_iff_ne_zero.mpr
    change PowerSeries.coeff (0+1) (T*U.subst (T^2))≠0
    rw [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.constantCoeff_subst_X_pow (by decide : 2≠0),Algebra.algebraMap_self,RingHom.id_apply]
    exact U0
  let s := Y.substInvOfIsUnit Y1
  have s0 : s.constantCoeff=0 := PowerSeries.constantCoeff_substInvOfIsUnit Y _ 
  have s1 : s.coeff 1≠0 := by
    change (Y.substInvOfIsUnit Y1).coeff 1≠0
    rw [PowerSeries.coeff_one_substInvOfIsUnit]
    exact Units.ne_zero _
  obtain ⟨u,eu⟩ := parameter_unit s0 s1
  have ys : subAt s s0 Y=T := by
    rw [subAt_eq]
    exact Y.subst_substInvOfIsUnit_right Y0 Y1
  have xs : (subAt s s0 (PowerSeries.C c+T^2)).constantCoeff=c :=
    (subAt_const _ _ _).trans (by simp)
  have eq : aeval (subAt s s0 (PowerSeries.C c+T^2)) g=aeval x g := by
    rw [Polynomial.aeval_algHom_apply,←H,map_pow]
    change (subAt s s0 Y)^2=_
    rw [ys,h]
  have X := abscissa_unique g xs xc simple eq
  refine ⟨u,?_⟩
  change _ ∧ _
  simpa only [eu] using And.intro X ys

/-- Differential coefficients obey the chain rule, including the case
where the ordinate vanishes at the center. -/
theorem form_transport (s : K⟦X⟧) (s0 : s.constantCoeff=0) (a b : K)
    {X Y W x y w : K⟦X⟧} (yn : y≠0)
    (hx : subAt s s0 X=x) (hy : subAt s s0 Y=y)
    (H : W*(2*Y)=(PowerSeries.C a+PowerSeries.C b*X)*PowerSeries.derivative K X)
    (h : w*(2*y)=(PowerSeries.C a+PowerSeries.C b*x)*PowerSeries.derivative K x) :
    w=subAt s s0 W * PowerSeries.derivative K s := by
  have d := PowerSeries.derivative_subst (f:=X) (.of_constantCoeff_zero s0)
  rw [← subAt_eq s s0 X, ← subAt_eq s s0 (PowerSeries.derivative K X)] at d
  rw [hx] at d
  have E := congrArg (fun z => subAt s s0 z) H
  simp only [map_mul,map_add,map_ofNat,subAt_C,hx,hy] at E
  have twoN : (2:K⟦X⟧)≠0 := by
    intro H
    exact (show (2:K)≠0 by norm_num) (by
      simpa only [map_ofNat,map_zero] using congrArg PowerSeries.constantCoeff H)
  apply mul_right_cancel₀ (mul_ne_zero twoN yn)
  rw [h,d]
  linear_combination -PowerSeries.derivative K s*E

#print axioms nonzero_ordinate_parameter
#print axioms ordinary_matches
#print axioms ramified_matches
#print axioms form_transport

end
end MagicSquareCenter.MixedAbelGlobalDisk
