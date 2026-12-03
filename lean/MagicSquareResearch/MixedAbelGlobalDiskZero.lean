import MagicSquareResearch.MixedAbelGlobalDiskFinite
import MagicSquareResearch.MixedAbelGlobalDiskFunction
import MagicSquareResearch.MixedAbelGlobalDiskLog
import MagicSquareResearch.MixedAbelDiskDivisorFinite
import MagicSquareResearch.MixedAbelMovingFibre

/-! The two centered contributions of the disk at (0,0). -/
namespace MagicSquareCenter.MixedAbelGlobalDisk

open Polynomial MixedAbelGlobalResidue MixedAbelDiskDivisor MixedAbelPolar MixedAbelTraceSupport
open MixedChabautyDisk (zeroPolynomial evaluate)
open MixedAbelRelation (differential)
open MixedAbelSpecialization (modelPolynomial)
open MixedAbelIdenticalFraction (ofScalar)
open MixedCantorGeometry (Affine base Y)
open scoped PowerSeries LaurentSeries

noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "Q₇" => ℚ_[7]
local notation "F" => FractionRing Affine
local notation "Xₚ" => (PowerSeries.X : Q₇⟦X⟧)
local instance : Algebra ℚ FunctionField := (ofScalar.comp (Rat.castHom Q₇)).toAlgebra

def zeroLogDifferential {a b : O} {v W : O⟦X⟧} (form : differential true a b v W)
    (f : F) (c : Q₇ˣ) (N : ℕ) : FunctionField :=
  aeval (restrictFunction (zeroChart v form.2.1) (zero_param v form.2.1) f/ofScalar (c:Q₇)-1)
    (MixedAbelBoundary.logPartial N)*frac (includeSeries W)

theorem zero_disk_evaluate_abscissa (a b : O) (v W : O⟦X⟧) (form : differential true a b v W)
    (q : O) (hq : ‖q‖<1) (x : O) (hx : ‖x‖<1)
    (point : aeval x (zeroPolynomial O)=q^2) : evaluate q hq v=x := by
  have G0 : (zeroPolynomial O).coeff 0=0 := by simp [zeroPolynomial]
  have G1 : (zeroPolynomial O).coeff 1=1 := by
    change ((X^4-16*X^3+126*X^2+80*X+1)*(X:O[X])).coeff (0+1)=1
    rw [coeff_mul_X]
    simp
  exact (MixedChabautyDisk.evaluate_chart (zeroPolynomial O) G0 G1 a b
    form.1 form.2.1 form.2.2 q hq).1 x hx point

private theorem shifted_zero_form {a b : O} {v W : O⟦X⟧} (form : differential true a b v W)
    (q : O) (hq : ‖q‖<1) :
    let e := shifted (K:=Q₇) q hq
    let x := e v
    let y := PowerSeries.C (integralMap q)+Xₚ
    x.constantCoeff=integralMap (evaluate q hq v) ∧
      y^2=aeval x (modelPolynomial Q₇) ∧
      e W*(2*y)=(PowerSeries.C (integralMap a)+PowerSeries.C (integralMap b)*x)*
        PowerSeries.derivative Q₇ x := by
  dsimp only
  let e := shifted (K:=Q₇) q hq
  have Y : e PowerSeries.X=PowerSeries.C (integralMap q)+Xₚ := by rw [shifted_X,add_comm]
  have C (z : O) : e (PowerSeries.C z)=PowerSeries.C (integralMap z) := shifted_C q hq z
  have D : e (PowerSeries.derivative O v)=PowerSeries.derivative Q₇ (e v) := shifted_derivative q hq v
  have G : (zeroPolynomial O).map (integralMap (K:=Q₇))=modelPolynomial Q₇ := by
    rw [←g_eq_zeroPolynomial,mapped_g_model]
  have E := congrArg e (show aeval v (zeroPolynomial O)=PowerSeries.X^2 from form.2.1)
  rw [shifted_aeval,map_pow,G,Y] at E
  have W' := congrArg e
    (show W*(2*PowerSeries.X)=(PowerSeries.C a+PowerSeries.C b*v)*PowerSeries.derivative O v
      from form.2.2)
  simp only [map_mul,map_add,map_ofNat,C,D,Y] at W'
  exact ⟨shifted_constant _ _ _,E.symm,W'⟩

private theorem zero_chart_log (a b : O) (v W : O⟦X⟧) (form : differential true a b v W)
    (q : O) (hq : ‖q‖<1) (e : RatFunc Q₇ →ₐ[Q₇] Q₇⸨X⸩) (z : Q₇⸨X⸩)
    (eq : z^2=e (pRat (modelPolynomial Q₇)))
    (hx : ps (shifted (K:=Q₇) q hq v)=e RatFunc.X)
    (hy : ps (shifted (K:=Q₇) q hq PowerSeries.X)=z)
    (f : F) (c : Q₇ˣ) (N : ℕ) :
    let R := logApprox f c N
    residue (localExpansion q hq (zeroLogDifferential form f c N))=
      residue ((e R.re+e R.im*z)*ps (shifted (K:=Q₇) q hq W)) := by
  let S := zeroChart v form.2.1
  let param := zero_param v form.2.1
  obtain ⟨X,Y⟩ := finite_expansion_xy S param q hq
  have H := localExpansion_logApprox e z eq (restrictFunction S param) q hq
    (X.trans hx) (Y.trans hy) f c N
  have I : localExpansion q hq (frac (includeSeries W))=ps (shifted (K:=Q₇) q hq W) := by
    simpa only [extendLaurent_self] using (localExpansion_integral (K:=Q₇) q hq W)
  change residue (localExpansion q hq (zeroLogDifferential form f c N))=
    residue (pairExpansion e z eq (logApprox f c N)*ps (shifted (K:=Q₇) q hq W))
  rw [zeroLogDifferential,map_mul,I,←H]

/-- At the noncentral point of the zero disk, pick the ordinary sheet with
the actual ordinate and recover the same finite logarithm residue. -/
theorem zero_disk_moving_residue (a b : O) (v W : O⟦X⟧) (form : differential true a b v W)
    (q : O) (hq : ‖q‖<1) (qn : integralMap (K:=Q₇) q≠0) :
    let x := integralMap (K:=Q₇) (evaluate q hq v)
    ∃ B : Q₇⟦X⟧, B.constantCoeff=integralMap q ∧
      (ps B)^2=finite x (pRat (modelPolynomial Q₇)) ∧
      ∀ (f : F) (c : Q₇ˣ) (N : ℕ),
      let R := logApprox f c N
      let A := RatFunc.C (integralMap a)+RatFunc.C (integralMap b)*RatFunc.X
      residue (localExpansion q hq (zeroLogDifferential form f c N))=
        residue (sheet (finite x R.re) (finite x R.im) (finite x A) (ps B)) := by
  let e := shifted (K:=Q₇) q hq
  let x := integralMap (K:=Q₇) (evaluate q hq v)
  let y := PowerSeries.C (integralMap (K:=Q₇) q)+Xₚ
  obtain ⟨xc,eq,hw⟩ := shifted_zero_form form q hq
  have yC : y.constantCoeff=integralMap q := by simp [y]
  have h := congrArg PowerSeries.constantCoeff eq
  rw [map_pow,constant_aeval,xc] at h
  change y.constantCoeff^2=(modelPolynomial Q₇).eval x at h
  rw [yC] at h
  obtain ⟨B,BC,BQ⟩ := exists_chart_at_ordinate (modelPolynomial Q₇) qn h
  obtain ⟨_,_,u,eu⟩ := nonzero_ordinate_parameter (modelPolynomial Q₇) xc qn eq
  have X : e v=PowerSeries.C x+Xₚ*(u:Q₇⟦X⟧) := by linear_combination eu
  let s := Xₚ*(u:Q₇⟦X⟧)
  let L := laurentSubst s (by simp [s]) (unit_parameter_linear u)
  let l := L.comp (finite x)
  have J := unramified_disk_residue (modelPolynomial Q₇) x (integralMap q)
    (integralMap a) (integralMap b) (e v) y (e W) B qn yC BC eq BQ u X hw
  obtain ⟨hX,hY,_⟩ := J 0 0
  have Q : (ps y)^2=l (pRat (modelPolynomial Q₇)) := by
    change L (ps B)=ps y at hY
    rw [←hY,←map_pow,BQ]
    rfl
  have yE : ps (e PowerSeries.X)=ps y := by congr 1; rw [shifted_X,add_comm]
  refine ⟨B,BC,BQ,fun f c N => ?_⟩
  let R := logApprox f c N
  exact (zero_chart_log a b v W form q hq l (ps y) Q hX.symm yE f c N).trans (J R.re R.im).2.2

private theorem zero_normalized :
    ∃ U : Q₇⟦X⟧, U.constantCoeff=1 ∧
      ((T:Q₇⸨X⸩)*squareSubst (ps U))^2=
        squareSubst (finite 0 (pRat (modelPolynomial Q₇))) := by
  apply exists_chart_at_branch (modelPolynomial Q₇) (c:=0) (s:=1)
  · simp [modelPolynomial]
  · exact one_ne_zero
  · rw [←coeff_zero_eq_eval_zero,coeff_derivative]
    simp [modelPolynomial,coeff_X_pow,coeff_C_mul]

/-- The center (0,0) contributes the finite trace residue of the same
normalized logarithm, with the disk parameter y. -/
theorem zero_disk_center_residue (a b : O) (v W : O⟦X⟧) (form : differential true a b v W)
    (hq : ‖(0:O)‖<1) (f : F) (c : Q₇ˣ) (N : ℕ) :
    let R := logApprox f c N
    let A := RatFunc.C (integralMap a)+RatFunc.C (integralMap b)*RatFunc.X
    residue (localExpansion 0 hq (zeroLogDifferential form f c N))=resFinite 0 (R.im*A) := by
  let e := shifted (K:=Q₇) 0 hq
  obtain ⟨xc,eq,hw⟩ := shifted_zero_form form 0 hq
  rw [evaluate_zero hq,form.1,map_zero] at xc
  simp only [map_zero,zero_add] at eq hw
  have d : (modelPolynomial Q₇).derivative.eval 0≠0 := by
    rw [←coeff_zero_eq_eval_zero,coeff_derivative]
    simp [modelPolynomial,coeff_X_pow,coeff_C_mul]
  obtain ⟨U,U0,H⟩ := zero_normalized
  let R := logApprox f c N
  obtain ⟨u,hX,hY,G⟩ := ramified_disk_residue (modelPolynomial Q₇) 0
    (integralMap a) (integralMap b) (e v) (e W) U xc d (U0.symm ▸ one_ne_zero) eq H hw R.re R.im
  let s := Xₚ*(u:Q₇⟦X⟧)
  let L := laurentSubst s (by simp [s]) (unit_parameter_linear u)
  let l := L.comp (squareSubst.comp (finite 0))
  have Q : (T:Q₇⸨X⸩)^2=l (pRat (modelPolynomial Q₇)) := by
    change L (T*squareSubst (ps U))=T at hY
    rw [←hY,←map_pow,H]
    rfl
  have yE : ps (e PowerSeries.X)=T := by rw [shifted_X,map_zero,map_zero,add_zero,ps_X]
  exact (zero_chart_log a b v W form 0 hq l T Q hX.symm yE f c N).trans G

/-- When the opposite sheet is regular, the residue of the noncentral
point is the entire finite trace contribution at its abscissa. -/
theorem zero_disk_moving_trace (a b : O) (v W : O⟦X⟧) (form : differential true a b v W)
    (q : O) (hq : ‖q‖<1) (qn : integralMap (K:=Q₇) q≠0)
    (f : F) (c : Q₇ˣ) (N : ℕ)
    (opposite : ∀ B : Q₇⟦X⟧, B.constantCoeff=integralMap q →
      (ps B)^2=finite (integralMap (evaluate q hq v)) (pRat (modelPolynomial Q₇)) →
      let x := integralMap (K:=Q₇) (evaluate q hq v)
      let R := logApprox f c N
      let A := RatFunc.C (integralMap a)+RatFunc.C (integralMap b)*RatFunc.X
      residue (sheet (finite x R.re) (finite x R.im) (finite x A) (-ps B))=0) :
    let x := integralMap (K:=Q₇) (evaluate q hq v)
    let R := logApprox f c N
    let A := RatFunc.C (integralMap a)+RatFunc.C (integralMap b)*RatFunc.X
    residue (localExpansion q hq (zeroLogDifferential form f c N))=resFinite x (R.im*A) := by
  obtain ⟨B,hB,BQ,eq⟩ := zero_disk_moving_residue a b v W form q hq qn
  have Bn : ps B≠0 := by
    intro Z
    exact qn (hB.symm.trans ((ps_coeff_zero B).symm.trans (by rw [Z,HahnSeries.coeff_zero])))
  let x := integralMap (K:=Q₇) (evaluate q hq v)
  let R := logApprox f c N
  let A : RatFunc Q₇ := RatFunc.C (integralMap a)+RatFunc.C (integralMap b)*RatFunc.X
  have H := unramified_finite_trace x R.re R.im A Bn
  rw [opposite B hB BQ,add_zero] at H
  exact (eq f c N).trans H

/-- The noncentral rational point is exactly the point selected by
evaluation at its ordinate in the integral zero chart. -/
theorem zero_disk_rational_abscissa {x y : ℚ} (curve : y^2=x*MixedPairHalf.D x)
    (loc : MixedAbelRelation.inDisk true x) (a b : O) (v W : O⟦X⟧)
    (form : differential true a b v W) (q : O) (hq : ‖q‖<1)
    (hy : integralMap (K:=Q₇) q=(y:Q₇)) :
    integralMap (K:=Q₇) (evaluate q hq v)=(x:Q₇) := by
  obtain ⟨p,_,hp,_,_⟩ := MixedAbelSpecialization.zero_disk_specialization curve loc
  have P : integralMap (K:=Q₇) p=(x:Q₇) := hp
  have small : ‖p‖<1 := by
    change ‖(p:Q₇)‖<1
    rw [show (p:Q₇)=(x:Q₇) from hp]
    exact lt_of_le_of_ne (by rw [←show (p:Q₇)=(x:Q₇) from hp]; exact p.property)
      (MixedAbelFibreSum.norm_ne_one_of_disk loc)
  have E : aeval p (zeroPolynomial O)=q^2 := by
    apply integralMap_injective (K:=Q₇)
    rw [map_pow,hy]
    change integralMap (K:=Q₇) ((zeroPolynomial O).eval p)=(y:Q₇)^2
    rw [←Polynomial.eval₂_at_apply,←Polynomial.eval_map,←g_eq_zeroPolynomial,mapped_g_model,P]
    rw [←MixedAbelTraceSupport.curve_map (K:=Q₇),Polynomial.eval_map]
    change MixedCantorLog.curve.eval₂ (Rat.castHom Q₇) ((Rat.castHom Q₇) x)=_
    rw [Polynomial.eval₂_at_apply,MixedCantorLog.curve_eval,←curve,map_pow]
    rfl
  rw [zero_disk_evaluate_abscissa a b v W form q hq p small E]
  exact P

/-- At the noncentral rational point of the active zero disk, the
principal relation kills the opposite sheet. The residue is the entire
trace contribution at the rational abscissa. -/
theorem zero_disk_rational_trace {x y : ℚ} (curve : y^2=x*MixedPairHalf.D x)
    (loc : MixedAbelRelation.inDisk true x) (xn : x≠0) (m n : ℤ)
    (f : Fˣ) (rel : MixedAbelRelation.anchor^n*
      toPrincipalIdeal Affine F f=(MixedAbelRelation.diskDivisor curve true)^m)
    (a b : O) (v W : O⟦X⟧) (form : differential true a b v W)
    (q : O) (hq : ‖q‖<1) (hy : integralMap (K:=Q₇) q=(y:Q₇))
    (c : Q₇ˣ) (N : ℕ) :
    let R := logApprox (f:F) c N
    let A := RatFunc.C (integralMap a)+RatFunc.C (integralMap b)*RatFunc.X
    residue (localExpansion q hq (zeroLogDifferential form (f:F) c N))=
      resFinite (x:Q₇) (R.im*A) := by
  have qn : integralMap (K:=Q₇) q≠0 := by
    rw [hy]
    exact tested_ordinate_nonzero curve xn
  have xa := zero_disk_rational_abscissa curve loc a b v W form q hq hy
  obtain ⟨B,hB,BQ,eq⟩ := zero_disk_moving_residue a b v W form q hq qn
  rw [hy] at hB
  rw [xa] at BQ eq
  let D : Q₇[X] := C (integralMap a)+C (integralMap b)*X
  have DA : pRat D=RatFunc.C (integralMap a)+RatFunc.C (integralMap b)*RatFunc.X := by
    change (algebraMap Q₇[X] (RatFunc Q₇))
      (C (integralMap a)+C (integralMap b)*X)=_
    rw [map_add,map_mul,RatFunc.algebraMap_C,RatFunc.algebraMap_C,RatFunc.algebraMap_X]
  rw [←DA]
  exact (eq (f:F) c N).trans (by
    rw [←DA]
    exact MixedAbelFibreSum.moving_sheet_trace curve true loc xn m n f rel B hB BQ c N D)

#print axioms zero_disk_rational_abscissa
#print axioms zero_disk_rational_trace
#print axioms zero_disk_evaluate_abscissa
#print axioms zero_disk_moving_trace
#print axioms zero_disk_moving_residue
#print axioms zero_disk_center_residue

end
end MagicSquareCenter.MixedAbelGlobalDisk
