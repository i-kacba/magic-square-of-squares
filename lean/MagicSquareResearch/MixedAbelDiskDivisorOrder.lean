import MagicSquareResearch.MixedAbelDiskDivisorInfinity
import MagicSquareResearch.MixedAbelDiskDivisorDegree

/-! The norm degree controls the center factor in the reciprocal chart. -/
namespace MagicSquareCenter.MixedAbelDiskDivisor

open Polynomial MixedCantorLog
open MixedCantorGeometry (Affine)
open scoped PowerSeries
noncomputable section

local instance primeSevenAtDivisorOrder : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "K" => ℚ_[7]
local notation "T" => (PowerSeries.X : Series)

abbrev poleParameter : FunctionField := frac (factor 0)

theorem poleParameter_ne_zero : poleParameter≠0 := by
  simpa only [map_zero] using (IsFractionRing.injective Disk FunctionField).ne
    (factor_ne_zero 0)

private def U (S : InfinityChart) : Diskˣ :=
  ((unramifiedUnit S).map includeSeries).unit

private theorem frac_ps (w : Series) : puncturedFunction (psIn w)=frac (includeSeries w) :=
  punctured_function_include _

private theorem v_times_unit (S : InfinityChart) :
    frac (includeSeries S.v)*frac (U S:Disk)=poleParameter^2 := by
  have E := congrArg (fun V => frac (includeSeries V)) (reciprocal_eq S)
  simp only [map_mul,map_pow] at E
  have H : (U S:Disk)=includeSeries (unramifiedFactor S) :=
    ((unramifiedUnit S).map includeSeries).unit_spec
  have Z : factor 0=includeSeries T := by simp [factor]
  change frac (includeSeries S.v)*frac (U S:Disk)=(frac (factor 0))^2
  rwa [H,Z]

private theorem v_times_x (S : InfinityChart) :
    frac (includeSeries S.v)*puncturedFunction (xInfinity S)=1 := by
  simpa only [map_mul,map_one,frac_ps] using congrArg puncturedFunction (vx S)

private theorem x_formula (S : InfinityChart) :
    puncturedFunction (xInfinity S)=frac (U S:Disk)/poleParameter^2 := by
  apply (eq_div_iff (pow_ne_zero _ poleParameter_ne_zero)).mpr
  rw [←v_times_unit S]
  linear_combination frac (U S:Disk) * v_times_x S

private theorem y_formula (S : InfinityChart) :
    puncturedFunction (yInfinity S)=frac ((U S:Disk)^3)/poleParameter^5 := by
  have Z : frac (includeSeries T)=poleParameter := by simp [factor]
  simp only [yInfinity,map_mul,map_pow,frac_ps,Z,x_formula]
  field_simp [poleParameter_ne_zero]

private def reverseCoefficient (S : InfinityChart) (p : ℚ[X]) : Disk :=
  (p.reverse.eval₂ rationalScalar (includeSeries S.v))*(U S:Disk)^p.natDegree

private theorem reverse_center_nonzero (S : InfinityChart) {p : ℚ[X]} (pn : p≠0) :
    atCenter (reverseCoefficient S p)≠0 := by
  unfold reverseCoefficient
  rw [map_mul,map_pow,hom_eval₂,center_include,S.v0,PadicInt.coe_zero,
    eval₂_at_zero,coeff_zero_reverse,RingHom.ext_rat (atCenter.comp rationalScalar) (Rat.castHom K)]
  have nz : (Rat.castHom K) p.leadingCoeff ≠ 0 := by
    simpa only [map_zero] using (Rat.castHom K).injective.ne (leadingCoeff_ne_zero.mpr pn)
  exact mul_ne_zero nz (pow_ne_zero _ ((U S).isUnit.map atCenter).ne_zero)

private theorem inverse_v (S : InfinityChart) :
    (puncturedFunction (xInfinity S))⁻¹=frac (includeSeries S.v) := by
  have H := v_times_x S
  have Xn : puncturedFunction (xInfinity S)≠0 := by
    intro E
    rw [E,mul_zero] at H
    exact zero_ne_one H
  apply mul_right_cancel₀ Xn
  rw [inv_mul_cancel₀ Xn,H]

private theorem eval_infty_polynomial (S : InfinityChart) (p : ℚ[X]) :
    puncturedFunction (evalInfinity S p)=frac (reverseCoefficient S p)/poleParameter^(2*p.natDegree) := by
  let f := (puncturedFunction.comp scIn)
  have scalar_eq : f=(algebraMap Disk FunctionField).comp rationalScalar := by
    exact RingHom.ext_rat _ _
  let Xf := puncturedFunction (xInfinity S)
  have Xn : Xf≠0 := by
    rw [show Xf=puncturedFunction (xInfinity S) from rfl,x_formula]
    exact div_ne_zero ((U S).isUnit.map (algebraMap Disk FunctionField)).ne_zero
      (pow_ne_zero _ poleParameter_ne_zero)
  let : Invertible Xf := invertibleOfNonzero Xn
  have E := eval₂_reverse_mul_pow f Xf p
  rw [invOf_eq_inv,inverse_v] at E
  change p.reverse.eval₂ f (frac (includeSeries S.v))*Xf^p.natDegree=p.eval₂ f Xf at E
  change puncturedFunction (p.eval₂ scIn (xInfinity S))=_
  rw [hom_eval₂,←E]
  unfold reverseCoefficient
  rw [scalar_eq,←hom_eval₂]
  change frac (p.reverse.eval₂ rationalScalar (includeSeries S.v))*Xf^p.natDegree=_
  rw [show Xf=puncturedFunction (xInfinity S) from rfl,x_formula,div_pow,←pow_mul]
  simp only [map_mul,map_pow,mul_div_assoc]

private theorem eval_affine (S : InfinityChart) (a : Affine) :
    puncturedFunction (restrictInfinity S a)=
      puncturedFunction (evalInfinity S a.re)+
      puncturedFunction (evalInfinity S a.im)*puncturedFunction (yInfinity S) := by
  change puncturedFunction ((evalInfinity S a.re)*1+
    (evalInfinity S a.im)*yInfinity S)=_
  simp only [mul_one,map_add,map_mul]

private theorem eval_zero_polynomial (S : InfinityChart) :
    puncturedFunction (evalInfinity S 0)=0 := by rw [map_zero,map_zero]

private theorem combine (a b : Disk) {i j : ℕ} (h : i≤j) :
    frac a/poleParameter^i+frac b/poleParameter^j =
      frac (a*(factor 0)^(j-i)+b)/poleParameter^j := by
  have E : poleParameter^j=poleParameter^i*poleParameter^(j-i) := by
    rw [←pow_add,Nat.add_sub_of_le h]
  simp only [map_add,map_mul,map_pow]
  apply (eq_div_iff (pow_ne_zero j poleParameter_ne_zero)).mpr
  rw [add_mul,div_mul_cancel₀ (frac b) (pow_ne_zero j poleParameter_ne_zero)]
  rw [E,←mul_assoc,div_mul_cancel₀ (frac a) (pow_ne_zero i poleParameter_ne_zero)]

private theorem center_combine (a b : Disk) {i j : ℕ} (h : i < j)
    (bn : atCenter b≠0) : atCenter (a*(factor 0)^(j-i)+b)≠0 := by
  have H : atCenter (factor 0)=0 := by simp [factor]
  rw [map_add,map_mul,map_pow,H,zero_pow (by omega : j-i≠0),mul_zero,zero_add]
  exact bn

private theorem norm_formula (a : Affine) : QuadraticAlgebra.norm a=a.re^2-curve*a.im^2 := by
  simp only [QuadraticAlgebra.norm_def,zero_mul,add_zero]
  ring

/-- After removing the pole given by the norm degree, an affine element
has nonzero value at the center of the reciprocal chart. -/
theorem affine_pole_form (S : InfinityChart) (a : Affine) (an : a≠0) :
    ∃ B : Disk, atCenter B≠0 ∧
      puncturedFunction (restrictInfinity S a)=
        frac B/poleParameter^(QuadraticAlgebra.norm a).natDegree := by
  let A := reverseCoefficient S a.re
  let B := reverseCoefficient S a.im*(U S:Disk)^3
  let i := 2*a.re.natDegree
  let j := 2*a.im.natDegree+5
  have r : puncturedFunction (evalInfinity S a.re)=frac A/poleParameter^i :=
    eval_infty_polynomial S a.re
  have s : puncturedFunction (evalInfinity S a.im)*puncturedFunction (yInfinity S)=
      frac B/poleParameter^j := by
    rw [eval_infty_polynomial,y_formula,←mul_div_mul_comm,←map_mul,←pow_add]
  have si (ar : a.re≠0) : atCenter A≠0 := reverse_center_nonzero S ar
  have sj (ai : a.im≠0) : atCenter B≠0 := by
    rw [show B=reverseCoefficient S a.im*(U S:Disk)^3 from rfl,map_mul,map_pow]
    exact mul_ne_zero (reverse_center_nonzero S ai)
      (pow_ne_zero _ ((U S).isUnit.map atCenter).ne_zero)
  have ndᵢ : (a.re^2).natDegree=i := by simp [i,natDegree_pow]
  have ndⱼ (ai : a.im≠0) : (curve*a.im^2).natDegree=j := by
    rw [natDegree_mul (by intro Z; simpa [Z] using MixedCantorGeometry.curve_degree) (pow_ne_zero _ ai)]
    · rw [natDegree_pow,MixedCantorGeometry.curve_degree]
      simp only [j]; omega
  by_cases ai : a.im=0
  · have ar : a.re≠0 := fun E => an (QuadraticAlgebra.ext E ai)
    refine ⟨A,si ar,?_⟩
    rw [eval_affine,ai,eval_zero_polynomial,zero_mul,add_zero,norm_formula,ai,
      zero_pow (by decide : 2≠0),mul_zero,sub_zero,ndᵢ]
    exact r
  by_cases ar : a.re=0
  · refine ⟨B,sj ai,?_⟩
    rw [eval_affine,ar,eval_zero_polynomial,zero_add,norm_formula,ar,zero_pow (by decide : 2≠0),
      zero_sub,natDegree_neg,ndⱼ ai,s]
  by_cases H : i < j
  · have D := natDegree_sub_eq_right_of_natDegree_lt (p:=a.re^2) (q:=curve*a.im^2)
      (by rwa [ndᵢ,ndⱼ ai])
    refine ⟨A*(factor 0)^(j-i)+B,center_combine A B H (sj ai),?_⟩
    rw [eval_affine,r,s,norm_formula,D,ndⱼ ai]
    exact combine A B H.le
  · have G : j < i := by dsimp [i,j] at H ⊢; omega
    have D := natDegree_sub_eq_left_of_natDegree_lt (p:=a.re^2) (q:=curve*a.im^2)
      (by rwa [ndᵢ,ndⱼ ai])
    refine ⟨B*(factor 0)^(i-j)+A,center_combine B A G (si ar),?_⟩
    rw [eval_affine,r,s,norm_formula,D,ndᵢ,add_comm]
    exact combine B A G.le

private def infinityRingMap (S : InfinityChart) : Affine →+* FunctionField :=
  puncturedFunction.comp (restrictInfinity S)

theorem infinityRingMap_injective (S : InfinityChart) : Function.Injective (infinityRingMap S) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  by_contra an
  obtain ⟨B,Bn,E⟩ := affine_pole_form S a an
  change puncturedFunction (restrictInfinity S a)=0 at ha
  rw [ha] at E
  have nonzero : frac B≠0 := by
    apply fun e => Bn ?_
    have b : B=0 := (IsFractionRing.injective Disk FunctionField) (e.trans (map_zero _).symm)
    rw [b,map_zero]
  exact (div_ne_zero nonzero (pow_ne_zero _ poleParameter_ne_zero)) E.symm

def infinityFunction (S : InfinityChart) : FractionRing Affine →+* FunctionField :=
  IsFractionRing.lift (g:=infinityRingMap S) (infinityRingMap_injective S)

theorem infinityFunction_apply (S : InfinityChart) (a : Affine) :
    infinityFunction S (algebraMap Affine (FractionRing Affine) a)=
      puncturedFunction (restrictInfinity S a) :=
  IsFractionRing.lift_algebraMap (infinityRingMap_injective S) _

#print axioms affine_pole_form
#print axioms infinityFunction_apply
end
end MagicSquareCenter.MixedAbelDiskDivisor
