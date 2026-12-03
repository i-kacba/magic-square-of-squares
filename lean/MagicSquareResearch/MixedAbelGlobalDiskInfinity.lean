import MagicSquareResearch.MixedAbelGlobalDiskCharts
import MagicSquareResearch.MixedAbelGlobalDiskShift

/-! The two global and disk uniformizers above the pole of x. -/
namespace MagicSquareCenter.MixedAbelGlobalDisk

open Polynomial MixedAbelGlobalResidue MixedChabautyDisk
open scoped PowerSeries LaurentSeries

noncomputable section

variable {K : Type*} [Field K] [CharZero K]
local notation "Xₚ" => (PowerSeries.X : K⟦X⟧)

theorem normalized_infinity_equation (U : K⟦X⟧)
    (H : (((T:K⸨X⸩)^5)⁻¹*squareSubst (ps U))^2=
      squareSubst (infinity (pRat (zeroPolynomial K)))) :
    (Xₚ*U.subst (Xₚ^2))^2=aeval (Xₚ^2) (infinityPolynomial K) := by
  let t : K⸨X⸩ := T
  let x := (t^2)⁻¹
  let y := (t^5)⁻¹*squareSubst (ps U)
  have hn : t≠0 := by simp [t]
  have xn : x≠0 := inv_ne_zero (pow_ne_zero _ hn)
  have E : y^2=(x^4-16*x^3+126*x^2+80*x+1)*x := by
    change y^2=squareSubst (infinity (pRat (zeroPolynomial K))) at H
    rw [infinity_poly,←Polynomial.aeval_algHom_apply,map_inv₀,squareSubst_T] at H
    change y^2=aeval x (zeroPolynomial K) at H
    simpa only [zeroPolynomial,map_mul,map_add,map_sub,map_one,map_ofNat,map_pow,aeval_X] using H
  have B := inverse_coordinate_equation xn (E.trans (mul_comm _ _))
  have V : ps (Xₚ^2)=x⁻¹ := by rw [ps_pow,ps_X]; simp [x,t]
  have W : ps (Xₚ*U.subst (Xₚ^2))=y/x^3 := by
    rw [ps_mul,ps_X,ps_square_subst]
    change t*squareSubst (ps U)=_
    dsimp [x,y]
    field_simp [hn] <;> ring
  apply HahnSeries.ofPowerSeries_injective (Γ:=ℤ)
  change ps ((Xₚ*U.subst (Xₚ^2))^2)=ps (aeval (Xₚ^2) (infinityPolynomial K))
  rw [ps_pow,W,ps_aeval,V]
  simpa [infinityPolynomial,map_ofNat] using B

/-- At the center of the infinity disk the normalized parameter is the
inverse of s ↦ s U(s²), where w=y/x³ is the disk parameter. -/
theorem infinity_coordinates (v U : K⟦X⟧) (v0 : v.constantCoeff=0)
    (U0 : U.constantCoeff≠0) (h : Xₚ^2=aeval v (infinityPolynomial K))
    (H : (((T:K⸨X⸩)^5)⁻¹*squareSubst (ps U))^2=
      squareSubst (infinity (pRat (zeroPolynomial K)))) :
    ∃ (s : K⟦X⟧) (s0 : s.constantCoeff=0) (s1 : s.coeff 1≠0),
      let L := laurentSubst s s0 s1
      L (((T:K⸨X⸩)^2)⁻¹)=(ps v)⁻¹ ∧
      L (((T:K⸨X⸩)^5)⁻¹*squareSubst (ps U))=(T:K⸨X⸩)/(ps v)^3 ∧
      subAt s s0 (Xₚ^2)=v := by
  have d : (infinityPolynomial K).derivative.eval 0≠0 := by
    rw [←coeff_zero_eq_eval_zero,coeff_derivative]
    simp [infinityPolynomial,coeff_mul_X]
  have P := normalized_infinity_equation U H
  have P' : (Xₚ*U.subst (Xₚ^2))^2=
      aeval (PowerSeries.C (0:K)+Xₚ^2) (infinityPolynomial K) := by simpa using P
  obtain ⟨u,hv,hw⟩ := ramified_matches (infinityPolynomial K) v0 d U0 h P'
  let s := Xₚ*(u:K⟦X⟧)
  have s0 : s.constantCoeff=0 := by simp [s]
  have s1 : s.coeff 1≠0 := by
    change (Xₚ*(u:K⟦X⟧)).coeff (0+1)≠0
    rw [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact isUnit_iff_ne_zero.mp ((PowerSeries.isUnit_iff_constantCoeff).mp u.isUnit)
  let L := laurentSubst s s0 s1
  have V : subAt s s0 (Xₚ^2)=v := by
    simpa only [map_zero,zero_add] using hv
  have E : L ((T:K⸨X⸩)^2)=ps v := by
    rw [←ps_X,←ps_pow,laurentSubst_ps,V]
  have W : L ((T:K⸨X⸩)*squareSubst (ps U))=T := by
    rw [←ps_square_subst,←ps_X,←ps_mul,laurentSubst_ps]
    change ps (subAt s s0 (Xₚ*U.subst (Xₚ^2)))=ps Xₚ
    rw [hw]
  have F : (((T:K⸨X⸩)^5)⁻¹*squareSubst (ps U))=
      ((T:K⸨X⸩)*squareSubst (ps U))/((T:K⸨X⸩)^2)^3 := by
    field_simp [show (T:K⸨X⸩)≠0 by simp]
  exact ⟨s,s0,s1,by rw [map_inv₀,E],by rw [F,map_div₀,map_pow,E,W],V⟩

/-- Residue above infinity after the reciprocal coordinate change.
The two minus signs in the reciprocal coefficient come from dx=-dv/v². -/
theorem infinity_disk_residue (v U w : K⟦X⟧) (v0 : v.constantCoeff=0)
    (U0 : U.constantCoeff≠0) (h : Xₚ^2=aeval v (infinityPolynomial K))
    (H : (((T:K⸨X⸩)^5)⁻¹*squareSubst (ps U))^2=
      squareSubst (infinity (pRat (zeroPolynomial K))))
    (a b : K) (r₀ r₁ : RatFunc K)
    (hw : w*(2*Xₚ)=(PowerSeries.C (-b)+PowerSeries.C (-a)*v)*PowerSeries.derivative K v) :
    ∃ (s : K⟦X⟧) (s0 : s.constantCoeff=0) (s1 : s.coeff 1≠0),
      let e := (laurentSubst s s0 s1).comp (squareSubst.comp infinity)
      e RatFunc.X=(ps v)⁻¹ ∧
      laurentSubst s s0 s1 (((T:K⸨X⸩)^5)⁻¹*squareSubst (ps U))=
        (T:K⸨X⸩)/(ps v)^3 ∧
      residue ((e r₀+e r₁*((T:K⸨X⸩)/(ps v)^3))*ps w)=
        resInfinity (r₁*(RatFunc.C a+RatFunc.C b*RatFunc.X)) := by
  obtain ⟨s,s0,s1,hx,hy,hv⟩ := infinity_coordinates v U v0 U0 h H
  let L := laurentSubst s s0 s1
  let e := L.comp (squareSubst.comp infinity)
  let t : K⸨X⸩ := T
  let y := (t^5)⁻¹*squareSubst (ps U)
  let A := RatFunc.C a+RatFunc.C b*RatFunc.X
  have X : e RatFunc.X=(ps v)⁻¹ := by
    change L (squareSubst (infinity RatFunc.X))=_
    rw [infinity_X,map_inv₀,squareSubst_T]
    exact hx
  have V : L (t^2)=ps v := by
    change L ((T:K⸨X⸩)^2)=_
    rw [←ps_X,←ps_pow,laurentSubst_ps,hv]
  have dv := laurent_chain_power s s0 s1 (Xₚ^2)
  rw [hv,PowerSeries.derivative_pow,PowerSeries.derivative_X] at dv
  simp only [show (2:ℕ)-1=1 by decide,Nat.cast_ofNat,pow_one,mul_one,ps_mul,ps_two,ps_X] at dv
  change ps (PowerSeries.derivative K v)=L (2*t)*ps (PowerSeries.derivative K s) at dv
  have tn : t≠0 := by simp [t]
  have vn : ps v≠0 := V ▸ (map_ne_zero L).2 (pow_ne_zero 2 tn)
  have twoN : (2:K⸨X⸩)≠0 := by
    simpa only [map_ofNat] using
      (map_ne_zero (algebraMap K K⸨X⸩)).2 (show (2:K)≠0 by norm_num)
  have W := congrArg (HahnSeries.ofPowerSeries ℤ K) hw
  change _ = _ at W
  simp only [map_add,map_mul,map_ofNat,ps_X,ps_C,map_neg] at W
  have A' : e A=scalar a+scalar b*(ps v)⁻¹ := by
    simp only [A,map_add,map_mul,X,show ∀ z : K, e (RatFunc.C z)=scalar z from e.commutes]
  have dx : (-2/t^3 : K⸨X⸩)=(-(t^2)⁻¹^2)*(2*t) := by
    field_simp [tn]
  letI : CharZero K⸨X⸩ := charZero_of_injective_algebraMap (algebraMap K K⸨X⸩).injective
  have B : ps w=e A/(2*(t/(ps v)^3))*L (-2/t^3)*ps (PowerSeries.derivative K s) := by
    calc
      ps w = (-(scalar b+scalar a*ps v))/(2*t)*ps (PowerSeries.derivative K v) := by
        rw [div_mul_eq_mul_div]
        apply (eq_div_iff (mul_ne_zero twoN tn)).mpr
        simpa only [neg_add,neg_mul] using W
      _ = _ := by
        rw [A',dx,map_mul,map_neg,map_pow,map_inv₀,V,dv,
          ←inverse_coordinate_form (scalar a) (scalar b) vn tn]
        ring
  have un : ps U≠0 := by
    intro Z
    exact U0 ((ps_coeff_zero U).symm.trans (by rw [Z,HahnSeries.coeff_zero]))
  let G := sheet (squareSubst (infinity r₀)) (squareSubst (infinity r₁))
    (squareSubst (infinity A)) y * (-2/t^3)
  have Ly : L y=t/(ps v)^3 := hy
  have LG : L G=(e r₀+e r₁*(t/(ps v)^3))*e A/(2*(t/(ps v)^3))*L (-2/t^3) := by
    dsimp only [G,sheet,e,AlgHom.comp_apply]
    simp only [map_add,map_mul,map_div₀,map_ofNat,Ly]
  refine ⟨s,s0,s1,X,hy,?_⟩
  calc
    _ = residue (L G * ps (PowerSeries.derivative K s)) := by
      rw [LG,B]
      apply congrArg residue
      dsimp only [t]
      ring
    _ = residue G := residue_transport s s0 s1 G
    _ = _ := ramified_infinity_trace r₀ r₁ A un

/-- Away from the center of the reciprocal disk, x-c again gives the
ordinary trace parameter. Its linear coefficient is −v₁/v₀². -/
theorem reciprocal_finite_parameter (v : K⟦X⟧) (b : K)
    (vn : v.constantCoeff≠0) (bn : b≠0)
    (h : (PowerSeries.C b+Xₚ)^2=aeval v (infinityPolynomial K)) :
    let s := v⁻¹-PowerSeries.C (v.constantCoeff⁻¹)
    s.constantCoeff=0 ∧ s.coeff 1= -(v.constantCoeff⁻¹)^2*v.coeff 1 ∧
      ∃ u : K⟦X⟧ˣ, s=Xₚ*(u:K⟦X⟧) := by
  obtain ⟨_,E,_⟩ := nonzero_ordinate_parameter (infinityPolynomial K) rfl bn h
  have v1 : v.coeff 1≠0 := by
    intro Z
    rw [Z,mul_zero] at E
    exact mul_ne_zero (by norm_num : (2:K)≠0) bn E.symm
  let s := v⁻¹-PowerSeries.C (v.constantCoeff⁻¹)
  have s0 : s.constantCoeff=0 := by simp [s,PowerSeries.constantCoeff_inv]
  have s1 : s.coeff 1= -(v.constantCoeff⁻¹)^2*v.coeff 1 := by
    have coeffD (f : K⟦X⟧) : (PowerSeries.derivative K f).constantCoeff=f.coeff 1 := by
      rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_derivative]
      simp
    rw [←coeffD,show PowerSeries.derivative K s=PowerSeries.derivative K (v⁻¹) by simp [s],
      PowerSeries.derivative_inv',map_mul,map_neg,map_pow,PowerSeries.constantCoeff_inv,coeffD]
  refine ⟨s0,s1,parameter_unit s0 ?_⟩
  rw [s1]
  exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero vn))) v1

omit [CharZero K] in
/-- Reciprocal differential at a finite point of the infinity disk. -/
theorem reciprocal_finite_form (v z w : K⟦X⟧) (vn : v.constantCoeff≠0) (a b : K)
    (h : w*(2*z)=(PowerSeries.C (-b)+PowerSeries.C (-a)*v)*PowerSeries.derivative K v) :
    let x := v⁻¹
    let y := z*x^3
    w*(2*y)=(PowerSeries.C a+PowerSeries.C b*x)*PowerSeries.derivative K x := by
  let x := v⁻¹
  have E : v*x=1 := PowerSeries.mul_inv_cancel v vn
  have D : PowerSeries.derivative K x= -x^2*PowerSeries.derivative K v :=
    PowerSeries.derivative_inv' v
  change w*(2*(z*x^3))=(PowerSeries.C a+PowerSeries.C b*x)*PowerSeries.derivative K x
  calc
    _ = x^3*(w*(2*z)) := by ring
    _ = _ := by
      rw [h,D,map_neg,map_neg]
      linear_combination -(PowerSeries.C a*x^2*PowerSeries.derivative K v)*E

omit [CharZero K] in
theorem zeroPolynomial_eq_model :
    zeroPolynomial K=MixedAbelSpecialization.modelPolynomial K := by
  unfold zeroPolynomial MixedAbelSpecialization.modelPolynomial
  simp only [map_ofNat]
  ring

section IntegralDisk

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "Q₇" => ℚ_[7]

variable [Algebra Q₇ K]

/-- At the center of the actual reciprocal disk, transport the evaluated
differential coefficient and the rational multiplier to the trace chart. -/
theorem shifted_infinity_disk_residue (v W : O⟦X⟧) (v0 : v.constantCoeff=0)
    (E : aeval v (infinityPolynomial O)=PowerSeries.X^2)
    (a b : O)
    (hw : W*(2*PowerSeries.X)=(PowerSeries.C (-b)+PowerSeries.C (-a)*v)*PowerSeries.derivative O v)
    (U : K⟦X⟧) (U0 : U.constantCoeff≠0)
    (H : (((T:K⸨X⸩)^5)⁻¹*squareSubst (ps U))^2=
      squareSubst (infinity (pRat (MixedAbelSpecialization.modelPolynomial K))))
    (hq : ‖(0:O)‖<1) (r₀ r₁ : RatFunc K) :
    let V := shifted (K:=K) 0 hq v
    let w := shifted (K:=K) 0 hq W
    ∃ (s : K⟦X⟧) (s0 : s.constantCoeff=0) (s1 : s.coeff 1≠0),
      let e := (laurentSubst s s0 s1).comp (squareSubst.comp infinity)
      e RatFunc.X=(ps V)⁻¹ ∧
        laurentSubst s s0 s1 (((T:K⸨X⸩)^5)⁻¹*squareSubst (ps U))=
          (T:K⸨X⸩)/(ps V)^3 ∧
        residue ((e r₀+e r₁*((T:K⸨X⸩)/(ps V)^3))*ps w)=
          resInfinity (r₁*(RatFunc.C (integralMap a)+RatFunc.C (integralMap b)*RatFunc.X)) := by
  obtain ⟨C,Q,F⟩ := shifted_reciprocal (K:=K) 0 hq v W a b E hw
  rw [evaluate_zero hq,v0,map_zero] at C
  simp only [map_zero,zero_add] at Q F
  exact infinity_disk_residue _ U _ C U0 Q (by simpa only [zeroPolynomial_eq_model] using H)
    (integralMap a) (integralMap b) r₀ r₁ F

#print axioms shifted_infinity_disk_residue

end IntegralDisk

#print axioms reciprocal_finite_parameter
#print axioms reciprocal_finite_form
#print axioms normalized_infinity_equation
#print axioms infinity_coordinates
#print axioms infinity_disk_residue

end
end MagicSquareCenter.MixedAbelGlobalDisk
