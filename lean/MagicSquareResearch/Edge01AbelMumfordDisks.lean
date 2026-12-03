import MagicSquareResearch.Edge01AbelExactAnchor
import MagicSquareResearch.Edge01AbelSupport

/-! The two literal Mumford generators on each of the 43-adic disks. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel

open Polynomial Edge01SquareDisk
open scoped PowerSeries nonZeroDivisors
noncomputable section

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local notation "O" => ℤ_[43]
local notation "T" => (PowerSeries.X : Series)
local notation "Cₛ" => (PowerSeries.C : O →+* Series)

private theorem span_mul_unit {a b s : Series} (hs : IsUnit s) :
    (Ideal.span {a*s,b}:Ideal Series)=Ideal.span {a,b} := by
  rw [←Set.singleton_union,←Set.singleton_union,Ideal.span_union,Ideal.span_union]
  have E : (Ideal.span {a*s}:Ideal Series)=Ideal.span {a} := by
    obtain ⟨u,hu⟩ := hs
    apply Ideal.span_singleton_eq_span_singleton.mpr
    refine ⟨u⁻¹,?_⟩
    rw [←hu,mul_assoc,Units.mul_inv,mul_one]
  rw [E]

private theorem span_shift {a b v : Series} :
    (Ideal.span {a,b+a*v}:Ideal Series)=Ideal.span {a,b} :=
  Ideal.span_pair_add_left_mul a b v

private theorem series_unit {f : Series} (hf : reduce43 f.constantCoeff≠0) : IsUnit f :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (unit_of_residue hf)

private theorem series_divided_difference (u : Series) (x : O) (f : O[X]) :
    ∃ Q : O[X], f-C (f.eval x)=(X-C x)*Q ∧
      aeval u f-Cₛ (f.eval x)=(u-Cₛ x)*aeval u Q := by
  obtain ⟨Q,hQ⟩ := (X_sub_C_dvd_sub_C_eval : X-C x ∣ f-C (f.eval x))
  refine ⟨Q,hQ,?_⟩
  have E := congrArg (Polynomial.aeval u) hQ
  simpa only [map_sub,map_mul,aeval_C,aeval_X,
    show ∀ a : O, algebraMap O Series a=Cₛ a from fun _ => rfl] using E

private theorem factor_eval (u : Series) (x z : O) :
    aeval u ((X-C x)*(X-C z))=(u-Cₛ x)*(u-Cₛ z) := by
  simp only [map_mul,map_sub,aeval_X,aeval_C,
    show ∀ a : O, algebraMap O Series a=Cₛ a from fun _ => rfl]

private theorem ordinary_unit_of_zero {z : O} (rz : reduce43 z=0) :
    IsUnit (1+T-Cₛ z) := by
  apply series_unit
  simp [rz]

/-- On the ordinary disk the numerator contributes the single factor
T-(x-1). The opposite sheet has a unit as its second generator. -/
theorem ordinary_mumford_factors (P : OrdinaryChart) {x y z : O} (v : O[X])
    (hx : v.eval x=y) (cy : y^2=(curvePolynomial O).eval x)
    (ry : reduce43 y=3) (rz : reduce43 z=0) :
    (Ideal.span {aeval (1+T) ((X-C x)*(X-C z)),P.Y-aeval (1+T) v}:Ideal Series)=
      Ideal.span {T-Cₛ (x-1)} ∧
    (Ideal.span {aeval (1+T) ((X-C x)*(X-C z)),-P.Y-aeval (1+T) v}:Ideal Series)=⊤ := by
  obtain ⟨q,_,h⟩ := series_divided_difference (1+T) x v
  rw [hx] at h
  have H (U : Series) :
      U-aeval (1+T) v=U-Cₛ y+(1+T-Cₛ x)*(-aeval (1+T) q) := by
    linear_combination -h
  have A := ordinary_point_factors P cy ry
  constructor
  · rw [factor_eval,H,span_mul_unit (ordinary_unit_of_zero rz),span_shift]
    exact A.1
  · rw [factor_eval,H,span_mul_unit (ordinary_unit_of_zero rz),span_shift]
    exact A.2

private theorem f_derivative_residue {z : O} (rz : reduce43 z=0) :
    reduce43 ((curvePolynomial O).derivative.eval z)=(5040:ZMod 43) := by
  unfold curvePolynomial
  simp only [derivative_mul,derivative_sub,derivative_ofNat,derivative_X,
    derivative_pow,zero_mul,mul_zero,zero_add,sub_zero,add_zero,one_mul,mul_one,
    eval_mul,eval_add,eval_sub,eval_pow,eval_X,eval_ofNat,map_mul,map_add,map_sub,
    map_pow,map_ofNat,rz]
  norm_num

/-- The branch parameter is the ordinate. Pulling back X-z gives both
linear factors, with a square when the two parameters coincide. -/
theorem BranchChart.abscissa_factors (W : BranchChart) {z w : O}
    (cw : w^2=(curvePolynomial O).eval z) (rz : reduce43 z=0) :
    ∃ U : Seriesˣ, W.x-Cₛ z=(U:Series)*((T-Cₛ w)*(T-Cₛ (-w))) := by
  obtain ⟨q,hq,eq⟩ := series_divided_difference W.x z (curvePolynomial O)
  rw [W.equation,←cw,map_pow] at eq
  have derivativeQ : q.eval z=(curvePolynomial O).derivative.eval z := by
    have H := congrArg (fun p : O[X] => p.derivative.eval z) hq
    simpa only [derivative_sub,derivative_C,derivative_X,sub_zero,derivative_mul,
      zero_add,one_mul,eval_add,eval_sub,eval_mul,eval_X,eval_C,sub_self,zero_mul,add_zero]
      using H.symm
  have Q : IsUnit (aeval W.x q) := by
    apply series_unit
    let A : Series →ₐ[O] O := { PowerSeries.constantCoeff with
      commutes' := fun a => PowerSeries.constantCoeff_C a }
    have E := (Polynomial.aeval_algHom_apply A W.x q).symm
    change (aeval W.x q).constantCoeff=q.eval W.x.constantCoeff at E
    rw [E,W.center]
    have same : reduce43 (q.eval 0)=reduce43 (q.eval z) := by
      rw [←Polynomial.eval₂_at_apply,←Polynomial.eval₂_at_apply]
      simp only [Polynomial.eval₂_eq_eval_map,map_zero,rz]
    rw [same,derivativeQ,f_derivative_residue rz]
    decide +kernel
  have factor : T^2-Cₛ w^2=(T-Cₛ w)*(T+Cₛ w) := by ring
  obtain ⟨u,hu⟩ := Q
  refine ⟨u⁻¹,?_⟩
  have E : (W.x-Cₛ z)*(u:Series)=(T-Cₛ w)*(T-Cₛ (-w)) := by
    rw [hu,←eq,map_neg,sub_neg_eq_add,←factor]
  apply (u.isUnit.mul_left_inj).mp
  rw [E,mul_right_comm,Units.inv_mul,one_mul]

/-- At the branch point use the ordinate T as the parameter. The divided
difference of the curve polynomial is a unit on that disk. -/
theorem branch_mumford_factor (W : BranchChart) {x z w : O} (v : O[X])
    (hz : v.eval z=w) (cw : w^2=(curvePolynomial O).eval z)
    (rx : reduce43 x=1) (rz : reduce43 z=0) :
    (Ideal.span {aeval W.x ((X-C x)*(X-C z)),T-aeval W.x v}:Ideal Series)=
      Ideal.span {T-Cₛ w} := by
  obtain ⟨U,hu⟩ := W.abscissa_factors cw rz
  obtain ⟨d,_,hd⟩ := series_divided_difference W.x z v
  rw [hz] at hd
  have div : T-Cₛ w ∣ W.x-Cₛ z := by
    refine ⟨(U:Series)*(T-Cₛ (-w)),?_⟩
    rw [hu]
    ring
  have U : IsUnit (W.x-Cₛ x) := by
    apply series_unit
    simp [W.center,rx]
  have shift : T-aeval W.x v=T-Cₛ w+(W.x-Cₛ z)*(-aeval W.x d) := by
    linear_combination -hd
  rw [factor_eval,mul_comm (W.x-Cₛ x),shift,span_mul_unit U,span_shift]
  rw [←Set.singleton_union,Ideal.span_union,sup_eq_right]
  exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton.mpr div))

#print axioms ordinary_mumford_factors
#print axioms branch_mumford_factor
#print axioms BranchChart.abscissa_factors

theorem ExactAnchor43.ordinary_numerator_factor (A : ExactAnchor43) :
    (Ideal.span {aeval (1+T) (A.numerator.u.map Cantor.integral),
      A.ordinary.Y-aeval (1+T) (A.numerator.v.map Cantor.integral)}:Ideal Series)=
      Ideal.span {T-Cₛ (A.x-1)} ∧
    (Ideal.span {aeval (1+T) (A.numerator.u.map Cantor.integral),
      -A.ordinary.Y-aeval (1+T) (A.numerator.v.map Cantor.integral)}:Ideal Series)=⊤ := by
  rw [A.split]
  apply ordinary_mumford_factors A.ordinary _
    A.ordinary_v A.ordinary_curve
  · rw [←residue_compatible,A.ordinary_y_residue]
    decide +kernel
  · rw [←residue_compatible,A.branch_x_residue]
    decide +kernel

theorem ExactAnchor43.branch_numerator_factor (A : ExactAnchor43) :
    (Ideal.span {aeval A.branch.x (A.numerator.u.map Cantor.integral),
      T-aeval A.branch.x (A.numerator.v.map Cantor.integral)}:Ideal Series)=
      Ideal.span {T-Cₛ A.w} := by
  rw [A.split]
  apply branch_mumford_factor A.branch _ A.branch_v A.branch_curve
  · rw [←residue_compatible,A.ordinary_x_residue]
    decide +kernel
  · rw [←residue_compatible,A.branch_x_residue]
    decide +kernel

theorem ordinary_denominator_factor (P : OrdinaryChart) :
    (Ideal.span {aeval (1+T) (((X:O[X])-C 1)*X),P.Y-aeval (1+T) (C 3*X:O[X])}:Ideal Series)=
      Ideal.span {T} ∧
    (Ideal.span {aeval (1+T) (((X:O[X])-C 1)*X),-P.Y-aeval (1+T) (C 3*X:O[X])}:Ideal Series)=⊤ := by
  have E := ordinary_mumford_factors P (x:=(1:O)) (y:=3) (z:=0) (C 3*X)
    (by simp) (by rw [eval_curvePolynomial]; norm_num) (map_ofNat _ _) (map_zero _)
  simpa only [map_zero,sub_zero,sub_self] using E

theorem branch_denominator_factor (W : BranchChart) :
    (Ideal.span {aeval W.x (((X:O[X])-C 1)*X),T-aeval W.x (C 3*X:O[X])}:Ideal Series)=Ideal.span {T} := by
  have E := branch_mumford_factor W (x:=(1:O)) (z:=0) (w:=0) (C 3*X)
    (by simp) (by rw [eval_curvePolynomial]; norm_num) (map_one _) (map_zero _)
  simpa only [map_zero,sub_zero] using E

/-- This particular support polynomial works for the principal function in
the period identity involving the constructed exact anchor. -/
theorem ExactAnchor43.principal_support (A : ExactAnchor43)
    {x y : ℚ} (h : y^2=(curvePolynomial ℚ).eval x) (yn : y≠0)
    {m k : ℤ} {f : FunctionFieldˣ}
    (rel : A.ideal^k*toPrincipalIdeal Affine FunctionField f=(diskIdeal h yn)^m) :
    ∃ z : Affine, (f:FunctionField)=algebraMap Affine FunctionField z /
      algebraMap Affine FunctionField ((base (anchorSupport A.numerator.exact.u
        Cantor.translatedSeed.u x))^(k.toNat+(-k).toNat+(m.toNat+(-m).toNat))) := by
  exact ordinary_principal_denominator A.numerator.exact.monic Cantor.translatedSeed.monic
    (Cantor.chart_value A.numerator.exact) (Cantor.chart_value Cantor.translatedSeed)
    (Ideal.subset_span (by simp [Cantor.mumford]))
    (Ideal.subset_span (by simp [Cantor.mumford])) h yn center_curve rel

#print axioms ExactAnchor43.ordinary_numerator_factor
#print axioms ExactAnchor43.branch_numerator_factor
#print axioms ExactAnchor43.principal_support

end
end MagicSquares.Witness.EdgeSieve.Edge01Abel
