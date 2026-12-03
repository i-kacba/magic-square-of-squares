import MagicSquareResearch.Edge01AbelPoint

/-! Local forms and the ideal of the actual point on the ordinary sheet. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel

open Edge01SquareDisk Polynomial
open scoped PowerSeries
noncomputable section

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local notation "O" => ℤ_[43]
local notation "K" => ℚ_[43]
abbrev Series := O⟦X⟧
local notation "T" => (PowerSeries.X : Series)

structure OrdinaryChart where
  Y : Series
  A : Series
  B : Series
  ordinate_center : Y.constantCoeff=3
  equation : Y^2=Polynomial.aeval (1+T) (curvePolynomial O)
  first_form : A*(2*Y)=1
  second_form : B=(1+T)*A
  common_const : A.constantCoeff=B.constantCoeff
  unit_const : IsUnit A.constantCoeff

theorem ordinary_chart : Nonempty OrdinaryChart := by
  have U : IsUnit (2*(3:O)) := by
    apply unit_of_residue
    rw [map_mul,map_ofNat,map_ofNat]
    decide +kernel
  obtain ⟨Y,A,B,cent,curve,first,second,same,unit⟩ :=
    ordinary_forms (3:O) (by ring) U
  exact ⟨⟨Y,A,B,cent,curve,first,second,same,unit⟩⟩

theorem chart_first_residue (C : OrdinaryChart) :
    reduce43 C.A.constantCoeff=1/6 ∧ reduce43 C.B.constantCoeff=1/6 := by
  have H := congrArg (reduce43.comp PowerSeries.constantCoeff) C.first_form
  simp only [map_mul,map_ofNat,map_one,RingHom.comp_apply,C.ordinate_center] at H
  have H' : reduce43 C.A.constantCoeff*6=1 := by linear_combination H
  have E := (eq_div_iff (by decide : (6:ZMod 43)≠0)).mpr H'
  exact ⟨E,C.common_const ▸ E⟩

/-- After coordinate sign, the rational point belongs to the single disk
centered at (1,3). Its abscissa and the defining norm condition are untouched. -/
theorem point_positive_sheet {n d : ℤ} {y : ℚ}
    (hd : (d : ZMod 43) ≠ 0) (hx : (n : ZMod 43)^2=(d : ZMod 43)^2)
    (hy : y^2=EdgeGenusTwo.quintic (EdgeGenusTwo.models 0) (((n:ℚ)/(d:ℚ))^2)) :
    ∃ (w : ℚ) (x v : O),
      (w=y ∨ w= -y) ∧ w≠0 ∧
      w^2=(curvePolynomial ℚ).eval (((n:ℚ)/(d:ℚ))^2) ∧
      (x:K)=(((n:K)/(d:K))^2) ∧ (v:K)=(w:K) ∧
      v^2=(curvePolynomial O).eval x ∧ reduce43 x=1 ∧ reduce43 v=3 ∧
      ((x-1:O):K)=parameter n d := by
  obtain ⟨x,v,s,hxK,hyK,curve,rx,hs,rv,_,q⟩ := integral_point hd hx hy
  have Yeq := hy
  rw [quotient_polynomial] at Yeq
  have yn : y≠0 := by
    intro hy
    have H : (v:K)=0 := by rw [hyK,hy,Rat.cast_zero]
    have ve : v=0 := Subtype.ext H
    have nz : (3:ZMod 43)≠0 := by decide
    rcases hs with rfl|rfl
    · exact nz (by simpa only [ve,map_zero,Int.cast_ofNat] using rv.symm)
    · exact (neg_ne_zero.mpr nz) (by simpa only [ve,map_zero,Int.cast_neg,Int.cast_ofNat] using rv.symm)
  rcases hs with rfl|rfl
  · exact ⟨y,x,v,Or.inl rfl,yn,Yeq,hxK,hyK,curve,rx,by simpa using rv,q⟩
  · refine ⟨-y,x,-v,Or.inr rfl,neg_ne_zero.mpr yn,?_,hxK,?_,?_,rx,?_,q⟩
    · simpa only [neg_sq] using Yeq
    · simpa only [PadicInt.coe_neg,Rat.cast_neg,neg_inj] using hyK
    · simpa only [neg_sq] using curve
    · simpa only [map_neg,rv,Int.cast_neg,Int.cast_ofNat,neg_neg]

private theorem span_pair_left {R : Type*} [CommRing R] {a b : R} (h : a∣b) :
    (Ideal.span {a,b}:Ideal R)=Ideal.span {a} := by
  rw [←Set.singleton_union,Ideal.span_union,sup_eq_left]
  exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton.mpr h))

set_option maxHeartbeats 650000 in
/-- The extension of the two literal point generators to the formal ordinary
chart has exactly the usual monic parameter factor. The opposite sheet has
a unit generator. These equalities hold in the integral series ring. -/
theorem ordinary_point_factors (C : OrdinaryChart) {x v : O}
    (curve : v^2=(curvePolynomial O).eval x) (rv : reduce43 v=3) :
    (Ideal.span {1+T-PowerSeries.C x,C.Y-PowerSeries.C v}:Ideal Series)=
        Ideal.span {T-PowerSeries.C (x-1)} ∧
    (Ideal.span {1+T-PowerSeries.C x,-C.Y-PowerSeries.C v}:Ideal Series)=⊤ := by
  have sumUnit : IsUnit (C.Y+PowerSeries.C v) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    apply unit_of_residue
    rw [map_add,PowerSeries.constantCoeff_C,C.ordinate_center,map_add,map_ofNat,rv]
    decide +kernel
  obtain ⟨D,hD⟩ := (X_sub_C_dvd_sub_C_eval :
    X-Polynomial.C x ∣ curvePolynomial O-Polynomial.C ((curvePolynomial O).eval x))
  have eq : (C.Y-PowerSeries.C v)*(C.Y+PowerSeries.C v)=
      (1+T-PowerSeries.C x)*Polynomial.aeval (1+T) D := by
    have H := congrArg (Polynomial.aeval (1+T)) hD
    simp only [map_sub,map_mul,aeval_C,aeval_X,←C.equation,←curve,
      show ∀ a : O, algebraMap O Series a=PowerSeries.C a from fun _ => rfl,map_pow] at H
    linear_combination H
  have dv : 1+T-PowerSeries.C x ∣ C.Y-PowerSeries.C v := by
    obtain ⟨u,hu⟩ := sumUnit
    refine ⟨Polynomial.aeval (1+T) D*(↑u⁻¹:Series),?_⟩
    rw [←mul_assoc,←eq,←hu,mul_assoc,Units.mul_inv,mul_one]
  have factor : 1+T-PowerSeries.C x=T-PowerSeries.C (x-1) := by
    rw [map_sub,map_one]
    ring
  refine ⟨(span_pair_left dv).trans (by rw [factor]),?_⟩
  have unit : IsUnit (-C.Y-PowerSeries.C v) := by
    rw [show -C.Y-PowerSeries.C v=-(C.Y+PowerSeries.C v) by ring]
    exact sumUnit.neg
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) unit

#print axioms ordinary_chart
#print axioms chart_first_residue
#print axioms point_positive_sheet
#print axioms ordinary_point_factors

end
end MagicSquares.Witness.EdgeSieve.Edge01Abel

