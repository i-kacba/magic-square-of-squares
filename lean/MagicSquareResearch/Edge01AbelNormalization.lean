import MagicSquareResearch.Edge01AbelBalancedIdeals

/-! A single normalization of the principal function before it is restricted to either annulus. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel.Fibre

open Polynomial Edge01SquareDisk
open scoped nonZeroDivisors
noncomputable section

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local notation "O" => ℤ_[43]
local notation "K" => ℚ_[43]
abbrev GenericField := FractionRing Generic
local notation "j" => algebraMap Integral Generic
local notation "i" => algebraMap Generic GenericField

def toGenericFunction : FunctionField →+* GenericField :=
  IsFractionRing.lift (g:=(algebraMap Generic GenericField).comp rationalToGeneric)
    ((IsFractionRing.injective Generic GenericField).comp rationalToGeneric_injective)

theorem toGenericFunction_apply (z : Affine) :
    toGenericFunction (algebraMap Affine FunctionField z)=i (rationalToGeneric z) := by
  rw [toGenericFunction,IsFractionRing.lift_algebraMap]
  rfl

private theorem integral_point {x y : ℚ} {r s : O}
    (h : y^2=(curvePolynomial ℚ).eval x) (rx : (r:K)=(x:K)) (sy : (s:K)=(y:K)) :
    s^2=(curvePolynomial O).eval r := by
  apply Subtype.ext
  change inc (s^2)=inc ((curvePolynomial O).eval r)
  have e := congrArg (Rat.castHom K) h
  rw [map_pow,←eval₂_at_apply,eval₂_eq_eval_map,Cantor.map_curve] at e
  rw [map_pow,←eval₂_at_apply,eval₂_eq_eval_map,Cantor.map_curve]
  change (s:K)^2=(curvePolynomial K).eval (r:K)
  change (y:K)^2=(curvePolynomial K).eval (x:K) at e
  rwa [rx,sy]

private theorem integral_center : (3:O)^2=(curvePolynomial O).eval 1 := by
  rw [eval_curvePolynomial]
  norm_num

private theorem associated_normalization {a b : Integral} (hb : reduction b≠0)
    (assoc : Associated (reduction a) (reduction b)) :
    ∃ (c : Oˣ) (d : Integral),
      a-base (C (c:O))*b=prime*d ∧ reduction (base (C (c:O))*b)≠0 := by
  obtain ⟨u,hu⟩ := assoc.symm
  obtain ⟨k,kn,e⟩ := special_unit_constant u.isUnit
  obtain ⟨q,hq⟩ := ZMod.ringHom_surjective reduce43 k
  obtain ⟨c,hc⟩ := unit_of_residue (show reduce43 q≠0 by rwa [hq])
  have redC : reduction (base (C (c:O)))=(u:Special) := by
    change coefficientMap reduce43 (base (C (c:O)))=_
    rw [map_base,map_C,hc,hq,←e]
  have zero : reduction (a-base (C (c:O))*b)=0 := by
    rw [map_sub,map_mul,redC,mul_comm,hu,sub_self]
  have H : a-base (C (c:O))*b∈Ideal.span {prime} := by
    rw [←reduction_kernel,RingHom.mem_ker,zero]
  obtain ⟨d,hd⟩ := Ideal.mem_span_singleton.mp H
  refine ⟨c,d,hd,?_⟩
  rw [map_mul,redC]
  exact mul_ne_zero u.ne_zero hb

/-- The actual function specializes to a constant on the entire special
fiber. Subtracting one lift of that constant makes its numerator visibly
divisible by 43 in the integral affine ring. -/
theorem common_normalization (A : ExactAnchor43)
    {x y : ℚ} (h : y^2=(curvePolynomial ℚ).eval x) (yn : y≠0)
    {r s : O} (rx : (r:K)=(x:K)) (sy : (s:K)=(y:K))
    (rr : reduce43 r=1) (rs : reduce43 s=3) {m k : ℤ} {f : FunctionFieldˣ}
    (rel : A.ideal^k*toPrincipalIdeal Affine FunctionField f=(diskIdeal h yn)^m) :
    ∃ (c : Kˣ) (a b d : Integral), reduction b≠0 ∧ a-b=prime*d ∧
      toGenericFunction (f:FunctionField)=i (scalar (c:K))*(i (j a)/i (j b)) := by
  obtain ⟨z,repr⟩ := A.principal_support h yn rel
  let den := A.denominator x m k
  change (f:FunctionField)=algebraMap Affine FunctionField z/algebraMap Affine FunctionField den at repr
  have zn : z≠0 := by intro e; rw [e,map_zero,zero_div] at repr; exact f.ne_zero repr
  have dn : den≠0 := by intro e; rw [e,map_zero,div_zero] at repr; exact f.ne_zero repr
  obtain ⟨α,a,ha,Aeq⟩ := normalize_element (by
    simpa only [map_zero] using rationalToGeneric_injective.ne zn)
  obtain ⟨β,b,hb,Beq⟩ := normalize_element (by
    simpa only [map_zero] using rationalToGeneric_injective.ne dn)
  let N := cantorLift A.numerator
  let D := cantorLift Cantor.integralTranslated
  let P := pointLift r s (integral_point h rx sy)
  let C₀ := pointLift 1 3 integral_center
  have gN : N.ideal.map j=(Cantor.mumford A.numerator.exact).map rationalToGeneric :=
    cantorLift_generic A.numerator
  have gD : D.ideal.map j=(Cantor.mumford Cantor.translatedSeed).map rationalToGeneric := by
    rw [←Cantor.integralTranslated_eq]
    exact cantorLift_generic Cantor.integralTranslated
  have gP : P.ideal.map j=(pointIdeal x y).map rationalToGeneric := pointLift_generic rx sy
  have gC : C₀.ideal.map j=(pointIdeal 1 3).map rationalToGeneric := by
    apply pointLift_generic
    · norm_num
    · change inc (3:O)=(Rat.castHom K) (3:ℚ)
      rw [map_ofNat,map_ofNat]
  have dN : N.ideal.map reduction=D.ideal.map reduction := anchor_same_reduction A
  have pC : P.ideal.map reduction=C₀.ideal.map reduction :=
    pointLift_reduce (rr.trans (map_one _).symm) (rs.trans (map_ofNat _ _).symm)
  let I := ((N.pow k.toNat).mul (D.pow (-k).toNat)).mul
    ((C₀.pow m.toNat).mul (P.pow (-m).toNat))
  let J := ((D.pow k.toNat).mul (N.pow (-k).toNat)).mul
    ((P.pow m.toNat).mul (C₀.pow (-m).toNat))
  have bal : I.ideal.map reduction=J.ideal.map reduction := by
    simp only [I,J,PrimitiveIdeal.mul,PrimitiveIdeal.pow,Ideal.map_mul,Ideal.map_pow,dN,pC]
  have E := clear_principal_relation (Cantor.chart_value A.numerator.exact)
    (Cantor.chart_value Cantor.translatedSeed) (ordinaryIdeal_value h yn)
    (ordinaryIdeal_value center_curve (by norm_num)) rel dn repr
  have E' := congrArg (Ideal.map rationalToGeneric) E
  simp only [Ideal.map_mul,Ideal.map_pow,Ideal.map_span,Set.image_singleton] at E'
  rw [Aeq,Beq,Ideal.span_singleton_mul_left_unit (α.isUnit.map scalar),
    Ideal.span_singleton_mul_left_unit (β.isUnit.map scalar)] at E'
  have generic : (Ideal.span {a}*I.ideal).map j=(Ideal.span {b}*J.ideal).map j := by
    simpa only [I,J,PrimitiveIdeal.mul,PrimitiveIdeal.pow,Ideal.map_mul,Ideal.map_pow,
      Ideal.map_span,Set.image_singleton,gN,gD,gP,gC] using E'
  have assoc := MagicSquareCenter.MixedAbelSpecialization.associated_reduction_of_relation (G:=Generic) reduction prime_ne_zero
    reduction_kernel I.product J.product I.nonzero J.nonzero ha hb bal generic
  obtain ⟨c,d,small,red⟩ := associated_normalization hb assoc
  let v : Kˣ := Units.map inc.toMonoidHom c
  refine ⟨α/β*v,a,base (C (c:O))*b,d,red,small,?_⟩
  let φ := (algebraMap Generic GenericField).comp scalar
  have C' : i (j (base (C (c:O))*b))=φ (v:K)*i (j b) := by
    rw [map_mul,map_mul]
    change i (coefficientMap inc (base (C (c:O))))*i (j b)=_
    rw [map_base,map_C]
    rfl
  have vn : φ (v:K)≠0 := (v.isUnit.map φ).ne_zero
  have ratio : φ (v:K)*(i (j a)/(φ (v:K)*i (j b)))=i (j a)/i (j b) := by
    by_cases hz : i (j b)=0
    · simp [hz]
    · field_simp [vn,hz]
  rw [repr,map_div₀,toGenericFunction_apply,toGenericFunction_apply,Aeq,Beq,map_mul,map_mul,
    mul_div_mul_comm,C']
  change φ (α:K)/φ (β:K)*(i (j a)/i (j b)) =
    φ (↑(α/β*v):K)*(i (j a)/(φ (v:K)*i (j b)))
  rw [Units.val_mul,Units.val_div_eq_div_val,map_mul,map_div₀,mul_assoc,ratio]

#print axioms common_normalization

end
end MagicSquares.Witness.EdgeSieve.Edge01Abel.Fibre
