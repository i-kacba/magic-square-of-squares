import MagicSquareResearch.Edge01AbelCantorGeometry

/-! The exact affine divisor-class group in the monic model used in the descent. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01SelmerRank

open Edge01Abel Edge01SquareDisk Polynomial
noncomputable section

private abbrev scale : ℚ := 4620

private theorem scale_ne : scale≠0 := by norm_num

def scaledPolynomial : ℚ[X] ≃+* ℚ[X] where
  toFun p := p.comp (C scale⁻¹*X)
  invFun p := p.comp (C scale*X)
  left_inv p := by
    change (p.comp (C scale⁻¹*X)).comp (C scale*X)=p
    rw [comp_assoc,mul_comp,C_comp,X_comp,←mul_assoc,←map_mul,
      inv_mul_cancel₀ scale_ne,map_one,one_mul,comp_X]
  right_inv p := by
    change (p.comp (C scale*X)).comp (C scale⁻¹*X)=p
    rw [comp_assoc,mul_comp,C_comp,X_comp,←mul_assoc,←map_mul,
      mul_inv_cancel₀ scale_ne,map_one,one_mul,comp_X]
  map_mul' _ _ := mul_comp _ _ _
  map_add' _ _ := add_comp

@[simp] theorem scaled_X : scaledPolynomial X=C scale⁻¹*X := X_comp
@[simp] theorem scaled_C (a : ℚ) : scaledPolynomial (C a)=C a := C_comp

theorem scaled_curve :
    monicModel ℚ = C (scale^4)*scaledPolynomial (curvePolynomial ℚ) := by
  apply Polynomial.funext
  intro t
  change (monicModel ℚ).eval t=(C (scale^4)*(curvePolynomial ℚ).comp (C scale⁻¹*X)).eval t
  simp only [eval_mul,eval_C,eval_comp,eval_X]
  have H := scaled_model (scale⁻¹*t)
  change (monicModel ℚ).eval (scale*(scale⁻¹*t))=scale^4*(curvePolynomial ℚ).eval (scale⁻¹*t) at H
  rwa [←mul_assoc,mul_inv_cancel₀ scale_ne,one_mul] at H

abbrev MonicAffine := QuadraticAlgebra ℚ[X] (monicModel ℚ) 0

instance : IsDomain MonicAffine := coordinate_domain (by rw [monicModel_degree]; decide)

private abbrev ordinateScale : ℚ := (scale^2)⁻¹

private theorem ordinate_scale_ne : ordinateScale≠0 := inv_ne_zero (pow_ne_zero _ scale_ne)

def affineMonicEquiv : Affine ≃+* MonicAffine where
  toFun a := ⟨scaledPolynomial a.re,C ordinateScale*scaledPolynomial a.im⟩
  invFun a := ⟨scaledPolynomial.symm a.re,scaledPolynomial.symm (C (scale^2)*a.im)⟩
  left_inv a := by
    apply QuadraticAlgebra.ext
    · exact scaledPolynomial.symm_apply_apply _
    · change scaledPolynomial.symm (C (scale^2)*(C ordinateScale*scaledPolynomial a.im))=a.im
      rw [←mul_assoc,←map_mul,mul_inv_cancel₀ (pow_ne_zero _ scale_ne),map_one,one_mul,
        scaledPolynomial.symm_apply_apply]
  right_inv a := by
    apply QuadraticAlgebra.ext
    · exact scaledPolynomial.apply_symm_apply _
    · change C ordinateScale*scaledPolynomial (scaledPolynomial.symm (C (scale^2)*a.im))=a.im
      rw [scaledPolynomial.apply_symm_apply,←mul_assoc,←map_mul,inv_mul_cancel₀ (pow_ne_zero _ scale_ne),
        map_one,one_mul]
  map_add' a b := by
    apply QuadraticAlgebra.ext
    · exact map_add _ _ _
    · change C ordinateScale*scaledPolynomial (a.im+b.im)=
        C ordinateScale*scaledPolynomial a.im+C ordinateScale*scaledPolynomial b.im
      rw [map_add,mul_add]
  map_mul' a b := by
    have H : monicModel ℚ*(C ordinateScale)^2=scaledPolynomial (curvePolynomial ℚ) := by
      conv_lhs => rw [scaled_curve]
      rw [←map_pow,mul_right_comm,←map_mul]
      have E : scale^4*ordinateScale^2=1 := by
        change scale^4*((scale^2)⁻¹)^2=1
        rw [inv_pow,←pow_mul]
        exact mul_inv_cancel₀ (pow_ne_zero _ scale_ne)
      rw [E,map_one,one_mul]
    apply QuadraticAlgebra.ext
    · simp only [QuadraticAlgebra.re_mul,map_add,map_mul]
      change _ = scaledPolynomial a.re*scaledPolynomial b.re+
        monicModel ℚ*(C ordinateScale*scaledPolynomial a.im)*(C ordinateScale*scaledPolynomial b.im)
      linear_combination -(scaledPolynomial a.im*scaledPolynomial b.im)*H
    · simp only [QuadraticAlgebra.im_mul,map_mul,map_add,zero_mul,add_zero]
      ring

def divisorClassMonicEquiv : DivisorClass ≃+ Additive (ClassGroup MonicAffine) :=
  (ClassGroup.mulEquiv affineMonicEquiv).toAdditive

abbrev monicBase : ℚ[X] →+* MonicAffine := algebraMap ℚ[X] MonicAffine
abbrev monicOrdinate : MonicAffine := QuadraticAlgebra.omega

theorem affineMonicEquiv_base (p : ℚ[X]) :
    affineMonicEquiv (base p)=monicBase (scaledPolynomial p) := by
  apply QuadraticAlgebra.ext
  · rfl
  · change C ordinateScale*scaledPolynomial 0=0
    rw [map_zero,mul_zero]

theorem affineMonicEquiv_Y :
    affineMonicEquiv ordinate=monicBase (C ordinateScale)*monicOrdinate := by
  apply QuadraticAlgebra.ext <;>
    simp [affineMonicEquiv,ordinate,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]

private theorem span_associated {R : Type*} [CommRing R] [IsDomain R] (a b : R) (u v : Rˣ) :
    (Ideal.span {a*↑u,b*↑v}:Ideal R)=Ideal.span {a,b} := by
  rw [←Set.singleton_union,←Set.singleton_union,Ideal.span_union,Ideal.span_union]
  have A : Ideal.span {a*↑u}=Ideal.span {a} := by
    apply Ideal.span_singleton_eq_span_singleton.mpr
    exact ⟨u⁻¹,by rw [mul_assoc,Units.mul_inv,mul_one]⟩
  have B : Ideal.span {b*↑v}=Ideal.span {b} := by
    apply Ideal.span_singleton_eq_span_singleton.mpr
    exact ⟨v⁻¹,by rw [mul_assoc,Units.mul_inv,mul_one]⟩
  rw [A,B]

def monicPointIdeal (z w : ℚ) : Ideal MonicAffine :=
  Ideal.span {monicBase (X-C z),monicOrdinate-monicBase (C w)}

theorem affineMonicEquiv_point (x y : ℚ) :
    (pointIdeal x y).map affineMonicEquiv.toRingHom=monicPointIdeal (scale*x) (scale^2*y) := by
  rw [pointIdeal,Ideal.map_span,Set.image_pair]
  change Ideal.span {affineMonicEquiv (base (X-C x)),affineMonicEquiv (ordinate-base (C y))}=_
  have Xeq : affineMonicEquiv (base (X-C x))=monicBase (X-C (scale*x))*monicBase (C scale⁻¹) := by
    rw [affineMonicEquiv_base,map_sub,scaled_X,scaled_C,←map_mul,mul_comm (X-C _),mul_sub,←map_mul]
    rw [←mul_assoc,inv_mul_cancel₀ scale_ne,one_mul]
  have Yeq : affineMonicEquiv (ordinate-base (C y))=
      (monicOrdinate-monicBase (C (scale^2*y)))*monicBase (C ordinateScale) := by
    rw [map_sub,affineMonicEquiv_Y,affineMonicEquiv_base,scaled_C,sub_mul,←map_mul,←map_mul]
    have E : scale^2*y*ordinateScale=y := by
      change scale^2*y*(scale^2)⁻¹=y
      rw [mul_right_comm,mul_inv_cancel₀ (pow_ne_zero _ scale_ne),one_mul]
    rw [E,mul_comm (monicBase (C ordinateScale))]
  rw [Xeq,Yeq,monicPointIdeal]
  let u := Units.map (monicBase.comp C).toMonoidHom (Units.mk0 (scale⁻¹) (inv_ne_zero scale_ne))
  let v := Units.map (monicBase.comp C).toMonoidHom (Units.mk0 ordinateScale ordinate_scale_ne)
  exact span_associated _ _ u v

#print axioms affineMonicEquiv
#print axioms divisorClassMonicEquiv
#print axioms affineMonicEquiv_point

end
end MagicSquares.Witness.EdgeSieve.Edge01SelmerRank
