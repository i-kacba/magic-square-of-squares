import MagicSquareResearch.MixedAbelSpecializationRelation

/-! The pole degree at infinity is determined by the actual principal ideal
relation via the quadratic norm. -/
namespace MagicSquareCenter.MixedAbelDiskDivisor

open Polynomial MixedCantorLog MixedCantorGeometry MixedAbelRelation MixedAbelSpecialization
noncomputable section

private def sigma : Affine →+* Affine := starRingEnd Affine

private theorem sigma_base (p : ℚ[X]) : sigma (base p)=base p := by
  change star (base p)=base p
  apply QuadraticAlgebra.ext <;> simp [base,QuadraticAlgebra.re_star,QuadraticAlgebra.im_star]

private theorem sigma_Y : sigma Y= -Y := by
  change star Y= -Y
  apply QuadraticAlgebra.ext <;> simp [Y,QuadraticAlgebra.re_star,QuadraticAlgebra.im_star]

private def conjugateProduct : Ideal Affine →* Ideal Affine where
  toFun I := I*I.map sigma
  map_one' := by simp [Ideal.map_top]
  map_mul' I J := by
    change (I*J)*(I*J).map sigma=(I*I.map sigma)*(J*J.map sigma)
    rw [Ideal.map_mul]
    ac_rfl

private theorem conjugate_map (A : Chart) : (mumford A).map sigma=mumford (conjugate A) := by
  simp only [mumford,Ideal.map_span,Set.image_pair,map_sub,sigma_base,sigma_Y,
    conjugate,map_neg,sub_neg_eq_add]
  rw [show -Y-base A.v= -(Y+base A.v) by ring,Ideal.span_pair_neg]

private theorem conjugate_chart (A : Chart) (h : Valid A) :
    conjugateProduct (mumford A)=Ideal.span {base A.u} := by
  change mumford A*(mumford A).map sigma=_
  rw [conjugate_map]
  exact mumford_mul_conjugate h.2.2.2.2

private theorem conjugate_principal (a : Affine) :
    conjugateProduct (Ideal.span {a})=Ideal.span {base (QuadraticAlgebra.norm a)} := by
  change Ideal.span {a}*(Ideal.span {a}).map sigma=_
  rw [Ideal.map_span,Set.image_singleton,Ideal.span_singleton_mul_span_singleton]
  change Ideal.span {a*star a}=_
  rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star]
  rfl

private theorem degree_quad (a b c d : ℚ) : (quad a b c d).u.natDegree=2 := by
  have E : (quad a b c d).u=X^2+C b*X+C a := by
    simp [quad,poly]
    ring
  rw [E]
  compute_degree!

private theorem norm_nonzero {a : Affine} (h : a≠0) : QuadraticAlgebra.norm a≠0 := by
  intro z
  have E := QuadraticAlgebra.algebraMap_norm_eq_mul_star a
  rw [z,map_zero] at E
  exact h ((mul_eq_zero.mp E.symm).resolve_right (by simpa using h))

private theorem base_eq_associated_degrees {p q : ℚ[X]}
    (pn : p≠0) (qn : q≠0) (E : (Ideal.span {base p} : Ideal Affine)=Ideal.span {base q}) :
    p.natDegree=q.natDegree := by
  have H := (Ideal.span_singleton_eq_span_singleton.mp E).map QuadraticAlgebra.norm
  change Associated (QuadraticAlgebra.norm (algebraMap ℚ[X] Affine p))
    (QuadraticAlgebra.norm (algebraMap ℚ[X] Affine q)) at H
  rw [QuadraticAlgebra.norm_algebraMap,QuadraticAlgebra.norm_algebraMap] at H
  have L := natDegree_le_of_dvd H.dvd (pow_ne_zero 2 qn)
  have R := natDegree_le_of_dvd H.symm.dvd (pow_ne_zero 2 pn)
  rw [natDegree_pow,natDegree_pow] at L R
  omega

/-- For the infinity-disk relation, the norm degree of the numerator minus
that of the denominator is exactly the exponent on the point ideal. -/
theorem norm_degree_of_infinity_relation {x y : ℚ} (h : y^2=x*MixedPairHalf.D x)
    (m n : ℤ) (f : (FractionRing Affine)ˣ)
    (rel : anchor^n*toPrincipalIdeal Affine (FractionRing Affine) f=(diskDivisor h false)^m) :
    ∃ (a b : Affine), a≠0 ∧ b≠0 ∧
      (f : FractionRing Affine)=algebraMap Affine (FractionRing Affine) a /
        algebraMap Affine (FractionRing Affine) b ∧
      ((QuadraticAlgebra.norm a).natDegree:ℤ)-(QuadraticAlgebra.norm b).natDegree=m := by
  obtain ⟨a,b,bn,F,E⟩ := clear_rational_relation h false m n f rel
  have an : a≠0 := by
    intro Z
    rw [Z,map_zero,zero_div] at F
    exact f.ne_zero F
  refine ⟨a,b,an,bn,F,?_⟩
  let U := (pointChart x y).u
  let L := QuadraticAlgebra.norm a * (eleven.u^n.toNat*seed.u^(-n).toNat * U^(-m).toNat)
  let R := QuadraticAlgebra.norm b * (seed.u^n.toNat*eleven.u^(-n).toNat * U^m.toNat)
  have E' : Ideal.span {a} * ((mumford eleven)^n.toNat*(mumford seed)^(-n).toNat *
        (mumford (pointChart x y))^(-m).toNat) =
      Ideal.span {b} * ((mumford seed)^n.toNat*(mumford eleven)^(-n).toNat *
        (mumford (pointChart x y))^m.toNat) := by
    simpa [rationalLeft,rationalRight,rationalCenterIdeal,←Ideal.one_eq_top] using E
  have G := congrArg conjugateProduct E'
  have H : (Ideal.span {base L}:Ideal Affine)=Ideal.span {base R} := by
    simp only [map_mul,map_pow,conjugate_principal,conjugate_chart _ seed_valid,
      conjugate_chart _ eleven_valid,conjugate_chart _ (point_valid h)] at G
    simpa only [Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton,
      ←map_mul,←map_pow,L,R,U] using G
  have un : U≠0 := (point_valid h).1.ne_zero
  have e := eleven_valid.1.ne_zero
  have s := seed_valid.1.ne_zero
  have ln : L≠0 := mul_ne_zero (norm_nonzero an)
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ e) (pow_ne_zero _ s)) (pow_ne_zero _ un))
  have rn : R≠0 := mul_ne_zero (norm_nonzero bn)
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ s) (pow_ne_zero _ e)) (pow_ne_zero _ un))
  have D := base_eq_associated_degrees ln rn H
  have se : seed.u.natDegree=2 := degree_quad _ _ _ _
  have el : eleven.u.natDegree=2 := degree_quad _ _ _ _
  have pt : U.natDegree=1 := natDegree_X_sub_C x
  dsimp only [L,R] at D
  rw [natDegree_mul (norm_nonzero an)
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ e) (pow_ne_zero _ s)) (pow_ne_zero _ un)),
    natDegree_mul (norm_nonzero bn)
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ s) (pow_ne_zero _ e)) (pow_ne_zero _ un)),
    natDegree_mul (mul_ne_zero (pow_ne_zero _ e) (pow_ne_zero _ s)) (pow_ne_zero _ un),
    natDegree_mul (mul_ne_zero (pow_ne_zero _ s) (pow_ne_zero _ e)) (pow_ne_zero _ un),
    natDegree_mul (pow_ne_zero _ e) (pow_ne_zero _ s),
    natDegree_mul (pow_ne_zero _ s) (pow_ne_zero _ e)] at D
  simp only [natDegree_pow,se,el,pt] at D
  omega

#print axioms norm_degree_of_infinity_relation
end
end MagicSquareCenter.MixedAbelDiskDivisor
