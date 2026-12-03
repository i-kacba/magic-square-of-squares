import MagicSquareResearch.MixedAbelDiskDivisorComplete

/-! Regularity at infinity when the moving divisor has both endpoints on
the affine chart. -/
namespace MagicSquareCenter.MixedAbelInactiveCenters

open Polynomial MixedCantorLog MixedCantorGeometry MixedAbelRelation
open MixedAbelSpecialization (rationalLeft rationalRight rationalCenterIdeal clear_rational_relation)
open MixedAbelDiskDivisor
noncomputable section

private def conjugateProduct : Ideal Affine →* Ideal Affine where
  toFun I := I*I.map (starRingEnd Affine)
  map_one' := by simp [Ideal.map_top]
  map_mul' I J := by
    change (I*J)*(I*J).map (starRingEnd Affine)=
      (I*I.map (starRingEnd Affine))*(J*J.map (starRingEnd Affine))
    rw [Ideal.map_mul]
    ac_rfl

private theorem conjugate_chart (A : Chart) (h : Valid A) :
    conjugateProduct (mumford A)=Ideal.span {base A.u} := by
  have B (p : ℚ[X]) : starRingEnd Affine (base p)=base p := by
    change star (base p)=base p
    apply QuadraticAlgebra.ext <;> simp [base,QuadraticAlgebra.re_star,QuadraticAlgebra.im_star]
  have Yneg : starRingEnd Affine Y= -Y := by
    change star Y= -Y
    apply QuadraticAlgebra.ext <;> simp [Y,QuadraticAlgebra.re_star,QuadraticAlgebra.im_star]
  have E : (mumford A).map (starRingEnd Affine)=mumford (conjugate A) := by
    simp only [mumford,Ideal.map_span,Set.image_pair,map_sub,B,Yneg,
      conjugate,map_neg,sub_neg_eq_add]
    rw [show -Y-base A.v= -(Y+base A.v) by ring,Ideal.span_pair_neg]
  change mumford A*(mumford A).map (starRingEnd Affine)=_
  rw [E]
  exact mumford_mul_conjugate h.2.2.2.2

private theorem conjugate_principal (z : Affine) :
    conjugateProduct (Ideal.span {z})=Ideal.span {base z.norm} := by
  change Ideal.span {z}*(Ideal.span {z}).map (starRingEnd Affine)=_
  rw [Ideal.map_span,Set.image_singleton,Ideal.span_singleton_mul_span_singleton]
  change Ideal.span {z*star z}=_
  rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star]
  rfl

theorem affine_norm_nonzero {z : Affine} (h : z≠0) : z.norm≠0 := by
  intro Z
  have E := QuadraticAlgebra.algebraMap_norm_eq_mul_star z
  rw [Z,map_zero] at E
  exact (mul_eq_zero.mp E.symm).elim h (fun H => h (star_eq_zero.mp H))

private theorem degree_quad (a b c d : ℚ) : (quad a b c d).u.natDegree=2 := by
  have E : (quad a b c d).u=X^2+C b*X+C a := by
    simp [quad,poly]
    ring
  rw [E]
  compute_degree!

private theorem eq_degrees {p q : ℚ[X]} (pn : p≠0) (qn : q≠0)
    (E : (Ideal.span {base p} : Ideal Affine)=Ideal.span {base q}) :
    p.natDegree=q.natDegree := by
  have H := (Ideal.span_singleton_eq_span_singleton.mp E).map QuadraticAlgebra.norm
  change Associated (QuadraticAlgebra.norm (algebraMap ℚ[X] Affine p))
    (QuadraticAlgebra.norm (algebraMap ℚ[X] Affine q)) at H
  rw [QuadraticAlgebra.norm_algebraMap,QuadraticAlgebra.norm_algebraMap] at H
  have L := natDegree_le_of_dvd H.dvd (pow_ne_zero 2 qn)
  have R := natDegree_le_of_dvd H.symm.dvd (pow_ne_zero 2 pn)
  rw [natDegree_pow,natDegree_pow] at L R
  omega

/-- Both anchor ideals have degree two, and both point ideals have degree
one. Their norm degrees cancel even for signed exponents. -/
theorem equal_norm_degrees_of_zero_relation {x y : ℚ} (h : y^2=x*MixedPairHalf.D x)
    (m n : ℤ) (f : (FractionRing Affine)ˣ)
    (rel : anchor^n*toPrincipalIdeal Affine (FractionRing Affine) f=(diskDivisor h true)^m) :
    ∃ (a b : Affine), a≠0 ∧ b≠0 ∧
      (f : FractionRing Affine)=algebraMap Affine (FractionRing Affine) a /
        algebraMap Affine (FractionRing Affine) b ∧ a.norm.natDegree=b.norm.natDegree := by
  obtain ⟨a,b,bn,F,E⟩ := clear_rational_relation h true m n f rel
  have an : a≠0 := by
    intro Z
    rw [Z,map_zero,zero_div] at F
    exact f.ne_zero F
  refine ⟨a,b,an,bn,F,?_⟩
  let U := (pointChart x y).u
  let L := a.norm*(eleven.u^n.toNat*seed.u^(-n).toNat * (branch.u^m.toNat*U^(-m).toNat))
  let R := b.norm*(seed.u^n.toNat*eleven.u^(-n).toNat * (U^m.toNat*branch.u^(-m).toNat))
  have G := congrArg conjugateProduct E
  rw [rationalLeft,rationalRight,show rationalCenterIdeal true=mumford branch from rfl] at G
  simp only [map_mul,map_pow,conjugate_principal,conjugate_chart _ seed_valid,
    conjugate_chart _ eleven_valid,conjugate_chart _ branch_valid,
    conjugate_chart _ (point_valid h)] at G
  have H : (Ideal.span {base L}:Ideal Affine)=Ideal.span {base R} := by
    simpa only [Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton,
      ←map_mul,←map_pow,L,R,U] using G
  have un : U≠0 := (point_valid h).1.ne_zero
  have e := eleven_valid.1.ne_zero
  have s := seed_valid.1.ne_zero
  have z := branch_valid.1.ne_zero
  have deg (p q r t w : ℚ[X]) (pn : p≠0) (qn : q≠0) (rn : r≠0)
      (tn : t≠0) (wn : w≠0) (i j k l : ℕ) :
      (p*(q^i*r^j*(t^k*w^l))).natDegree =
        p.natDegree+(i*q.natDegree+j*r.natDegree+(k*t.natDegree+l*w.natDegree)) := by
    have Q := mul_ne_zero (pow_ne_zero i qn) (pow_ne_zero j rn)
    have T := mul_ne_zero (pow_ne_zero k tn) (pow_ne_zero l wn)
    rw [natDegree_mul pn (mul_ne_zero Q T),natDegree_mul Q T,
      natDegree_mul (pow_ne_zero _ qn) (pow_ne_zero _ rn),
      natDegree_mul (pow_ne_zero _ tn) (pow_ne_zero _ wn)]
    simp only [natDegree_pow]
  have ln : L≠0 := mul_ne_zero (affine_norm_nonzero an)
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ e) (pow_ne_zero _ s))
      (mul_ne_zero (pow_ne_zero _ z) (pow_ne_zero _ un)))
  have rn : R≠0 := mul_ne_zero (affine_norm_nonzero bn)
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ s) (pow_ne_zero _ e))
      (mul_ne_zero (pow_ne_zero _ un) (pow_ne_zero _ z)))
  have D := eq_degrees ln rn H
  dsimp only [L,R] at D
  rw [deg _ _ _ _ _ (affine_norm_nonzero an) e s z un,
    deg _ _ _ _ _ (affine_norm_nonzero bn) s e un z] at D
  have se : seed.u.natDegree=2 := degree_quad _ _ _ _
  have el : eleven.u.natDegree=2 := degree_quad _ _ _ _
  have pt : U.natDegree=1 := natDegree_X_sub_C x
  have ce : branch.u.natDegree=1 := natDegree_X
  rw [se,el,pt,ce] at D
  omega

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The actual infinity restriction is a ratio with both center values
nonzero when the moving point lies on the zero disk. -/
theorem inactive_infinity_center (S : InfinityChart)
    {x y : ℚ} (h : y^2=x*MixedPairHalf.D x) (m n : ℤ) (f : (FractionRing Affine)ˣ)
    (rel : anchor^n*toPrincipalIdeal Affine (FractionRing Affine) f=(diskDivisor h true)^m) :
    ∃ A B : Disk, atCenter A≠0 ∧ atCenter B≠0 ∧
      infinityFunction S f=frac A/frac B := by
  obtain ⟨a,b,an,bn,E,deg⟩ := equal_norm_degrees_of_zero_relation h m n f rel
  obtain ⟨A,Az,H⟩ := affine_pole_form S a an
  obtain ⟨B,Bz,I⟩ := affine_pole_form S b bn
  refine ⟨A,B,Az,Bz,?_⟩
  rw [E,map_div₀,infinityFunction_apply,infinityFunction_apply,H,I,deg,
    div_div_div_cancel_right₀ (pow_ne_zero _ poleParameter_ne_zero)]

#print axioms equal_norm_degrees_of_zero_relation
#print axioms inactive_infinity_center

end
end MagicSquareCenter.MixedAbelInactiveCenters

