import MagicSquareResearch.Edge01AbelDiskRelation

/-! The exact principal relation on the two finite disks has zero pole degree at infinity. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel

open Polynomial Cantor Edge01SquareDisk
open scoped nonZeroDivisors
noncomputable section

private def involution : Affine →+* Affine := starRingEnd Affine

private theorem involution_base (p : ℚ[X]) : involution (base p)=base p := by
  change star (base p)=base p
  apply QuadraticAlgebra.ext <;> simp [base,QuadraticAlgebra.re_star,QuadraticAlgebra.im_star]

private theorem involution_Y : involution ordinate= -ordinate := by
  change star ordinate= -ordinate
  apply QuadraticAlgebra.ext <;> simp [ordinate,QuadraticAlgebra.re_star,QuadraticAlgebra.im_star]

private def conjugateProduct : Ideal Affine →* Ideal Affine where
  toFun I := I*I.map involution
  map_one' := by simp [Ideal.map_top]
  map_mul' I J := by
    change (I*J)*(I*J).map involution=(I*I.map involution)*(J*J.map involution)
    rw [Ideal.map_mul]
    ac_rfl

private theorem chart_norm (A : Chart) :
    conjugateProduct (mumford A)=Ideal.span {base A.u} := by
  have E : (mumford A).map involution=mumford (conjugate A) := by
    simp only [mumford,Ideal.map_span,Set.image_pair,map_sub,involution_base,involution_Y,
      conjugate,map_neg,sub_neg_eq_add]
    rw [show -ordinate-base A.v= -(ordinate+base A.v) by ring,Ideal.span_pair_neg]
  change mumford A*(mumford A).map involution=_
  rw [E]
  exact mumford_mul_conjugate A.valid

private theorem principal_norm (a : Affine) :
    conjugateProduct (Ideal.span {a})=Ideal.span {base (QuadraticAlgebra.norm a)} := by
  change Ideal.span {a}*(Ideal.span {a}).map involution=_
  rw [Ideal.map_span,Set.image_singleton,Ideal.span_singleton_mul_span_singleton]
  change Ideal.span {a*star a}=_
  rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star]
  rfl

private def pointChart {x y : ℚ} (h : y^2=curve.eval x) : Chart :=
  ⟨X-C x,C y,monic_X_sub_C x,dvd_iff_isRoot.mpr (by
    simp only [IsRoot,eval_sub,eval_pow,eval_C,h,sub_self])⟩

private theorem norm_nonzero {a : Affine} (h : a≠0) : QuadraticAlgebra.norm a≠0 := by
  intro z
  have E := QuadraticAlgebra.algebraMap_norm_eq_mul_star a
  rw [z,map_zero] at E
  exact h ((mul_eq_zero.mp E.symm).resolve_right (by simpa using h))

private theorem ideal_abscissa_degree {p q : ℚ[X]} (pn : p≠0) (qn : q≠0)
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

private theorem exact_degree (A : ExactAnchor43) : A.numerator.exact.u.natDegree=2 := by
  have E := congrArg natDegree A.split
  rw [natDegree_map_of_leadingCoeff_ne_zero integral (by
    rw [A.numerator.monic.leadingCoeff,map_one]; exact one_ne_zero),
    (monic_X_sub_C _).natDegree_mul (monic_X_sub_C _),natDegree_X_sub_C,natDegree_X_sub_C] at E
  change (A.numerator.u.map rational).natDegree=2
  rw [natDegree_map_of_leadingCoeff_ne_zero rational (by
    rw [A.numerator.monic.leadingCoeff,map_one]; exact one_ne_zero)]
  exact E

private theorem translated_degree : translatedSeed.u.natDegree=2 := by
  change ((X:ℚ[X])*(X-C 1)).natDegree=2
  rw [monic_X.natDegree_mul (monic_X_sub_C _),natDegree_X,natDegree_X_sub_C]

private theorem degree_product {a b c d : ℚ[X]} (an : a≠0) (bn : b≠0) (cn : c≠0) (dn : d≠0)
    (i j k l : ℕ) :
    ((a^i*b^j)*(c^k*d^l)).natDegree =
      (i*a.natDegree+j*b.natDegree)+(k*c.natDegree+l*d.natDegree) := by
  rw [natDegree_mul (mul_ne_zero (pow_ne_zero _ an) (pow_ne_zero _ bn))
      (mul_ne_zero (pow_ne_zero _ cn) (pow_ne_zero _ dn)),
    natDegree_mul (pow_ne_zero _ an) (pow_ne_zero _ bn),
    natDegree_mul (pow_ne_zero _ cn) (pow_ne_zero _ dn)]
  simp only [natDegree_pow,mul_comm]

set_option maxHeartbeats 650000 in
/-- At every finite point in the two disks, the principal multiple from
the affine class group has equal numerator and denominator norm degrees.
The representation uses the same denominator as the local factorization. -/
theorem ExactAnchor43.principal_norm_degree (A : ExactAnchor43)
    {x y : ℚ} (h : y^2=curve.eval x) (yn : y≠0)
    {m k : ℤ} {f : FunctionFieldˣ}
    (rel : A.ideal^k*toPrincipalIdeal Affine FunctionField f=(diskIdeal h yn)^m)
    {num : Affine}
    (repr : (f:FunctionField)=algebraMap Affine FunctionField num /
      algebraMap Affine FunctionField (A.denominator x m k)) :
    (QuadraticAlgebra.norm num).natDegree=
      (QuadraticAlgebra.norm (A.denominator x m k)).natDegree := by
  let den := A.denominator x m k
  have bn : den≠0 := by intro z; rw [show A.denominator x m k=den from rfl,z,map_zero,div_zero] at repr; exact f.ne_zero repr
  have an : num≠0 := by intro z; rw [z,map_zero,zero_div] at repr; exact f.ne_zero repr
  have E := clear_principal_relation (chart_value A.numerator.exact) (chart_value translatedSeed)
    (ordinaryIdeal_value h yn) (ordinaryIdeal_value center_curve (by norm_num)) rel bn repr
  let U := A.numerator.exact.u
  let V := translatedSeed.u
  let P := pointChart h
  let C₀ := pointChart center_curve
  change Ideal.span {num}*((mumford A.numerator.exact^k.toNat*mumford translatedSeed^(-k).toNat)*
      (mumford C₀^m.toNat*mumford P^(-m).toNat)) =
      Ideal.span {den}*((mumford translatedSeed^k.toNat*mumford A.numerator.exact^(-k).toNat)*
      (mumford P^m.toNat*mumford C₀^(-m).toNat)) at E
  let l := (U^k.toNat*V^(-k).toNat)*(C₀.u^m.toNat*P.u^(-m).toNat)
  let r := (V^k.toNat*U^(-k).toNat)*(P.u^m.toNat*C₀.u^(-m).toNat)
  have G := congrArg conjugateProduct E
  have H : (Ideal.span {base (QuadraticAlgebra.norm num*l)}:Ideal Affine)=
      Ideal.span {base (QuadraticAlgebra.norm den*r)} := by
    simp only [map_mul,map_pow,principal_norm,chart_norm] at G
    simpa only [Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton,
      ←map_mul,←map_pow,U,V,l,r] using G
  have un : U≠0 := A.numerator.exact.monic.ne_zero
  have vn : V≠0 := translatedSeed.monic.ne_zero
  have cn : C₀.u≠0 := C₀.monic.ne_zero
  have pn : P.u≠0 := P.monic.ne_zero
  have ln : l≠0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ un) (pow_ne_zero _ vn))
    (mul_ne_zero (pow_ne_zero _ cn) (pow_ne_zero _ pn))
  have rn : r≠0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ vn) (pow_ne_zero _ un))
    (mul_ne_zero (pow_ne_zero _ pn) (pow_ne_zero _ cn))
  have hdeg := ideal_abscissa_degree (mul_ne_zero (norm_nonzero an) ln)
    (mul_ne_zero (norm_nonzero bn) rn) H
  rw [natDegree_mul (norm_nonzero an) ln,natDegree_mul (norm_nonzero bn) rn] at hdeg
  have u_deg : U.natDegree=2 := exact_degree A
  have v_deg : V.natDegree=2 := translated_degree
  have p_deg : P.u.natDegree=1 := natDegree_X_sub_C x
  have c_deg : C₀.u.natDegree=1 := natDegree_X_sub_C 1
  dsimp only [l,r] at hdeg
  rw [degree_product un vn cn pn,degree_product vn un pn cn,u_deg,v_deg,p_deg,c_deg] at hdeg
  change (QuadraticAlgebra.norm num).natDegree=(QuadraticAlgebra.norm den).natDegree
  omega

#print axioms ExactAnchor43.principal_norm_degree

private theorem weight_bound (z : Affine) :
    2*z.re.natDegree≤(QuadraticAlgebra.norm z).natDegree ∧
    (z.im≠0 → 5+2*z.im.natDegree≤(QuadraticAlgebra.norm z).natDegree) := by
  let p := z.re^2
  let q := curve*z.im^2
  have E : QuadraticAlgebra.norm z=p-q := by
    simp only [QuadraticAlgebra.norm_def,zero_mul,add_zero,p,q]
    ring
  have degp : p.natDegree=2*z.re.natDegree := by
    change (z.re^2).natDegree=_
    rw [natDegree_pow]
  by_cases zi : z.im=0
  · have eq : QuadraticAlgebra.norm z=p := by simp [E,q,zi]
    exact ⟨by rw [eq,degp],fun h => False.elim (h zi)⟩
  have cne : curve≠0 := by
    intro h
    have d := curve_degree
    rw [show curvePolynomial ℚ=curve from rfl,h,natDegree_zero] at d
    omega
  have qn : q≠0 := mul_ne_zero cne (pow_ne_zero _ zi)
  have degq : q.natDegree=5+2*z.im.natDegree := by
    change (curve*z.im^2).natDegree=_
    rw [natDegree_mul cne (pow_ne_zero _ zi),curve_degree,natDegree_pow]
  have ne : p.natDegree≠q.natDegree := by rw [degp,degq]; omega
  have mx : (p-q).natDegree=max p.natDegree q.natDegree := by
    apply natDegree_eq_of_le_of_coeff_ne_zero (natDegree_sub_le p q)
    rcases lt_or_gt_of_ne ne with l|g
    · rw [max_eq_right l.le,coeff_sub,coeff_eq_zero_of_natDegree_lt l,zero_sub,←leadingCoeff]
      exact neg_ne_zero.mpr (leadingCoeff_ne_zero.mpr qn)
    · have pn : p≠0 := by intro h; rw [h,natDegree_zero] at g; omega
      rw [max_eq_left g.le,coeff_sub,coeff_eq_zero_of_natDegree_lt g,sub_zero,←leadingCoeff]
      exact leadingCoeff_ne_zero.mpr pn
  rw [E,mx,←degp,←degq]
  exact ⟨le_max_left ..,fun _ => le_max_right ..⟩

/-- Weight bounds for the numerator at infinity. The weights of X and Y
are respectively two and five in the odd quintic chart. -/
theorem ExactAnchor43.principal_weight_bound (A : ExactAnchor43)
    {x y : ℚ} (h : y^2=curve.eval x) (yn : y≠0)
    {m k : ℤ} {f : FunctionFieldˣ}
    (rel : A.ideal^k*toPrincipalIdeal Affine FunctionField f=(diskIdeal h yn)^m)
    {num : Affine}
    (repr : (f:FunctionField)=algebraMap Affine FunctionField num /
      algebraMap Affine FunctionField (A.denominator x m k)) :
    let D := (anchorSupport A.numerator.exact.u translatedSeed.u x).natDegree *
      (k.toNat+(-k).toNat+(m.toNat+(-m).toNat))
    num.re.natDegree≤D ∧ (num.im≠0 → 5+2*num.im.natDegree≤2*D) := by
  have deg := A.principal_norm_degree h yn rel repr
  have E : (QuadraticAlgebra.norm (A.denominator x m k)).natDegree =
      2*((anchorSupport A.numerator.exact.u translatedSeed.u x).natDegree *
        (k.toNat+(-k).toNat+(m.toNat+(-m).toNat))) := by
    unfold ExactAnchor43.denominator
    rw [←map_pow]
    change (QuadraticAlgebra.norm (algebraMap ℚ[X] Affine _)).natDegree=_
    rw [QuadraticAlgebra.norm_algebraMap,natDegree_pow,natDegree_pow]
    simp only [mul_comm]
  obtain ⟨re,im⟩ := weight_bound num
  rw [deg,E] at re im
  dsimp only
  exact ⟨by omega,im⟩

#print axioms ExactAnchor43.principal_weight_bound

end
end MagicSquares.Witness.EdgeSieve.Edge01Abel
