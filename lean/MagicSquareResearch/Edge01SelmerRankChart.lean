import MagicSquareResearch.Edge01SelmerRankPrincipal

/-! Regularized Kummer evaluations respect principal relations among exact Edge01 charts. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01SelmerRank

open Edge01Abel Edge01Abel.Cantor Polynomial
open scoped nonZeroDivisors
noncomputable section

private abbrev FI := FractionalIdeal Affine⁰ FunctionField

private def conjugateProduct : Ideal Affine →* Ideal Affine where
  toFun I := I*I.map (starRingEnd Affine)
  map_one' := by simp [Ideal.map_top]
  map_mul' I J := by
    change (I*J)*(I*J).map (starRingEnd Affine)=_
    rw [Ideal.map_mul]
    ac_rfl

private theorem conjugateProduct_chart (A : Chart) :
    conjugateProduct (mumford A)=Ideal.span {base A.u} := by
  have b (p : ℚ[X]) : star (base p)=base p := by
    apply QuadraticAlgebra.ext <;> simp [base,QuadraticAlgebra.re_star,QuadraticAlgebra.im_star]
  have y : star ordinate = -ordinate := by
    apply QuadraticAlgebra.ext <;> simp [ordinate,QuadraticAlgebra.re_star,QuadraticAlgebra.im_star]
  have E : (mumford A).map (starRingEnd Affine)=mumford (conjugate A) := by
    simp only [mumford,Ideal.map_span,Set.image_pair,conjugate,map_neg,sub_neg_eq_add]
    rw [map_sub]
    change Ideal.span {star (base A.u),star ordinate-star (base A.v)}=_
    rw [b,b,y]
    rw [show -ordinate-base A.v= -(ordinate+base A.v) by ring,Ideal.span_pair_neg]
  change mumford A*(mumford A).map (starRingEnd Affine)=_
  rw [E]
  exact mumford_mul_conjugate A.valid

private theorem conjugateProduct_principal (a : Affine) :
    conjugateProduct (Ideal.span {a})=Ideal.span {base (QuadraticAlgebra.norm a)} := by
  change Ideal.span {a}*(Ideal.span {a}).map (starRingEnd Affine)=_
  rw [Ideal.map_span,Set.image_singleton,Ideal.span_singleton_mul_span_singleton]
  change Ideal.span {a*star a}=_
  rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star]
  rfl

private def productIdeal (L : List Chart) : IdealUnit := (L.map chartIdeal).prod

private theorem productIdeal_val (L : List Chart) :
    (productIdeal L:FI)=(L.map mumford).prod := by
  induction L with
  | nil => simp [productIdeal]
  | cons A L ih =>
    change (↑(chartIdeal A*productIdeal L):FI)=↑(mumford A*(L.map mumford).prod)
    rw [Units.val_mul,chart_value,ih,FractionalIdeal.coeIdeal_mul]

private theorem class_product (L : List Chart) :
    ClassGroup.mk FunctionField (productIdeal L)=Additive.toMul ((L.map chartClass).sum) := by
  induction L with
  | nil => simp [productIdeal]
  | cons A L ih =>
    change ClassGroup.mk FunctionField (chartIdeal A*productIdeal L)=
      ClassGroup.mk FunctionField (chartIdeal A)*Additive.toMul ((L.map chartClass).sum)
    rw [map_mul,ih]

private theorem product_norm (L : List Chart) :
    conjugateProduct (L.map mumford).prod=Ideal.span {base (L.map Chart.u).prod} := by
  induction L with
  | nil => simpa only [List.map_nil,List.prod_nil,map_one,Ideal.span_singleton_one,Ideal.one_eq_top] using conjugateProduct.map_one
  | cons A L ih =>
    simp only [List.map_cons,List.prod_cons,map_mul,conjugateProduct_chart,ih,
      Ideal.span_singleton_mul_span_singleton]

private theorem base_span_associated {p q : ℚ[X]}
    (H : (Ideal.span {base p} : Ideal Affine)=Ideal.span {base q}) : Associated p q := by
  have lift {f g : ℚ[X]} (D : base f∣base g) : f∣g := by
    obtain ⟨x,hx⟩ := D
    refine ⟨x.re,?_⟩
    simpa [base,QuadraticAlgebra.re_mul] using congrArg QuadraticAlgebra.re hx
  have E := Ideal.span_singleton_eq_span_singleton.mp H
  exact associated_of_dvd_dvd (lift E.dvd) (lift E.symm.dvd)

private theorem monic_norm_transport (a : Affine) :
    scaledPolynomial (QuadraticAlgebra.norm a)=QuadraticAlgebra.norm (affineMonicEquiv a) := by
  have S : affineMonicEquiv (star a)=star (affineMonicEquiv a) := by
    apply QuadraticAlgebra.ext <;>
      simp [affineMonicEquiv,QuadraticAlgebra.re_star,QuadraticAlgebra.im_star]
  have H := congrArg affineMonicEquiv (QuadraticAlgebra.algebraMap_norm_eq_mul_star a)
  change affineMonicEquiv (base (QuadraticAlgebra.norm a))=affineMonicEquiv (a*star a) at H
  rw [affineMonicEquiv_base,map_mul,S,←QuadraticAlgebra.algebraMap_norm_eq_mul_star] at H
  exact QuadraticAlgebra.algebraMap_injective H

variable {K : Type*} [Field K] [Algebra ℚ K]

private abbrev mappedModel : K[X] := (monicModel ℚ).map (algebraMap ℚ K)
private def chartPolynomial (A : Chart) : K[X] :=
  (scaledPolynomial A.u).map (algebraMap ℚ K)

private theorem chartPolynomial_ne (A : Chart) : (chartPolynomial A : K[X])≠0 := by
  unfold chartPolynomial
  intro H
  apply A.monic.ne_zero
  apply scaledPolynomial.injective
  rw [map_zero]
  exact (Polynomial.map_eq_zero_iff (algebraMap ℚ K).injective).mp H

def chartKummerValue (θ : K) (A : Chart) : K :=
  kummerBranchValue mappedModel θ (chartPolynomial A)

@[simp] theorem chartKummerValue_conjugate (θ : K) (A : Chart) :
    chartKummerValue θ (conjugate A)=chartKummerValue θ A := rfl

private theorem associated_value (θ : K) {p q : K[X]} (pn : p≠0)
    (H : Associated p q) :
    kummerBranchValue mappedModel θ p=kummerBranchValue mappedModel θ q := by
  obtain ⟨u,eu⟩ := H
  have U : (↑u:K[X]).natDegree=0 :=
    natDegree_eq_of_degree_eq_some (Polynomial.isUnit_iff_degree_eq_zero.mp u.isUnit)
  have eq : (↑u:K[X])=C (↑u:K[X]).leadingCoeff := by
    rw [←coeff_natDegree,U]
    exact eq_C_of_natDegree_eq_zero U
  have cn : (↑u:K[X]).leadingCoeff≠0 := leadingCoeff_ne_zero.mpr u.ne_zero
  have constant : kummerBranchValue mappedModel θ (C (↑u:K[X]).leadingCoeff)=1 := by
    simp [kummerBranchValue,branchValue,signedHead,natTrailingDegree_C,trailingCoeff,cn]
  rw [←eu,kummerBranchValue_mul _ _ pn u.ne_zero,eq,constant,mul_one]

private theorem product_value (θ : K) (L : List Chart) :
    kummerBranchValue mappedModel θ (L.map (chartPolynomial (K:=K))).prod=
      (L.map (chartKummerValue θ)).prod := by
  induction L with
  | nil => simp [kummerBranchValue,branchValue,signedHead,trailingCoeff]
  | cons A L ih =>
    simp only [List.map_cons,List.prod_cons,←ih,chartKummerValue]
    apply kummerBranchValue_mul _ _ (chartPolynomial_ne A)
    exact List.prod_ne_zero (by
      intro hp
      obtain ⟨B,_,hb⟩ := List.mem_map.mp hp
      exact chartPolynomial_ne B hb)

/-- A finite family of actual Mumford ideals whose classes sum to zero
has square product in each regularized branch coordinate. -/
theorem chart_kummer_principal_relation (θ : K) (root : (mappedModel (K:=K)).eval θ=0)
    (L : List Chart) (relation : (L.map chartClass).sum=0) :
    IsSquare (L.map (chartKummerValue θ)).prod := by
  have Z := class_product L
  rw [relation] at Z
  obtain ⟨a,an,H⟩ := (ClassGroup.mk_eq_one_of_coe_ideal (productIdeal_val L)).mp Z
  have E := congrArg conjugateProduct H
  rw [product_norm,conjugateProduct_principal] at E
  let P := (L.map (chartPolynomial (K:=K))).prod
  have pn : P≠0 := List.prod_ne_zero (by
    intro hp
    obtain ⟨B,_,hb⟩ := List.mem_map.mp hp
    exact chartPolynomial_ne B hb)
  have S := ((base_span_associated E).map scaledPolynomial).map
    (Polynomial.mapRingHom (algebraMap ℚ K))
  simp only [map_list_prod,List.map_map,
    monic_norm_transport] at S
  change Associated P ((QuadraticAlgebra.norm (affineMonicEquiv a)).map (algebraMap ℚ K)) at S
  rw [←product_value,associated_value θ pn S]
  exact monic_principal_kummer_square θ root _ (by simpa using an)

#print axioms chart_kummer_principal_relation

end
end MagicSquares.Witness.EdgeSieve.Edge01SelmerRank
