import MagicSquareResearch.MixedMumfordNormalHermite
import MagicSquareResearch.MixedMumfordNormalClass

/-! Degree reduction and existence of a reduced Mumford representative. -/
namespace MagicSquareCenter.MixedMumfordNormal

open Polynomial MixedCantorLog MixedCantorGeometry
noncomputable section

private theorem curve_sub_square_ne_zero (v : R) : curve-v^2≠0 := by
  intro eq
  have E := congrArg natDegree (sub_eq_zero.mp eq)
  rw [curve_degree,natDegree_pow] at E
  omega

private theorem divisor_of_congruent {u v w : R}
    (hd : u∣curve-v^2) (hw : u∣w-v) : u∣curve-w^2 := by
  have H := hw.mul_right (w+v)
  rw [show (w-v)*(w+v)=w^2-v^2 by ring] at H
  have E := dvd_sub hd H
  rwa [show (curve-v^2)-(w^2-v^2)=curve-w^2 by ring] at E

/-- Taking the polynomial remainder of the ordinate preserves the ideal. -/
def reduceOrdinate (A : Chart) : Chart := ⟨A.u,A.v %ₘ A.u⟩

theorem reduceOrdinate_semi {A : Chart} (hm : A.u.Monic) (hd : A.u∣curve-A.v^2) :
    Semi (reduceOrdinate A) :=
  ⟨hm,degree_modByMonic_lt _ hm,divisor_of_congruent hd (dvd_modByMonic_sub _ _)⟩

theorem reduceOrdinate_ideal (A : Chart) : mumford (reduceOrdinate A)=mumford A := by
  have H := mumford_congr (A := A) (w := (reduceOrdinate A).v) (dvd_modByMonic_sub A.v A.u)
  exact H.symm

/-- Removing scalar content and reducing the ordinate represents any
fractional ideal class by a semireduced chart. -/
theorem exists_semireduced (G : AffinePicard) :
    ∃ (A : Chart) (semi : Semi A), semiClass A semi=G := by
  obtain ⟨I,hI,e⟩ := exists_integral_class G
  have hn : I≠⊥ := FractionalIdeal.coeIdeal_ne_zero.mp hI.ne_zero
  obtain ⟨q,hq,A,hm,hd,hi⟩ := ideal_hermite hn
  let B := reduceOrdinate A
  have hs : Semi B := reduceOrdinate_semi hm hd
  refine ⟨B,hs,?_⟩
  rw [←e]
  apply (idealClass_eq (mumford_isUnit hs.1 hs.2.2) hI).mpr
  refine ⟨base q,1,base_ne_zero hq.ne_zero,one_ne_zero,?_⟩
  change principal (base q)*mumford (reduceOrdinate A)=(Ideal.span {1}:Ideal Affine)*I
  rw [Ideal.span_singleton_one,Ideal.top_mul,reduceOrdinate_ideal,←hi]

private theorem pair_base_one (t : Affine) : pair (base 1) t=⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  rw [map_one]
  exact Ideal.subset_span (by simp)

theorem smaller_chart {A : Chart} (semi : Semi A) (large : 2<A.u.natDegree) :
    ∃ (B : Chart) (smaller : Semi B),
      B.u.natDegree<A.u.natDegree ∧ semiClass A semi=semiClass B smaller := by
  obtain ⟨q,eq⟩ := semi.2.2
  have hq : q≠0 := by
    intro hz
    exact curve_sub_square_ne_zero A.v (by rw [eq,hz,mul_zero])
  have hlc : q.leadingCoeff≠0 := leadingCoeff_ne_zero.mpr hq
  let b := q*C q.leadingCoeff⁻¹
  let B₀ : Chart := ⟨b,-A.v⟩
  let B := reduceOrdinate B₀
  have hm : b.Monic := monic_mul_leadingCoeff_inv hq
  have scale : C q.leadingCoeff * b=q := by
    calc
      _ = q*C (q.leadingCoeff*q.leadingCoeff⁻¹) := by rw [map_mul]; dsimp [b]; ring
      _ = _ := by rw [mul_inv_cancel₀ hlc,map_one,mul_one]
  have factor : curve-A.v^2=C q.leadingCoeff*(A.u*b)*1 := by
    calc
      _ = A.u*q := eq
      _ = A.u*(C q.leadingCoeff*b) := congrArg (A.u*·) scale.symm
      _ = _ := by ring
  have dh : B₀.u∣curve-B₀.v^2 := by
    refine ⟨C q.leadingCoeff * A.u,?_⟩
    change curve-(-A.v)^2=b*(C q.leadingCoeff*A.u)
    rw [neg_sq,factor]
    ring
  have hb : Semi B := reduceOrdinate_semi hm dh
  have hdeg : (curve-A.v^2).natDegree=A.u.natDegree+q.natDegree := by
    rw [eq,natDegree_mul semi.1.ne_zero hq]
  have hbound := natDegree_sub_le curve (A.v^2)
  rw [hdeg,curve_degree,natDegree_pow] at hbound
  have hv := semi_natDegree semi (by omega)
  have short : B.u.natDegree<A.u.natDegree := by
    change (q*C q.leadingCoeff⁻¹).natDegree<A.u.natDegree
    rw [natDegree_mul_C (inv_ne_zero hlc)]
    have H : max 5 (A.v.natDegree*2)<A.u.natDegree+A.u.natDegree := by
      exact max_lt (by omega) (by omega)
    omega
  have congr : (conjugate B).u∣A.v-(conjugate B).v := by
    change b∣A.v-(-((-A.v) %ₘ b))
    simpa only [sub_neg_eq_add,add_comm] using dvd_modByMonic_sub (-A.v) b
  have E : mumford A*mumford (conjugate B)=principal (Y-base A.v) := by
    have H := interpolation_ideal (u := A.u) (v := b) (z := 1) hlc factor
    rw [pair_base_one,Ideal.mul_top] at H
    rw [mumford_congr congr,mumford]
    exact H
  refine ⟨B,hb,short,?_⟩
  apply (idealClass_eq (mumford_isUnit semi.1 semi.2.2) (mumford_isUnit hb.1 hb.2.2)).mpr
  refine ⟨base B.u,Y-base A.v,base_ne_zero hb.1.ne_zero,Y_sub_ne_zero _,?_⟩
  rw [←mumford_mul_conjugate hb.2.2,←E]
  ac_rfl

private theorem reduce_to_two (n : ℕ) {A : Chart} (degree : A.u.natDegree=n) (semi : Semi A) :
    ∃ (B : Chart) (hs : Semi B), B.u.natDegree≤2 ∧ semiClass A semi=semiClass B hs := by
  induction n using Nat.strong_induction_on generalizing A with
  | h n ih =>
    by_cases small : A.u.natDegree≤2
    · exact ⟨A,semi,small,rfl⟩
    · obtain ⟨B,hB,short,e⟩ := smaller_chart semi (by omega)
      obtain ⟨C,hC,small,f⟩ := ih B.u.natDegree (degree ▸ short) rfl hB
      exact ⟨C,hC,small,e.trans f⟩

/-- Every affine ideal class is zero or represented by a valid chart of
degree at most two on the mixed genus-two curve. -/
theorem zero_or_valid_chart (G : AffinePicard) :
    G=0 ∨ ∃ A : Chart, Valid A ∧ classOf A=G := by
  obtain ⟨A,semi,hG⟩ := exists_semireduced G
  obtain ⟨B,hB,bound,e⟩ := reduce_to_two A.u.natDegree rfl semi
  have hb : semiClass B hB=G := e.symm.trans hG
  by_cases pos : 0<B.u.natDegree
  · have valid := valid_of_semi hB pos bound
    exact Or.inr ⟨B,valid,(semiClass_of_valid hB valid).symm.trans hb⟩
  · exact Or.inl (hb.symm.trans (semiClass_of_u_eq_one hB
      (semi_degree_zero hB (by omega)).1))

#print axioms exists_semireduced
#print axioms smaller_chart
#print axioms zero_or_valid_chart

end
end MagicSquareCenter.MixedMumfordNormal

