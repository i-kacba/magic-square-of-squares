import MagicSquareResearch.Edge01SelmerRankHermite

/-! Exact Cantor reduction and the polynomial identity for halving. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01SelmerRank

open Edge01Abel Edge01Abel.Cantor Edge01SquareDisk Polynomial
open scoped nonZeroDivisors
noncomputable section

private def emptyChart : Chart := ⟨1,0,monic_one,one_dvd _⟩

private theorem pair_one (w : Affine) : pair 1 w=⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  exact Ideal.subset_span (by simp)

private theorem empty_class : chartClass emptyChart=0 := by
  change ClassGroup.mk FunctionField (chartIdeal emptyChart)=1
  apply (ClassGroup.mk_eq_one_of_coe_ideal (chart_value emptyChart)).mpr
  refine ⟨1,one_ne_zero,?_⟩
  unfold mumford emptyChart
  simp [pair_one]

private theorem quotient_chart (A : Chart) (q : ℚ[X]) (qn : q≠0)
    (H : curve-A.v^2=A.u*q) :
    ∃ B : Chart, chartClass B=chartClass A ∧ B.u.natDegree=q.natDegree := by
  let c := q.leadingCoeff
  let u := C c⁻¹*q
  have cn : c≠0 := leadingCoeff_ne_zero.mpr qn
  have M : u.Monic := by
    change (C c⁻¹*q).leadingCoeff=1
    rw [leadingCoeff_mul,leadingCoeff_C,inv_mul_cancel₀ cn]
  have F : curve-A.v^2=C c*(A.u*emptyChart.u)*u := by
    change _ = C c*(A.u*1)*(C c⁻¹*q)
    rw [mul_one,←mul_assoc (C c*A.u),mul_right_comm (C c) A.u,←C_mul,
      mul_inv_cancel₀ cn,map_one,one_mul,H]
  let B : Chart := ⟨u,-A.v,M,⟨C c*(A.u*emptyChart.u),by rw [neg_sq,F,mul_comm]⟩⟩
  refine ⟨B,?_,natDegree_C_mul (inv_ne_zero cn)⟩
  have E := reduced_class A emptyChart B cn F (by simp) (one_dvd _) (by
    change u∣A.v+(-A.v)
    simp)
  rwa [empty_class,add_zero] at E

private def reduceOrdinate (A : Chart) : Chart :=
  ⟨A.u,A.v %ₘ A.u,A.monic,by
    have H := dvd_modByMonic_sub A.v A.u
    have E : curve-(A.v %ₘ A.u)^2=curve-A.v^2-(A.v %ₘ A.u-A.v)*(A.v %ₘ A.u+A.v) := by
      ring
    rw [E]
    exact dvd_sub A.valid (H.mul_right _)⟩

private theorem reduceOrdinate_class (A : Chart) :
    chartClass (reduceOrdinate A)=chartClass A := by
  have H := mumford_congr (A:=A) (dvd_modByMonic_sub A.v A.u)
  have E : chartIdeal (reduceOrdinate A)=chartIdeal A := Units.ext (by
    rw [chart_value,chart_value]
    exact congrArg (fun I : Ideal Affine => (I:FractionalIdeal Affine⁰ FunctionField)) H.symm)
  simp only [chartClass,E]

theorem exists_small_chart (G : DivisorClass) :
    ∃ A : Chart, chartClass A=G ∧ A.u.natDegree≤2 := by
  suffices h : ∀ A : Chart, ∃ B : Chart, chartClass B=chartClass A ∧ B.u.natDegree≤2 by
    obtain ⟨A,hA⟩ := exists_chart G
    simpa only [hA] using h A
  have aux (n : ℕ) : ∀ A : Chart, A.u.natDegree=n →
      ∃ B : Chart, chartClass B=chartClass A ∧ B.u.natDegree≤2 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A degree
      by_cases small : n≤2
      · exact ⟨A,rfl,by rw [degree]; exact small⟩
      let B := reduceOrdinate A
      have Bdeg : B.u.natDegree=n := degree
      have Bv : B.v.natDegree<n := by
        rw [←Bdeg]
        exact natDegree_modByMonic_lt _ B.monic (by
          intro he
          rw [he,natDegree_one] at degree
          omega)
      obtain ⟨q,H⟩ := B.valid
      have nz : curve-B.v^2≠0 := by
        intro E
        have K := congrArg natDegree (sub_eq_zero.mp E)
        rw [show curve.natDegree=5 from curve_degree,natDegree_pow] at K
        omega
      have qn : q≠0 := by
        intro z
        exact nz (by rw [H,z,mul_zero])
      have hd := congrArg natDegree H
      rw [natDegree_mul B.monic.ne_zero qn,Bdeg] at hd
      have hi := natDegree_sub_le curve (B.v^2)
      rw [show curve.natDegree=5 from curve_degree,natDegree_pow,hd] at hi
      have lt : q.natDegree<n := by omega
      obtain ⟨C,hC,dC⟩ := quotient_chart B q qn H
      obtain ⟨D,hD,dD⟩ := ih C.u.natDegree (dC.trans_lt lt) C rfl
      exact ⟨D,hD.trans (hC.trans (reduceOrdinate_class A)),dD⟩
  intro A
  exact aux _ A rfl

theorem chart_degree_zero {A : Chart} (h : A.u.natDegree=0) :
    chartClass A=0 := by
  have U := A.monic.natDegree_eq_zero.mp h
  have E : chartIdeal A=chartIdeal emptyChart := Units.ext (by
    rw [chart_value,chart_value]
    apply congrArg (fun I : Ideal Affine => (I:FractionalIdeal Affine⁰ FunctionField))
    unfold mumford emptyChart
    simp [U,pair_one])
  simpa only [chartClass,E] using empty_class

/-- A square complementary abscissa supplies a half in the exact class
group. The ordinate congruence fixes the sheet of the chart to be halved. -/
theorem chart_half_of_polynomial (A : Chart) {W S : ℚ[X]} {c : ℚ}
    (cn : c≠0) (Sn : S≠0)
    (E : curve-W^2=C c*A.u*S^2) (sheet : A.u∣W-A.v) :
    ∃ B : Chart, 2 • chartClass B=chartClass A := by
  let l := S.leadingCoeff
  let U := C l⁻¹*S
  have ln : l≠0 := leadingCoeff_ne_zero.mpr Sn
  have mono : U.Monic := by
    change (C l⁻¹*S).leadingCoeff=1
    rw [leadingCoeff_mul,leadingCoeff_C,inv_mul_cancel₀ ln]
  have F : curve-(-W)^2=C (c*l^2)*(U*U)*A.u := by
    rw [neg_sq,E]
    have H : C l*U=S := by
      change C l*(C l⁻¹*S)=S
      rw [←mul_assoc,←C_mul,mul_inv_cancel₀ ln,map_one,one_mul]
    rw [←H,C_mul,C_pow]
    ring
  let B : Chart := ⟨U,-W,mono,⟨C (c*l^2)*U*A.u,by rw [F]; ring⟩⟩
  refine ⟨B,?_⟩
  have congr : B.u∣(-W)-B.v := by simp [B]
  rw [two_nsmul]
  exact (reduced_class B B A (mul_ne_zero cn (pow_ne_zero _ ln)) F congr congr
    (by simpa only [neg_add_eq_sub] using dvd_sub_comm.mp sheet)).symm

/-- A repeated rational abscissa gives an actual double, on either sheet. -/
theorem repeated_chart_half (A : Chart) (a : ℚ) (U : A.u=(X-C a)^2) :
    ∃ B : Chart, 2 • chartClass B=chartClass A := by
  let B : Chart := ⟨X-C a,A.v,monic_X_sub_C _, (dvd_pow_self _ (by decide : 2≠0)).trans
    (U ▸ A.valid)⟩
  refine ⟨B,?_⟩
  rw [two_nsmul]
  exact (unreduced_class B B A (U.trans (pow_two _)) (by simp [B]) (by simp [B])).symm

#print axioms exists_small_chart
#print axioms chart_degree_zero
#print axioms chart_half_of_polynomial
#print axioms repeated_chart_half

end
end MagicSquares.Witness.EdgeSieve.Edge01SelmerRank
