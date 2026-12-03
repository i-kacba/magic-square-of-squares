import MagicSquareResearch.MixedCantorGeometryRing

/-! A halving polynomial supplies a rational tangent certificate. -/
namespace MagicSquareCenter.MixedKummerHalving
open Polynomial MixedCantorLog
noncomputable section

/-- If g-A² is a multiple of u by a quadratic square, the Mumford class
of (u,v) is twice the negative of the complementary divisor. The proof
normalizes the square factor and builds the chart and its tangent data. -/
theorem tangent_of_halving {out : Chart} (valid : Valid out)
    {A S : ℚ[X]} {c : ℚ} (cn : c≠0) (degA : A.natDegree≤3)
    (degS : S.natDegree=2) (fact : curve-A^2=C c*out.u*S^2)
    (sheet : out.u∣A-out.v) :
    ∃ B W k s t, Tangent B out W k s t := by
  let l := S.leadingCoeff
  have Sn : S≠0 := by intro h; simp [h] at degS
  have ln : l≠0 := leadingCoeff_ne_zero.mpr Sn
  let U := C l⁻¹*S
  let W := -A
  let V := W %ₘ U
  let k := c*l^2
  have Un : U.Monic := by
    change (C l⁻¹*S).leadingCoeff=1
    rw [leadingCoeff_mul,leadingCoeff_C]
    exact inv_mul_cancel₀ ln
  have dU : U.natDegree=2 := (natDegree_C_mul (inv_ne_zero ln)).trans degS
  have gl : C l*U=S := by
    change C l*(C l⁻¹*S)=S
    rw [←mul_assoc,←map_mul,mul_inv_cancel₀ ln,map_one,one_mul]
  have F : curve-W^2=C k*(U*U)*out.u := by
    rw [show W^2=A^2 by simp [W],fact,←gl]
    simp only [k,map_mul,map_pow]
    ring
  have sub : U ∣ V-W := dvd_modByMonic_sub _ _
  have sub' : U ∣ W-V := dvd_sub_comm.mp sub
  have dV : V.natDegree<U.natDegree := natDegree_modByMonic_lt W Un (by
    intro E; rw [E,natDegree_one] at dU; contradiction)
  have UF : U ∣ curve-W^2 := ⟨C k*U*out.u,by rw [F]; ring⟩
  have validB : Valid (⟨U,V⟩:Chart) := by
    refine ⟨Un,by change 0<U.natDegree; omega,by change U.natDegree≤2; omega,dV,?_⟩
    change U∣curve-V^2
    rw [show curve-V^2=(curve-W^2)+(W-V)*(W+V) by ring]
    exact dvd_add UF (sub'.mul_right _)
  have cop : IsCoprime V U := by
    apply IsRelPrime.isCoprime
    intro p pv pu
    have pw : p∣W := (dvd_iff_dvd_of_dvd_sub (pu.trans sub)).mp pv
    have p2 : p^2∣curve := by
      rw [show curve=W^2+C k*out.u*U^2 by linear_combination F]
      exact dvd_add (pow_dvd_pow_of_dvd pw 2)
        (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd pu 2) _)
    have sf : Squarefree curve := Polynomial.Separable.squarefree MixedCantorGeometry.curve_coprime_derivative
    exact sf p (by simpa only [pow_two] using p2)
  obtain ⟨a,b,bez⟩ := cop
  have coeff : C (1/2:ℚ)*C 2=(1:ℚ[X]) := by rw [←map_mul]; norm_num
  have BZ : (C (1/2:ℚ)*a)*(C 2*V)+b*U=1 := by
    calc _ = (C (1/2:ℚ)*C 2)*(a*V)+b*U := by ring
         _ = _ := by rw [coeff,one_mul,bez]
  refine ⟨⟨U,V⟩,W,k,C (1/2:ℚ)*a,b,validB,valid,BZ,sub',?_,mul_ne_zero cn (pow_ne_zero _ ln),F,?_⟩
  · change W.natDegree<(U*U).natDegree
    rw [natDegree_mul Un.ne_zero Un.ne_zero,dU,show W.natDegree=A.natDegree from natDegree_neg A]
    omega
  · simpa only [W,neg_add_eq_sub] using dvd_sub_comm.mp sheet

/-- The factorization gives a half in every Cantor interpretation,
in particular in the ideal class group of the affine curve. -/
theorem doubles_of_halving {J : Type*} [AddCommGroup J] {cl : Chart → J}
    (H : CantorInterpretation cl) {out : Chart} (valid : Valid out)
    {A S : ℚ[X]} {c : ℚ} (cn : c≠0) (degA : A.natDegree≤3)
    (degS : S.natDegree=2) (fact : curve-A^2=C c*out.u*S^2)
    (sheet : out.u∣A-out.v) : ∃ B : Chart, Valid B ∧ cl out=2 • cl B := by
  obtain ⟨B,W,k,s,t,h⟩ := tangent_of_halving valid cn degA degS fact sheet
  exact ⟨B,h.1,by simpa only [two_nsmul] using H.tangent h⟩

#print axioms doubles_of_halving
end
end MagicSquareCenter.MixedKummerHalving
