import MagicSquareResearch.MixedHalvingConicScale

/-! Scale selection when the quadratic meets the rational branch. -/
namespace MagicSquareCenter.MixedHalvingConic

open Polynomial
open MixedQuarticOrder (K theta)
open MixedKummerReal (curve)
noncomputable section

/-- A nonunit ordinate class forces a rational branch at zero. -/
private theorem branch_of_nonunit {b c : ℚ} {V : ℚ[X]}
    (zero : QuadraticAlgebra.norm (reduce b c V)=0) (fit : u b c∣curve ℚ-V^2) :
    (X : ℚ[X])∣u b c := by
  by_contra xU
  have cop : IsCoprime V (u b c) := by
    apply IsRelPrime.isCoprime
    intro p pv pu
    have pg : p∣curve ℚ := by
      exact (dvd_iff_dvd_of_dvd_sub (pu.trans fit)).mpr (pv.trans (dvd_pow_self V (by decide : 2≠0)))
    have Dcp : IsCoprime (MixedQuarticOrder.poly ℚ) p := by
      apply MixedQuarticOrder.poly_irreducible.coprime_iff_not_dvd.mpr
      intro dp
      have deg := natDegree_le_of_dvd (dp.trans pu) (u_monic b c).ne_zero
      rw [MixedQuarticOrder.poly_natDegree,u_degree] at deg
      omega
    have pX : p∣(X:ℚ[X]) := Dcp.symm.dvd_of_dvd_mul_right pg
    exact (irreducible_X.dvd_iff.mp pX).resolve_right (fun h => xU (h.dvd.trans pu))
  obtain ⟨a,d,E⟩ := cop
  have H : reduce b c a*reduce b c V=1 := by
    simpa only [map_add,map_mul,reduce_u,mul_zero,add_zero,map_one] using
      congrArg (reduce b c) E
  have N := congrArg (QuadraticAlgebra.norm : Residue c →* ℚ) H
  rw [map_mul,zero,mul_zero,map_one] at N
  exact zero_ne_one N

private theorem curve_eval_ne_zero {x : ℚ} (xn : x≠0) : (curve ℚ).eval x≠0 := by
  rw [curve,eval_mul,eval_X]
  apply mul_ne_zero xn
  intro r
  have h : X-C x∣MixedQuarticOrder.poly ℚ := dvd_iff_isRoot.mpr r
  have h' := (irreducible_X_sub_C x).associated_of_dvd MixedQuarticOrder.poly_irreducible h
  have d := natDegree_le_of_dvd h'.symm.dvd (irreducible_X_sub_C x).ne_zero
  rw [MixedQuarticOrder.poly_natDegree,natDegree_X_sub_C] at d
  omega

private theorem finish_nonunit {b c k : ℚ} {R S V : ℚ[X]} (cn : c≠0) (kn : k≠0)
    (vn : QuadraticAlgebra.norm (reduce b c V)=0)
    (dR : R.natDegree≤3) (dS : S.natDegree≤2)
    (id : R^2-u b c*S^2=C k*curve ℚ) (fit : u b c∣curve ℚ-V^2) :
    ∃ (A B : ℚ[X]), A.natDegree≤3 ∧ B.natDegree=2 ∧
      curve ℚ-A^2= -(u b c*B^2) ∧ u b c∣A-V := by
  have xU := branch_of_nonunit vn fit
  have cb : c=b^2 := by
    have h := X_dvd_iff.mp xU
    rw [coeff_zero_eq_eval_zero] at h
    have H : b^2-c=0 := by simpa [u,w] using h
    exact (sub_eq_zero.mp H).symm
  let a := -2*b
  have an : a≠0 := mul_ne_zero (by norm_num) (fun E => cn (by simp [cb,E]))
  have fac : u b c=X*(X-C a) := by
    apply Polynomial.funext
    intro x
    simp [u,w,a,cb]
    ring
  have root0 : (u b c).eval 0=0 := by simp [fac]
  have roota : (u b c).eval a=0 := by simp [fac]
  have value {x : ℚ} (hx : (u b c).eval x=0) :
      V.eval x^2=(curve ℚ).eval x ∧ R.eval x^2=k*(curve ℚ).eval x := by
    obtain ⟨F,E⟩ := fit
    constructor
    · have h : (curve ℚ).eval x-V.eval x^2=0 := by
        simpa only [eval_sub,eval_pow,eval_mul,hx,zero_mul] using congrArg (eval x) E
      exact (sub_eq_zero.mp h).symm
    · simpa only [eval_sub,eval_pow,eval_mul,eval_C,hx,zero_mul,sub_zero] using
        congrArg (eval x) id
  have g0 : (curve ℚ).eval 0=0 := by simp [curve]
  have V0 : V.eval 0=0 := (pow_eq_zero_iff (by decide : 2≠0)).mp ((value root0).1.trans g0)
  have R0 : R.eval 0=0 := (pow_eq_zero_iff (by decide : 2≠0)).mp (by rw [(value root0).2,g0,mul_zero])
  obtain ⟨Va,Ra⟩ := value roota
  have gn := curve_eval_ne_zero an
  have Vn : V.eval a≠0 := fun E => gn (by rw [←Va,E,zero_pow (by decide : 2≠0)])
  have Rn : R.eval a≠0 := fun E => mul_ne_zero kn gn (by rw [←Ra,E,zero_pow (by decide : 2≠0)])
  let q := R.eval a/V.eval a
  have qn : q≠0 := div_ne_zero Rn Vn
  have kq : k=q^2 := by
    dsimp [q]
    rw [div_pow,eq_div_iff (pow_ne_zero _ Vn),Va,Ra]
  have cop : IsCoprime (X:ℚ[X]) (X-C a) := by
    simpa using isCoprime_X_sub_C_of_isUnit_sub (a:=0) (b:=a) (by simpa using (isUnit_iff_ne_zero.mpr an).neg)
  have div : u b c∣R-C q*V := by
    rw [fac]
    apply cop.mul_dvd
    · rw [X_dvd_iff,coeff_zero_eq_eval_zero]
      simp [R0,V0]
    · apply dvd_iff_isRoot.mpr
      simp only [IsRoot,eval_sub,eval_mul,eval_C]
      rw [sub_eq_zero]
      exact ((div_mul_cancel₀ _ Vn).symm)
  apply scale_identity qn kq dR dS id
  have F := (reduce_eq_zero_iff b c _).mpr div
  simpa only [map_sub,map_mul,reduce_C,sub_eq_zero] using F

/-- Nondegenerate quadratic halving, including ordinates whose class is a zero
divisor in the quadratic algebra. -/
theorem halving_identity {b c r₀ : ℚ} {r : K} {V : ℚ[X]} (cn : c≠0)
    (h₀ : r₀^2=b^2-c) (hθ : r^2=(theta+algebraMap ℚ K b)^2-algebraMap ℚ K c)
    (fit : u b c∣curve ℚ-V^2) :
    ∃ (A B : ℚ[X]), A.natDegree≤3 ∧ B.natDegree=2 ∧
      curve ℚ-A^2= -(u b c*B^2) ∧ u b c∣A-V := by
  by_cases vn : QuadraticAlgebra.norm (reduce b c V)=0
  · obtain ⟨R,S,k,kn,dR,dS,id⟩ := conic_identity cn h₀ hθ
    exact finish_nonunit cn kn vn dR dS id fit
  · exact halving_identity_unit cn h₀ hθ vn fit

theorem doubles_of_conic {J : Type*} [AddCommGroup J]
    {cl : MixedCantorLog.Chart → J} (H : MixedCantorLog.CantorInterpretation cl)
    {out : MixedCantorLog.Chart} (valid : MixedCantorLog.Valid out)
    {b c r₀ : ℚ} {r : K} (hu : out.u=u b c) (cn : c≠0)
    (h₀ : r₀^2=b^2-c) (hθ : r^2=(theta+algebraMap ℚ K b)^2-algebraMap ℚ K c) :
    ∃ B : MixedCantorLog.Chart, MixedCantorLog.Valid B ∧ cl out=2 • cl B := by
  have fit : u b c∣curve ℚ-out.v^2 := by
    rw [←hu,curve_eq_cantor]
    exact valid.2.2.2.2
  obtain ⟨A,B,dA,dB,I,cong⟩ := halving_identity cn h₀ hθ fit
  refine MixedKummerHalving.doubles_of_halving H valid (by norm_num : (-1:ℚ)≠0) dA dB ?_ ?_
  · simpa only [curve_eq_cantor,←hu,map_neg,map_one,neg_mul,mul_assoc,one_mul] using I
  · simpa only [←hu] using cong

#print axioms halving_identity
#print axioms doubles_of_conic
end
end MagicSquareCenter.MixedHalvingConic
