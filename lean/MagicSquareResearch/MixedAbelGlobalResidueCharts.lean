import MagicSquareResearch.MixedAbelGlobalResidueTrace
import MagicSquareResearch.MixedAbelGlobalResidueLine
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.PowerSeries.Substitution

/-! Existence of the normalized Laurent expansions on a smooth monic quintic. -/
namespace MagicSquareCenter.MixedAbelGlobalResidue

open scoped LaurentSeries Classical BigOperators
open Polynomial

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- Sum of the Laurent pullbacks on the two-sheeted curve, over a field
splitting the denominator of the trace. The finite set can be enlarged to
include poles in the individual sheets whose trace has zero residue there. -/
theorem sum_curve_residues (r₀ r₁ A : RatFunc K) (S : (r₁*A).denom.Splits)
    (s : Finset K) (hs : (r₁*A).denom.roots.toFinset⊆s)
    (ramified : K → Bool) (y : K → K⸨X⸩) (hy : ∀ c ∈ s, y c≠0)
    {U : K⸨X⸩} (hU : U≠0) :
    (∑ c∈s, fibreResidue r₀ r₁ A c (ramified c) (y c)) +
      residue (sheet (squareSubst (infinity r₀)) (squareSubst (infinity r₁))
        (squareSubst (infinity A)) (((T:K⸨X⸩)^5)⁻¹*squareSubst U) *(-2/T^3))=0 := by
  obtain ⟨off,total⟩ := line_residue_sum (r₁*A) S
  rw [ramified_infinity_trace r₀ r₁ A hU]
  have E : (∑ c∈s, fibreResidue r₀ r₁ A c (ramified c) (y c))=
      ∑ c∈(r₁*A).denom.roots.toFinset, resFinite c (r₁*A) := by
    calc
      _ = ∑ c∈s, resFinite c (r₁*A) :=
        Finset.sum_congr rfl (fun c hc => fibre_residue_trace r₀ r₁ A c _ (hy c hc))
      _ = _ := (Finset.sum_subset hs (fun c _ hc => off c hc)).symm
  rw [E]
  exact total

#print axioms sum_curve_residues

private theorem sqrt_unit {F : PowerSeries K} {z : K}
    (hz : z≠0) (h0 : F.constantCoeff=z^2) :
    ∃ U : PowerSeries K, U.constantCoeff=z ∧ U^2=F := by
  let G : K[X] := C (2*z)*X+X^2
  let g : PowerSeries K := G
  let D := F-PowerSeries.C (z^2)
  have D0 : D.constantCoeff=0 := by simp [D,h0]
  have g0 : g.constantCoeff=0 := by
    rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply]
    change PowerSeries.coeff 0 (G:PowerSeries K)=0
    rw [Polynomial.coeff_coe]
    simp [G]
  have g1 : IsUnit (g.coeff 1) := by
    change IsUnit (PowerSeries.coeff 1 (G:PowerSeries K))
    rw [Polynomial.coeff_coe]
    simpa [G,Polynomial.coeff_X_pow] using (isUnit_iff_ne_zero.mpr (mul_ne_zero (by norm_num : (2:K)≠0) hz))
  let I := g.substInvOfIsUnit g1
  let v : PowerSeries K := I.subst D
  have I0 : I.constantCoeff=0 := by simp [I]
  have v0 : PowerSeries.constantCoeff v=0 := PowerSeries.constantCoeff_subst_eq_zero D0 _ I0
  have E : g.subst v=D := by
    simp only [v]
    rw [←PowerSeries.subst_comp_subst_apply (.of_constantCoeff_zero I0) (.of_constantCoeff_zero D0),
      g.subst_substInvOfIsUnit_right g0 g1,PowerSeries.subst_X (.of_constantCoeff_zero D0)]
  have H : aeval v G=D := by
    rw [←PowerSeries.subst_coe (.of_constantCoeff_zero v0)]
    exact E
  refine ⟨PowerSeries.C z+v,by rw [map_add,PowerSeries.constantCoeff_C,v0,add_zero],?_⟩
  have Cmap (x : K) : algebraMap K (PowerSeries K) x=PowerSeries.C x := by
    change PowerSeries.C (algebraMap K K x)=_
    simp only [Algebra.algebraMap_self,RingHom.id_apply]
  simp only [G,map_add,map_mul,map_pow,aeval_C,aeval_X,D,Cmap,map_ofNat] at H
  linear_combination H

private theorem sqrt_nonzero_constant [IsAlgClosed K] (F : PowerSeries K) (h : F.constantCoeff≠0) :
    ∃ U : PowerSeries K, U.constantCoeff≠0 ∧ U^2=F := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq F.constantCoeff (by decide : 0<2)
  have zn : z≠0 := by intro E; exact h (by simp [←hz,E])
  obtain ⟨U,U0,U2⟩ := sqrt_unit zn hz.symm
  exact ⟨U, U0.symm ▸ zn,U2⟩

omit [CharZero K] in
private theorem constant_eval (g : K[X]) (c : K) :
    (aeval (PowerSeries.X+PowerSeries.C c : PowerSeries K) g).constantCoeff=g.eval c := by
  let c₀ : PowerSeries K →ₐ[K] K :=
    { PowerSeries.constantCoeff with
      commutes' := fun a => PowerSeries.constantCoeff_C a }
  have E := (Polynomial.aeval_algHom_apply c₀ (PowerSeries.X+PowerSeries.C c) g).symm
  change (aeval (PowerSeries.X+PowerSeries.C c) g).constantCoeff=
    aeval ((PowerSeries.X+PowerSeries.C c).constantCoeff) g at E
  rw [map_add,PowerSeries.constantCoeff_X,PowerSeries.constantCoeff_C,zero_add] at E
  exact E

/-- A specified nonzero ordinate provides the formal sheet over its own
coefficient field. Its sign is fixed by the constant coefficient. -/
theorem exists_chart_at_ordinate (g : K[X]) {c y : K} (yn : y≠0) (hy : y^2=g.eval c) :
    ∃ U : PowerSeries K, U.constantCoeff=y ∧ (ps U)^2=finite c (pRat g) := by
  let F := aeval (PowerSeries.X+PowerSeries.C c : PowerSeries K) g
  obtain ⟨U,constant,square⟩ := sqrt_unit yn ((constant_eval g c).trans hy.symm)
  refine ⟨U,constant,?_⟩
  change (HahnSeries.ofPowerSeries ℤ K U)^2=_
  rw [←map_pow,square,finite_poly]

/-- At x=c+t the two expansions have ordinates ±Y. -/
theorem exists_unramified_chart [IsAlgClosed K] (g : K[X]) {c : K} (h : g.eval c≠0) :
    ∃ U : PowerSeries K, U.constantCoeff≠0 ∧ (ps U)^2=finite c (pRat g) := by
  let F := aeval (PowerSeries.X+PowerSeries.C c : PowerSeries K) g
  have hF : F.constantCoeff≠0 := by simpa only [F,constant_eval] using h
  obtain ⟨U,U0,U2⟩ := sqrt_nonzero_constant F hF
  refine ⟨U,U0,?_⟩
  change (HahnSeries.ofPowerSeries ℤ K U)^2=_
  rw [←map_pow,U2,finite_poly]

/-- At a simple finite branch point, x=c+t² and y=t U(t²). -/
theorem exists_chart_at_branch (g : K[X]) {c s : K} (h : g.eval c=0)
    (sn : s≠0) (slope : s^2=g.derivative.eval c) :
    ∃ U : PowerSeries K, U.constantCoeff=s ∧
      (T*squareSubst (ps U))^2=squareSubst (finite c (pRat g)) := by
  obtain ⟨q,H⟩ := (dvd_iff_isRoot.mpr h : X-C c∣g)
  have E := congrArg (fun p : K[X] => p.derivative.eval c) H
  have qs : s^2=q.eval c := slope.trans (by simpa [derivative_mul] using E)
  obtain ⟨U,U0,U2⟩ := exists_chart_at_ordinate q sn qs
  have L : finite c (pRat (X-C c))=T := by
    change finite c (algebraMap K[X] (RatFunc K) (X-C c))=T
    simp only [map_sub,RatFunc.algebraMap_X,RatFunc.algebraMap_C,finite_X,finite_C,add_sub_cancel_right]
  have F : finite c (pRat ((X-C c)*q))=T*finite c (pRat q) := by
    calc
      _ = finite c (pRat (X-C c)*pRat q) :=
        congrArg (fun z => finite c z) (map_mul (algebraMap K[X] (RatFunc K)) (X-C c) q)
      _ = _ := (map_mul (finite c) (pRat (X-C c)) (pRat q)).trans
        (congrArg (· * finite c (pRat q)) L)
  have Q := (map_pow (squareSubst (K:=K)) (ps U) 2).symm
  refine ⟨U,U0,?_⟩
  rw [mul_pow,Q,U2,H,F,map_mul,squareSubst_T]

/-- At a simple finite branch point, x=c+t² and y=t U(t²). -/
theorem exists_ramified_chart [IsAlgClosed K] (g : K[X]) {c : K} (h : g.eval c=0)
    (simple : g.derivative.eval c≠0) :
    ∃ U : PowerSeries K, U.constantCoeff≠0 ∧
      (T*squareSubst (ps U))^2=squareSubst (finite c (pRat g)) := by
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (g.derivative.eval c) (by decide : 0<2)
  have sn : s≠0 := by intro Z; exact simple (by simp [←hs,Z])
  obtain ⟨U,U0,E⟩ := exists_chart_at_branch g h sn hs
  exact ⟨U,U0.symm ▸ sn,E⟩

/-- At infinity on a monic quintic, x=t⁻² and y=t⁻⁵ U(t²).
The constant term of U can be chosen to be 1. -/
theorem exists_infinity_chart (g : K[X]) (M : g.Monic) (deg : g.natDegree=5) :
    ∃ U : PowerSeries K, U.constantCoeff=1 ∧
      (((T:K⸨X⸩)^5)⁻¹*squareSubst (ps U))^2=squareSubst (infinity (pRat g)) := by
  let F := aeval (PowerSeries.X:PowerSeries K) g.reverse
  have F0 : F.constantCoeff=1^2 := by
    have H := constant_eval g.reverse (0:K)
    simp only [map_zero,add_zero,←coeff_zero_eq_eval_zero,coeff_zero_reverse,M.leadingCoeff] at H
    simpa only [F,one_pow] using H
  obtain ⟨U,U0,U2⟩ := sqrt_unit (by exact one_ne_zero) F0
  let t : K⸨X⸩ := T
  have tn : t≠0 := by simp [t]
  have ti : t⁻¹≠0 := inv_ne_zero tn
  letI : Invertible t⁻¹ := invertibleOfNonzero ti
  have B := eval₂_reverse_mul_pow (algebraMap K (K⸨X⸩)) t⁻¹ g
  rw [invOf_eq_inv,inv_inv,deg] at B
  change aeval t g.reverse*t⁻¹^5=aeval t⁻¹ g at B
  have C : ps F=aeval t g.reverse := by
    let j : PowerSeries K →ₐ[K] K⸨X⸩ := psAlg
    have J := (Polynomial.aeval_algHom_apply j (PowerSeries.X:PowerSeries K) g.reverse).symm
    change ps F=aeval (HahnSeries.ofPowerSeries ℤ K (PowerSeries.X:PowerSeries K)) g.reverse at J
    simpa only [t,HahnSeries.ofPowerSeries_X] using J
  have U2' : (ps U)^2=ps F := (map_pow (HahnSeries.ofPowerSeries ℤ K) U 2).symm.trans
    (congrArg (HahnSeries.ofPowerSeries ℤ K) U2)
  have Q := (map_pow (squareSubst (K:=K)) (ps U) 2).symm
  have Ep : (((T:K⸨X⸩)^5)⁻¹)^2=(((T:K⸨X⸩)^2)⁻¹)^5 := by
    rw [←inv_pow,←inv_pow,←pow_mul,←pow_mul]
  refine ⟨U,U0,?_⟩
  rw [mul_pow,Q,U2',C,infinity_poly,←B]
  simp only [t,map_mul,map_pow,map_inv₀,squareSubst_T]
  rw [Ep,mul_comm]

omit [CharZero K] in
private theorem power_series_nonzero {U : PowerSeries K} (h : U.constantCoeff≠0) :
    ps U≠0 := by
  intro Z
  exact h ((ps_coeff_zero U).symm.trans (by rw [Z,HahnSeries.coeff_zero]))

/-- The residue sum on the normalized Laurent charts of a smooth monic quintic.
Here A can in particular be a+bX. The field is taken algebraically closed
so that the scalar square roots required by the charts exist. -/
theorem exists_quintic_residue_sum [IsAlgClosed K] (g : K[X])
    (M : g.Monic) (deg : g.natDegree=5) (smooth : IsCoprime g g.derivative)
    (r₀ r₁ A : RatFunc K) (s : Finset K) (hs : (r₁*A).denom.roots.toFinset⊆s) :
    ∃ (Y : K → PowerSeries K) (U : PowerSeries K),
      (∀ c, (Y c).constantCoeff≠0 ∧
        if g.eval c=0 then (T*squareSubst (ps (Y c)))^2=squareSubst (finite c (pRat g))
        else (ps (Y c))^2=finite c (pRat g)) ∧
      (U.constantCoeff=1 ∧ (((T:K⸨X⸩)^5)⁻¹*squareSubst (ps U))^2=squareSubst (infinity (pRat g))) ∧
      (∑ c∈s, fibreResidue r₀ r₁ A c (decide (g.eval c=0)) (ps (Y c))) +
        residue (sheet (squareSubst (infinity r₀)) (squareSubst (infinity r₁))
          (squareSubst (infinity A)) (((T:K⸨X⸩)^5)⁻¹*squareSubst (ps U)) *(-2/T^3))=0 := by
  have C (c : K) : ∃ V : PowerSeries K, V.constantCoeff≠0 ∧
      if g.eval c=0 then (T*squareSubst (ps V))^2=squareSubst (finite c (pRat g))
      else (ps V)^2=finite c (pRat g) := by
    by_cases h : g.eval c=0
    · have h' : g.derivative.eval c≠0 := by
        intro Z
        obtain ⟨a,b,E⟩ := smooth
        have F := congrArg (eval c) E
        simp [h,Z] at F
      simpa only [h,if_true] using exists_ramified_chart g h h'
    · simpa only [h,if_false] using exists_unramified_chart g h
  choose Y CY using C
  obtain ⟨U,CU⟩ := exists_infinity_chart g M deg
  refine ⟨Y,U,CY,CU,?_⟩
  exact sum_curve_residues r₀ r₁ A (IsAlgClosed.splits _) s hs _
    (fun c => ps (Y c)) (fun c _ => power_series_nonzero (CY c).1)
    (power_series_nonzero (by rw [CU.1]; exact one_ne_zero))

#print axioms exists_chart_at_branch
#print axioms exists_chart_at_ordinate
#print axioms exists_quintic_residue_sum

#print axioms exists_unramified_chart
#print axioms exists_ramified_chart
#print axioms exists_infinity_chart

end
end MagicSquareCenter.MixedAbelGlobalResidue
