import MagicSquareResearch.MixedAbelTraceSupportPair
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! The global residue sum on the finite support of the principal relation. -/
namespace MagicSquareCenter.MixedAbelTraceSupport

open Polynomial MixedCantorLog MixedCantorGeometry MixedAbelRelation MixedAbelGlobalResidue
open MixedAbelSpecialization (modelPolynomial modelPolynomial_degree)
open scoped LaurentSeries Classical BigOperators

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem model_monic : (modelPolynomial K).Monic := by
  change (modelPolynomial K).leadingCoeff=1
  rw [←coeff_natDegree,modelPolynomial_degree]
  norm_num [modelPolynomial,coeff_X_pow,coeff_C_mul,coeff_X]

theorem model_smooth : IsCoprime (modelPolynomial K) (modelPolynomial K).derivative := by
  have E := curve_coprime_derivative.map (Polynomial.mapRingHom (Rat.castHom K))
  change IsCoprime (curve.map (Rat.castHom K)) (curve.derivative.map (Rat.castHom K)) at E
  simpa only [←derivative_map,curve_map] using E

/-- Apply the quintic residue theorem to the actual finite approximant over
the algebraically closed coefficient field. Its finite fibres are restricted
to the four abscissa factors of the relation. -/
theorem exists_principal_log_residue_sum [IsAlgClosed K] {x y : ℚ}
    (h : y^2=x*MixedPairHalf.D x) (atZero : Bool) (m n : ℤ)
    (f : (FractionRing Affine)ˣ)
    (rel : anchor^n*toPrincipalIdeal Affine (FractionRing Affine) f=(diskDivisor h atZero)^m)
    (c : Kˣ) (N : ℕ) (A : K[X]) :
    let g := modelPolynomial K
    let W := logApprox (f : FractionRing Affine) c N
    let s := (supportOver K x).roots.toFinset
    ∃ (Y : K → PowerSeries K) (U : PowerSeries K),
      (∀ a, (Y a).constantCoeff≠0 ∧
        if g.eval a=0 then (T*squareSubst (ps (Y a)))^2=squareSubst (finite a (pRat g))
        else (ps (Y a))^2=finite a (pRat g)) ∧
      (U.constantCoeff=1 ∧ (((T:K⸨X⸩)^5)⁻¹*squareSubst (ps U))^2=squareSubst (infinity (pRat g))) ∧
      (∑ a∈s, fibreResidue W.re W.im (pRat A) a (decide (g.eval a=0)) (ps (Y a))) +
        residue (sheet (squareSubst (infinity W.re)) (squareSubst (infinity W.im))
          (squareSubst (infinity (pRat A))) (((T:K⸨X⸩)^5)⁻¹*squareSubst (ps U)) *(-2/T^3))=0 := by
  exact exists_quintic_residue_sum (modelPolynomial K) model_monic (modelPolynomial_degree K)
    model_smooth _ _ _ _ (logApprox_trace_roots h atZero m n f rel c N A)

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

abbrev SevenClosure := AlgebraicClosure ℚ_[7]

/-- The coefficient-field instance used by the seven-adic reciprocity argument. -/
theorem exists_seven_log_residue_sum {x y : ℚ}
    (h : y^2=x*MixedPairHalf.D x) (atZero : Bool) (m n : ℤ)
    (f : (FractionRing Affine)ˣ)
    (rel : anchor^n*toPrincipalIdeal Affine (FractionRing Affine) f=(diskDivisor h atZero)^m)
    (c : SevenClosureˣ) (N : ℕ) (a b : SevenClosure) :
    let g := modelPolynomial SevenClosure
    let W := logApprox (f : FractionRing Affine) c N
    let s := (supportOver SevenClosure x).roots.toFinset
    ∃ (Y : SevenClosure → PowerSeries SevenClosure) (U : PowerSeries SevenClosure),
      (∀ a, (Y a).constantCoeff≠0 ∧
        if g.eval a=0 then (T*squareSubst (ps (Y a)))^2=squareSubst (finite a (pRat g))
        else (ps (Y a))^2=finite a (pRat g)) ∧
      (U.constantCoeff=1 ∧ (((T:SevenClosure⸨X⸩)^5)⁻¹*squareSubst (ps U))^2=squareSubst (infinity (pRat g))) ∧
      (∑ t∈s, fibreResidue W.re W.im (pRat (C a+C b*X)) t (decide (g.eval t=0)) (ps (Y t))) +
        residue (sheet (squareSubst (infinity W.re)) (squareSubst (infinity W.im))
          (squareSubst (infinity (pRat (C a+C b*X)))) (((T:SevenClosure⸨X⸩)^5)⁻¹*squareSubst (ps U)) *(-2/T^3))=0 :=
  exists_principal_log_residue_sum h atZero m n f rel c N (C a+C b*X)

#print axioms exists_principal_log_residue_sum
#print axioms exists_seven_log_residue_sum

end
end MagicSquareCenter.MixedAbelTraceSupport

