import MagicSquareResearch.Edge01AbelPoint
import MagicSquareResearch.MixedAbelGlobalResidueCharts

/-! The generic quintic residue sum applies to the monic scaling of 01. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel

open Edge01SquareDisk Polynomial
open MagicSquareCenter.MixedAbelGlobalResidue
open scoped LaurentSeries Classical BigOperators
noncomputable section

def monicModel (K : Type*) [CommRing K] : K[X] :=
  X*(X^2-C ((462:K)^2*105))*(X^2-C ((240:K)^2*385))

theorem scaled_model {K : Type*} [CommRing K] (x : K) :
    (monicModel K).eval (4620*x)=4620^4*(curvePolynomial K).eval x := by
  rw [eval_curvePolynomial]
  simp only [monicModel,eval_mul,eval_sub,eval_pow,eval_X,eval_C]
  ring

private theorem coprime_X_quadratic {K : Type*} [Field K] {a : K} (an : a≠0) :
    IsCoprime (X:K[X]) (X^2-C a) := by
  refine ⟨C a⁻¹*X,-C a⁻¹,?_⟩
  calc
    _ = C a⁻¹*C a := by ring
    _ = 1 := by rw [←map_mul,inv_mul_cancel₀ an,map_one]

theorem monicModel_monic (K : Type*) [Field K] : (monicModel K).Monic := by
  unfold monicModel
  exact (monic_X.mul (monic_X_pow_sub_C _ (by decide))).mul (monic_X_pow_sub_C _ (by decide))

theorem monicModel_degree (K : Type*) [Field K] : (monicModel K).natDegree=5 := by
  unfold monicModel
  rw [natDegree_mul (monic_X.mul (monic_X_pow_sub_C _ (by decide))).ne_zero
    (monic_X_pow_sub_C _ (by decide)).ne_zero,
    natDegree_mul X_ne_zero (monic_X_pow_sub_C _ (by decide)).ne_zero,
    natDegree_X,natDegree_X_pow_sub_C,natDegree_X_pow_sub_C]

theorem monicModel_smooth (K : Type*) [Field K] [CharZero K] :
    IsCoprime (monicModel K) (monicModel K).derivative := by
  let a : K := (462:K)^2*105
  let b : K := (240:K)^2*385
  have an : a≠0 := by norm_num [a]
  have bn : b≠0 := by norm_num [b]
  have diff : b-a≠0 := by norm_num [a,b]
  let U : K[X] := X^2-C a
  let V : K[X] := X^2-C b
  have SU : U.Separable := separable_X_pow_sub_C a (by norm_num : ((2:ℕ):K)≠0) an
  have SV : V.Separable := separable_X_pow_sub_C b (by norm_num : ((2:ℕ):K)≠0) bn
  have UV : IsCoprime U V := by
    refine ⟨C (b-a)⁻¹,-C (b-a)⁻¹,?_⟩
    calc
      _ = C (b-a)⁻¹*(C b-C a) := by dsimp [U,V]; ring
      _ = 1 := by rw [←map_sub,←map_mul,inv_mul_cancel₀ diff,map_one]
  exact ((separable_X.mul SU (coprime_X_quadratic an)).mul SV
    ((coprime_X_quadratic bn).mul_left UV))

/-- The rational differential with numerator r₀+r₁Y and weight A on the
scaled model has total residue zero on its normalized Laurent charts. -/
theorem scaled_residue_sum {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (r₀ r₁ A : RatFunc K) (s : Finset K)
    (hs : (r₁*A).denom.roots.toFinset⊆s) :
    ∃ (Y : K → PowerSeries K) (U : PowerSeries K),
      (∀ c, (Y c).constantCoeff≠0 ∧
        if (monicModel K).eval c=0 then
          ((T : K⸨X⸩)*squareSubst (ps (Y c)))^2=squareSubst (finite c (pRat (monicModel K)))
        else (ps (Y c))^2=finite c (pRat (monicModel K))) ∧
      (U.constantCoeff=1 ∧ (((T:K⸨X⸩)^5)⁻¹*squareSubst (ps U))^2=
        squareSubst (infinity (pRat (monicModel K)))) ∧
      (∑ c∈s, fibreResidue r₀ r₁ A c (decide ((monicModel K).eval c=0)) (ps (Y c))) +
        residue (sheet (squareSubst (infinity r₀)) (squareSubst (infinity r₁))
          (squareSubst (infinity A)) (((T:K⸨X⸩)^5)⁻¹*squareSubst U) *(-2/(T:K⸨X⸩)^3))=0 := by
  exact exists_quintic_residue_sum _ (monicModel_monic K) (monicModel_degree K)
    (monicModel_smooth K) r₀ r₁ A s hs

#print axioms scaled_model
#print axioms monicModel_smooth
#print axioms scaled_residue_sum

end
end MagicSquares.Witness.EdgeSieve.Edge01Abel

