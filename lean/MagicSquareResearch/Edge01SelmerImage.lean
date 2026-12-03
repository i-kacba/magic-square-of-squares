import MagicSquareResearch.Edge01SelmerImageMumford
import MagicSquareResearch.Edge01SelmerRankHalfField

/-! The actual étale evaluation lands in the global square classes
unramified outside the six rational primes used by FullTwo. -/
namespace MagicSquares.Witness.EdgeSieve.Edge01SelmerImage

open Polynomial IsDedekindDomain NumberField Edge01Abel Edge01Abel.Cantor Edge01SelmerRank
open MagicSquareCenter.MixedDyadicDivisors (SquareClasses squareClass)
open scoped NumberField
noncomputable section

variable {K : Type*} [Field K] [NumberField K]

/-- Every representative has even valuation at every good finite place. -/
def UnramifiedAtGoodPlaces (c : Additive (SquareClasses K)) : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 K)), GoodPlace v → ∀ (x : K) (xn : x≠0),
    Additive.ofMul (squareClass x xn)=c → IsSquare (v.valuation K x)

theorem even_good_valuation {c : Additive (SquareClasses K)}
    (h : UnramifiedAtGoodPlaces c) (v : HeightOneSpectrum (𝓞 K)) (good : GoodPlace v)
    {x : K} (xn : x≠0) (repr : Additive.ofMul (squareClass x xn)=c) :
    Even (WithZero.log (v.valuation K x)) := by
  obtain ⟨s,hs⟩ := (h v good x xn repr).exists_sq
  refine ⟨WithZero.log s,?_⟩
  rw [hs,WithZero.log_pow,two_nsmul]

private theorem valuation_of_same_class (v : HeightOneSpectrum (𝓞 K)) {x y : K}
    (xn : x≠0) (yn : y≠0) (h : squareClass x xn=squareClass y yn)
    (hy : IsSquare (v.valuation K y)) : IsSquare (v.valuation K x) := by
  let a := Units.mk0 x xn
  let b := Units.mk0 y yn
  change ((a : Kˣ ⧸ (powMonoidHom (α:=Kˣ) 2).range))=b at h
  obtain ⟨s,S⟩ := (QuotientGroup.eq_iff_div_mem).mp h
  have E := congrArg (fun u : Kˣ => (u:K)) S
  rw [Units.val_div_eq_div_val] at E
  change (s:K)^2=x/y at E
  have X : x=y*(s:K)^2 := by
    exact ((div_eq_iff yn).mp E.symm).trans (mul_comm _ _)
  rw [X,map_mul,map_pow]
  exact hy.mul ((isSquare_iff_exists_sq _).mpr ⟨_,rfl⟩)

/-- The restriction holds on the actual divisor-class map, independently
of which chart is chosen to compute it. -/
theorem branchKummer_good (θ : K)
    (root : ((monicModel ℚ).map (algebraMap ℚ K)).eval θ=0) (G : DivisorClass) :
    UnramifiedAtGoodPlaces (branchKummer θ root G) := by
  intro v good x xn h
  obtain ⟨A,hA⟩ := exists_chart G
  rw [←hA,branchKummer_on_chart] at h
  exact valuation_of_same_class v xn _ (congrArg Additive.toMul h) (chart_value v good root A)

private theorem quadraticNumberField (n : ℕ) : NumberField (QuadraticField n) := by
  let _ : Module.Finite ℚ (QuadraticField n) := (quadraticPowerBasis n).finite
  exact NumberField.of_module_finite ℚ (QuadraticField n)

attribute [local instance] quadraticNumberField

/-- All three components of the exact 24/25 étale evaluation have even
valuations at every prime ideal outside the FullTwo support. -/
theorem etaleEvaluation_good (G : DivisorClass) :
    UnramifiedAtGoodPlaces (etaleEvaluation G).1 ∧
    UnramifiedAtGoodPlaces (etaleEvaluation G).2.1 ∧
    UnramifiedAtGoodPlaces (etaleEvaluation G).2.2 := by
  exact ⟨branchKummer_good _ _ G,branchKummer_good _ _ G,branchKummer_good _ _ G⟩

#print axioms even_good_valuation
#print axioms branchKummer_good
#print axioms etaleEvaluation_good
end
end MagicSquares.Witness.EdgeSieve.Edge01SelmerImage

