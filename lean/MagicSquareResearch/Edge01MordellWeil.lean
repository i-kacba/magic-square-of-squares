import MagicSquareResearch.Edge01MordellWeilFinite
import MagicSquareResearch.Edge01MordellWeilWeakSupport

/-! Unconditional finite generation from the proven good-place evaluation theorem. -/
namespace MagicSquares.Witness.EdgeSieve.Edge01MordellWeil

open IsDedekindDomain NumberField FractionalIdeal Edge01SelmerImage Edge01Abel Edge01SelmerRank
open MagicSquareCenter.MixedDyadicDivisors (SquareClasses squareClass)
open scoped NumberField nonZeroDivisors
noncomputable section

namespace Weak
variable {K : Type*} [Field K] [NumberField K]
local notation "R" => 𝓞 K
local notation "Pr" => HeightOneSpectrum R

theorem finite_bad : {v : Pr | ¬GoodPlace v}.Finite := by
  let m : R := 2*3*5*7*11*17
  have n : m≠0 := by norm_num [m]
  have finite := Ideal.finite_factors (I:=Ideal.span {m}) (fun z => n (Ideal.span_singleton_eq_bot.mp z))
  apply finite.subset
  intro v bad
  apply Ideal.dvd_span_singleton.mpr
  have prime := v.isPrime
  change ¬GoodPlace v at bad
  unfold GoodPlace at bad
  simpa only [m,prime.mul_mem_iff_mem_or_mem,or_assoc] using
    (show (2:R) ∈ v.asIdeal ∨ (3:R) ∈ v.asIdeal ∨ (5:R) ∈ v.asIdeal ∨
      (7:R) ∈ v.asIdeal ∨ (11:R) ∈ v.asIdeal ∨ (17:R) ∈ v.asIdeal from by tauto)

theorem supported_of_good (c : SquareClasses K) (h : UnramifiedAtGoodPlaces (Additive.ofMul c))
    (v : Pr) (good : GoodPlace v) : parity c v=0 := by
  let r := integerRep c
  have rn : r≠0 := by intro z; exact rep_nonzero c (by change algebraMap R K r=0; rw [z,map_zero])
  have e := even_good_valuation h v good (rep_nonzero c) (congrArg Additive.ofMul (rep_class c))
  change Even (WithZero.log (v.valuation K (algebraMap R K r))) at e
  rw [v.valuation_of_algebraMap,v.intValuation_if_neg rn,WithZero.log_exp] at e
  unfold parity
  rw [coe_toPrincipalIdeal]
  change count K v (spanSingleton R⁰ (algebraMap R K r))%2=0
  rw [←coeIdeal_span_singleton,count_coe K _ (fun z => rn (Ideal.span_singleton_eq_bot.mp z))]
  obtain ⟨k,hk⟩ := e
  omega

theorem finite_unramified (K : Type*) [Field K] [NumberField K] :
    {c : Additive (SquareClasses K) | UnramifiedAtGoodPlaces c}.Finite := by
  let S := {v : HeightOneSpectrum (𝓞 K) | ¬ GoodPlace v}
  apply ((finite_supported S finite_bad).image Additive.ofMul).subset
  intro c hc
  refine ⟨c.toMul,fun v h => supported_of_good c.toMul hc v (by simpa [S] using h),rfl⟩
end Weak

private theorem quadraticNumberField (n : ℕ) : NumberField (QuadraticField n) := by
  let _ : Module.Finite ℚ (QuadraticField n) := (quadraticPowerBasis n).finite
  exact NumberField.of_module_finite ℚ (QuadraticField n)

attribute [local instance] quadraticNumberField

/-- Finiteness of the actual evaluation image, without a list of representatives. -/
theorem finite_etale_image : (Set.range etaleEvaluation).Finite := by
  apply ((Weak.finite_unramified ℚ).prod
    ((Weak.finite_unramified (QuadraticField 105)).prod
      (Weak.finite_unramified (QuadraticField 385)))).subset
  rintro _ ⟨G,rfl⟩
  exact etaleEvaluation_good G

theorem finite_generation : AddGroup.FG DivisorClass :=
  fg_of_finite_image finite_etale_image

theorem finite_two_quotient : Finite (DivisorClass ⧸ doubles DivisorClass) := by
  let _ := doubles_finiteIndex_of_finite_image finite_etale_image
  infer_instance

/-- The one remaining numerical bound takes its cardinality on a proved finite type. -/
theorem edge_collision_of_card_le_eight (bound : Nat.card (Set.range etaleEvaluation)≤8)
    {v : ℚ} (hl : -25<v) (hu : v<25) (hs : SmoothEdge.SixSquares v) : v^2=576 := by
  classical
  let _ := finite_etale_image.fintype
  have size : Fintype.card (Set.range etaleEvaluation)≤Fintype.card (Fin 8) := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using bound
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
  let _ : Nonempty (Set.range etaleEvaluation) := ⟨⟨etaleEvaluation 0,0,rfl⟩⟩
  let value (i : Fin 8) := (Function.invFun e i).val
  apply edge_collision_of_eight_values value _ hl hu hs
  intro G
  let x : Set.range etaleEvaluation := ⟨etaleEvaluation G,G,rfl⟩
  exact ⟨e x,congrArg Subtype.val (Function.leftInverse_invFun e.injective x)⟩

#print axioms Weak.finite_unramified
#print axioms finite_etale_image
#print axioms finite_generation
#print axioms finite_two_quotient
#print axioms edge_collision_of_card_le_eight
end
end MagicSquares.Witness.EdgeSieve.Edge01MordellWeil
