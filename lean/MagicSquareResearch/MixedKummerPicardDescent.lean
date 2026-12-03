import MagicSquareResearch.MixedKummerPicard
import MagicSquareResearch.MixedCantorGeneral
import MagicSquareResearch.MixedKummerCharts
import MagicSquareResearch.MixedDyadicMumfordSpanRows

/-! The four-coset descent in the actual affine ideal class group. -/
namespace MagicSquareCenter.MixedKummerPicard
open MixedCantorLog MixedCantorGeometry MixedMumfordNormal MixedKummerNorm
open MixedDyadicDivisors (Factors)
open MixedCantorGeneral (Reduced neutral)
noncomputable section

theorem reduced_facts {A : Chart} (H : Reduced A) :
    A.u.Monic ∧ A.u.natDegree≤2 ∧ A.u∣MixedKummerReal.curve ℚ-A.v^2 := by
  rcases H with h|rfl
  · rw [MixedHalvingConic.curve_eq_cantor]
    exact ⟨h.1,h.2.2.1,h.2.2.2.2⟩
  · simp [neutral]

theorem chart_reduced (x : AffinePicard) : Reduced (reducedChart x) := chart_cases x

private theorem recover {A : Chart} (h : Reduced A) : reducedChart (classOf A)=A := by
  rcases h with v|rfl
  · exact chart_of_valid v
  · have eq : classOf neutral=0 := by simp [classOf,Valid,neutral]
    rw [eq]
    exact chart_zero

theorem chart_sum (x y : AffinePicard) :
    MixedKummerAddition.CantorOutput (reducedChart x).u (reducedChart x).v
      (reducedChart y).u (reducedChart y).v (reducedChart (x+y)).u := by
  obtain ⟨A,h,E,O⟩ := MixedCantorGeneral.exists_reduced_sum (chart_reduced x) (chart_reduced y)
  rw [class_chart,class_chart] at E
  rw [←E,recover h]
  exact O

/-- Complete descent data on the affine ideal class group of the rational curve. -/
def affineKummer : MixedDescentImage.KummerData AffinePicard (classOf branch) (classOf seed) := by
  let f := Classical.choice MixedDyadicDivisors.exact_factors
  refine kummerDataOfCharts f reducedChart (fun x => reduced_facts (chart_reduced x))
    (chart_of_valid branch_valid) (chart_of_valid seed_valid) chart_sum ?_ chart_halves
  intro x
  obtain ⟨M,deg,divides⟩ := reduced_facts (chart_reduced x)
  exact MixedDyadicMumfordSpan.localRowsContain_all f M deg divides

theorem affine_four_cosets (x : AffinePicard) :
    ∃ z, x=2 • z ∨ x=classOf branch+2 • z ∨ x=classOf seed+2 • z ∨
      x=(classOf branch+classOf seed)+2 • z :=
  MixedDescentImage.four_cosets affineKummer x

#print axioms chart_sum
#print axioms affineKummer
#print axioms affine_four_cosets
end
end MagicSquareCenter.MixedKummerPicard
