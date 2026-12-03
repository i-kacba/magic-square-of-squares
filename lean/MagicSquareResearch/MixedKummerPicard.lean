import MagicSquareResearch.MixedMumfordNormalUnique
import MagicSquareResearch.MixedHalvingConicCharts
import MagicSquareResearch.MixedHalvingPoint

/-! The canonical Mumford chart and its halving criterion in the affine class group. -/
namespace MagicSquareCenter.MixedKummerPicard

open MixedCantorLog MixedCantorGeometry MixedMumfordNormal
open MixedKummerReal (mumfordValue)
noncomputable section

def reducedChart (G : AffinePicard) : Chart :=
  (exists_unique_reduced G).exists.choose

private theorem spec (G : AffinePicard) :
    (reducedChart G).u.natDegree≤2 ∧
      ∃ s : Semi (reducedChart G), semiClass (reducedChart G) s=G :=
  (exists_unique_reduced G).exists.choose_spec

theorem chart_of_semi {A : Chart} (s : Semi A) (d : A.u.natDegree≤2) :
    reducedChart (semiClass A s)=A :=
  (exists_unique_reduced _).unique (spec _) ⟨d,s,rfl⟩

theorem chart_of_valid {A : Chart} (v : Valid A) : reducedChart (classOf A)=A := by
  rw [←semiClass_of_valid (semi_of_valid v) v]
  exact chart_of_semi _ v.2.2.1

theorem chart_zero : reducedChart 0=emptyChart := by
  rw [←semiClass_of_u_eq_one emptyChart_semi rfl]
  exact chart_of_semi _ (by simp [emptyChart])

theorem chart_cases (G : AffinePicard) :
    Valid (reducedChart G) ∨ reducedChart G=emptyChart := by
  rcases zero_or_valid_chart G with rfl|⟨A,v,rfl⟩
  · exact Or.inr chart_zero
  · exact Or.inl (by rw [chart_of_valid v]; exact v)

theorem class_chart (G : AffinePicard) : classOf (reducedChart G)=G := by
  rcases zero_or_valid_chart G with rfl|⟨A,v,rfl⟩
  · rw [chart_zero]
    simp [classOf,Valid,emptyChart]
  · rw [chart_of_valid v]

theorem chart_halves (G : AffinePicard) (square : IsSquare (mumfordValue (reducedChart G).u)) :
    ∃ B : AffinePicard, G=2 • B := by
  rcases zero_or_valid_chart G with rfl|⟨A,v,rfl⟩
  · exact ⟨0,by simp⟩
  rw [chart_of_valid v] at square
  by_cases one : A.u.natDegree=1
  · obtain ⟨B,_,eq⟩ := MixedHalvingPoint.linear_chart_double v one square
    exact ⟨classOf B,eq⟩
  · have two : A.u.natDegree=2 := by have := v.2.1; have := v.2.2.1; omega
    obtain ⟨B,_,eq⟩ := MixedHalvingConic.quadratic_chart_double v two square
    exact ⟨classOf B,eq⟩

#print axioms chart_halves
#print axioms class_chart
end
end MagicSquareCenter.MixedKummerPicard
