import MagicSquareResearch.MixedDyadicMumfordSpan
import MagicSquareResearch.MixedKummerLocalMask

/-! The local membership premise for every rational reduced Mumford chart. -/
namespace MagicSquareCenter.MixedDyadicMumfordSpan
open MixedDyadicDivisors MixedKummerReal MixedKummerNorm Polynomial
noncomputable section

/-- A single mask works in both fields for every rational reduced Mumford chart. -/
theorem localRowsContain_all (f : Factors) {u v : ℚ[X]} (M : u.Monic) (deg : u.natDegree≤2)
    (divides : u∣MixedKummerReal.curve ℚ-v^2) : ∃ l, localRowsContain f u l := by
  obtain ⟨m,q,nq,E,_⟩ := mumford_global_mask M deg divides
  exact localRows_of_unit_mask f (mumford_last_bit M deg divides m nq E) nq E

#print axioms localRowsContain_all
end
end MagicSquareCenter.MixedDyadicMumfordSpan
