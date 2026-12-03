import MagicSquareResearch.FourPrimeSquarefreeSquare
import MagicSquareResearch.CenterPrimeLocalCriterion

/-! A center passing the older balance and local unit tests but excluded by the new bound. -/
namespace ThreePrimeResidual.Physical.Binary.FourPrime
open MagicSquareCenter

def exampleRoot : ℕ := 65557*29*37*41

private theorem exampleSupport : Support exampleRoot ![65557,29,37,41] := by
  apply support_four <;> norm_num

/-- All four primes allow all-unit local data. The largest lies strictly
below the old sqrt(3) balance threshold, but exceeds sqrt(2) times the rest. -/
theorem example_tests :
    (∃ B, PrimeSlopes.LocalGrid exampleRoot B) ∧
    2*(29*37*41 : ℕ)^2 ≤ 65557^2 ∧ 65557^2 < 3*(29*37*41 : ℕ)^2 := by
  have H := exampleSupport
  refine ⟨(PrimeSlopes.exists_local_grid_iff (e:=exampleRoot) (by decide)).2 ?_,by decide,by decide⟩
  intro t ht
  obtain ⟨prime,div,_⟩ := Nat.mem_primeFactors.mp ht
  rw [H.center] at div
  obtain ⟨i,_,d⟩ := (prime.prime.dvd_finsetProd_iff _).mp div
  rw [(Nat.prime_dvd_prime_iff_eq prime (H.prime i)).mp d]
  fin_cases i <;> decide

theorem example_square_excluded {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} (lines : Lines g s)
    (prim : Primitive g) (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j)) :
    g 1 1≠(exampleRoot:ℤ)^2 := by
  apply excluded_five_mod_eight lines prim distinct sq (p:=65557) (q:=29) (r:=37) (s:=41) <;> norm_num

#print axioms example_tests
#print axioms example_square_excluded
end ThreePrimeResidual.Physical.Binary.FourPrime
