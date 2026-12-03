import MagicSquareResearch.AllDepthDoublePairScales
import MagicSquareResearch.MixedGenusTwoComplete

/-! The unconditional double-pair obstruction for the original Gaussian words. -/
namespace MagicSquareCenter.AllDepthDoublePair

open ThreePrimeResidual GlobalQuartet SquarefreeDoublePair

theorem no_double_pair_all_scales
    {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} {e : ℕ} (lines : Lines g s) (center : g 1 1 = (e : ℤ)^2)
    (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    (w : Fin 4 → G) (wn : ∀ j, (w j).norm.natAbs = e^2)
    (fit : ∀ j, |offset (w j)| = |directions (g 0 0 - g 1 1) (g 0 2 - g 1 1) j|)
    (σ : Equiv.Perm (Fin 4)) (sg : Fin 4 → Bool)
    {k : ℤ} (kn : k ≠ 0) {r : ℕ} (rpos : 0 < r) :
    (∏ j, gaussPhase (w j) ^ (k * exponent σ sg j))^r ≠ 1 :=
  no_double_pair_of_lines MixedGenusTwo.disk_uniqueness lines center distinct sq w wn fit σ sg kn rpos

#print axioms no_double_pair_all_scales

end MagicSquareCenter.AllDepthDoublePair
