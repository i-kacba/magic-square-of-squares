import MagicSquareResearch.EFERungeAll
import MagicSquareResearch.ThreePrimeBinaryCornerMixed
import MagicSquareResearch.ThreePrimeBinaryCornerSquare
import MagicSquareResearch.ThreePrimeBinaryLast
import MagicSquareResearch.ThreePrimeLedgerLate

/-! The three remaining named cases for a primitive square with center root p²qr. -/
namespace ThreePrimeResidual.Physical
open MagicSquareCenter Audit

theorem primitive_square_remaining_cases {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} (lines : Lines g s)
    (prim : Primitive g) (inj : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    {e p q r : ℕ} (center : g 1 1=(e:ℤ)^2) (he : e=p^2*q*r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r) :
    let x := g 0 0-g 1 1
    let y := g 0 2-g 1 1
    ∃ (S : CertifiedSquare p q r x y), S.key∈([339,357,855] : List ℕ) := by
  rcases EFERunge.primitive_square_remaining lines prim inj sq center he hp hq hr pq pr qr with ⟨n,M,H⟩|⟨S,t,M,K,_⟩
  · have cases' : ∀ i : Fin 28, i∈Binary.three_remaining → i=14 ∨ i=15 ∨ i=17 := by decide
    have distinct := ((lines_iff g s).mp lines).2 ▸ inj
    rcases cases' n M with rfl|rfl|rfl
    · obtain ⟨A,_,B,_,fit⟩ := H
      exact (Binary.two_full_corner_excluded B distinct fit).elim
    · obtain ⟨A,_,B,_,fit⟩ := H
      exact (Binary.corner_mixed_excluded B distinct fit).elim
    · exact (Binary.last_excluded hp hq hr distinct H).elim
  · have T := remainingAfterStages_of_square lines prim sq center he hp hq hr pq pr qr S M K
    exact ⟨S,K ▸ List.contains_iff_mem.mp (List.all_eq_true.mp remainingAfterStages_keys t T)⟩

#print axioms primitive_square_remaining_cases
end ThreePrimeResidual.Physical
