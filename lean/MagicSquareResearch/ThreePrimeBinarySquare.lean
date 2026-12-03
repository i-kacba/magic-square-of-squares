import MagicSquareResearch.ThreePrimeBinaryCertificate
import MagicSquareResearch.ThreePrimeBinaryEndpoint
import MagicSquareResearch.ThreePrimeBinaryFamily
import MagicSquareResearch.ThreePrimeBinaryTriangle
import MagicSquareResearch.ThreePrimeBinaryDoubleTriangle
import MagicSquareResearch.ThreePrimeBinaryDeletions

/-! The physical statement, retaining the attachment of the three prime powers to the rows. -/
namespace ThreePrimeResidual.Physical.Binary
open MagicSquareCenter

def remaining : List (Fin 28) := [14,15,16,17]

theorem class_in_four {n : Fin 28} {A : Fin 3 → G} (B : Blocks A) {m x y : ℤ}
    (distinct : (grid m x y).Injective2) (fit : Fits (namedWord n A) x y) : n∈remaining := by
  have L := MagicNumbers.layout_of_fits fit
  have nz := (MagicNumbers.magnitudes_of_fits distinct fit).1
  have cases' : ∀ n : Fin 28, n∈remaining ∨ n∈midpointNames ∨ n∈endpointNames ∨ n=3 ∨ n=5 ∨ 18≤n.val := by decide
  rcases cases' n with mem|mid|ep|rfl|rfl|ten
  · exact mem
  · exact (nine_excluded n mid B L).elim
  · exact (three_endpoint_excluded n ep B L).elim
  · exact (triangle_excluded B L nz).elim
  · exact (double_triangle_excluded B L (nz 0)).elim
  · exact (ten_excluded n ten B L).elim

/-- Every residual class is named, and the two corrected forms retain either
physical assignment of the first and second row blocks. -/
theorem square_alternative {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} (lines : Lines g s)
    (prim : Primitive g) (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    {e p q r : ℕ} (center : g 1 1=(e:ℤ)^2) (he : e=p^2*q*r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r) :
    let x := g 0 0-g 1 1
    let y := g 0 2-g 1 1
    Nonempty (CertifiedSquare p q r x y) ∨ ∃ n ∈ remaining, RealizesClass n p q r x y := by
  let x := g 0 0-g 1 1
  let y := g 0 2-g 1 1
  have norm : g=grid ((e:ℤ)^2) x y := by
    calc g=grid (g 1 1) x y := ((lines_iff g s).mp lines).2
         _=grid ((e:ℤ)^2) x y := by rw [center]
  by_cases bin : BalancedExtremeRealization p q r x y
  · right
    obtain ⟨n,H⟩ := grid_binary_named he hp hq hr pq pr qr (norm ▸ prim) (norm ▸ distinct) (norm ▸ sq) bin
    refine ⟨n,?_,H⟩
    obtain ⟨A,h,B,_,fit⟩ := H
    exact class_in_four B (norm ▸ distinct) fit
  · exact Or.inl (primitive_square_named lines prim distinct sq center he hp hq hr pq pr qr bin)

/-- The outstanding hypothesis asks for exclusions only for these four
named forms with the given square's norms and its physical corner offsets. -/
theorem square_named_of_four_exclusions {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} (lines : Lines g s)
    (prim : Primitive g) (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    {e p q r : ℕ} (center : g 1 1=(e:ℤ)^2) (he : e=p^2*q*r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (no_four : ∀ n ∈ remaining, ¬RealizesClass n p q r (g 0 0-g 1 1) (g 0 2-g 1 1)) :
    Nonempty (CertifiedSquare p q r (g 0 0-g 1 1) (g 0 2-g 1 1)) :=
  (square_alternative lines prim distinct sq center he hp hq hr pq pr qr).resolve_right
    (fun ⟨n,hn,H⟩ => no_four n hn H)

#print axioms square_alternative
#print axioms square_named_of_four_exclusions
end ThreePrimeResidual.Physical.Binary
