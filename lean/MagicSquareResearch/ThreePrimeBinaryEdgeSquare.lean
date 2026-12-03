import MagicSquareResearch.ThreePrimeBinarySquare
import MagicSquareResearch.ThreePrimeBinaryEdgeAlignment
import MagicSquareResearch.ThreePrimeBinaryEdgePhase

/-! Attach the correlated 211/211 obstruction to the original primitive square. -/
namespace ThreePrimeResidual.Physical.Binary
open MagicSquareCenter

theorem two_full_edge_excluded {A : Fin 3 → G} (B : Blocks A) {m x y : ℤ}
    (distinct : (grid m x y).Injective2) (fit : Fits (namedWord 16 A) x y) : False := by
  obtain ⟨x',y',μ,h,q₁,q₂,μ0,h0,_,_,bound⟩ := two_quotients (n:=16) (by decide) (by decide) B distinct fit
  have nz := (MagicNumbers.magnitudes_of_fits distinct fit).1
  obtain ⟨a,b,c,d,sa,sb,sc,sd,E,F⟩ := edge_alignment B q₁ q₂ nz
  have axes (i : Fin 3) := EFEComposite.pow_off_axes (B.primitive i) (B.odd i) (B.big i) (show 0<4 by decide)
  have non (i : Fin 3) : (A i)^4≠0 := by intro eq; have h := (axes i).1; simp [eq] at h
  have eight (i : Fin 3) := fourth_eight (A i) (B.odd i)
  apply edge_phase_excluded (D:=(normZ (A 2))^2) (sq_pos_of_pos (by have := B.big 2; omega))
    (non 0) (non 1) (by rw [normZ_pow]; ring) (axes 2).2 (eight 0).1 (eight 1).1 (eight 2).1
    (by simpa only [Int.cast_pow] using (eight 2).2) sa sb sc sd
    (abs_pos.mpr (mul_ne_zero μ0 h0)) (by simpa using bound)
  · simpa only [Int.cast_pow] using E
  · simpa only [Int.cast_pow] using F

def three_remaining : List (Fin 28) := [14,15,17]

theorem square_alternative_three {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} (lines : Lines g s)
    (prim : Primitive g) (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    {e p q r : ℕ} (center : g 1 1=(e:ℤ)^2) (he : e=p^2*q*r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r) :
    let x := g 0 0-g 1 1
    let y := g 0 2-g 1 1
    Nonempty (CertifiedSquare p q r x y) ∨ ∃ n ∈ three_remaining, RealizesClass n p q r x y := by
  rcases square_alternative lines prim distinct sq center he hp hq hr pq pr qr with done|⟨n,mem,H⟩
  · exact Or.inl done
  · have cases' : ∀ n : Fin 28, n∈remaining → n∈three_remaining ∨ n=16 := by decide
    rcases cases' n mem with keep|rfl
    · exact Or.inr ⟨n,keep,H⟩
    · obtain ⟨A,_,B,_,fit⟩ := H
      exact (two_full_edge_excluded B (((lines_iff g s).mp lines).2 ▸ distinct) fit).elim

theorem square_named_of_three_exclusions {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} (lines : Lines g s)
    (prim : Primitive g) (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    {e p q r : ℕ} (center : g 1 1=(e:ℤ)^2) (he : e=p^2*q*r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (no_three : ∀ n ∈ three_remaining, ¬RealizesClass n p q r (g 0 0-g 1 1) (g 0 2-g 1 1)) :
    Nonempty (CertifiedSquare p q r (g 0 0-g 1 1) (g 0 2-g 1 1)) :=
  (square_alternative_three lines prim distinct sq center he hp hq hr pq pr qr).resolve_right
    (fun ⟨n,hn,H⟩ => no_three n hn H)

#print axioms two_full_edge_excluded
#print axioms square_alternative_three
#print axioms square_named_of_three_exclusions
end ThreePrimeResidual.Physical.Binary
