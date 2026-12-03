import MagicSquareResearch.EFERungeReduction
import MagicSquareResearch.EFERungeACFibersExclusion
import MagicSquareResearch.EFERungeBDElimination

/-! The four physical EFE cases with no height or orientation restriction. -/
namespace ThreePrimeResidual.EFERunge

open MagicSquareCenter Audit Physical

theorem primitive_grid_avoids_four {e p q r : ℕ} (he : e=p^2*q*r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pr : p≠r) {x y : ℤ}
    (prim : Primitive (grid ((e:ℤ)^2) x y)) (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) x y i j))
    (m : EFEExceptional.Matrix) {a b c : G} (na : normZ a=p) (nb : normZ b=q) (nc : normZ c=r) :
    ¬ Fits (namedWord (matrixName m) a b c) x y :=
  primitive_grid_of_frames he hp hq hr prim sq na nb nc
    (fun po ro d s t v => ACFibers.determinant_ne_zero d s t v hp hr pr po ro na nc)
    (fun po ro d s t v => EFERungeBD.no_physical_determinant d s t v hp hr pr po ro na nc) m

theorem primitive_square_remaining {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} (lines : Lines g s)
    (prim : Primitive g) (inj : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    {e p q r : ℕ} (center : g 1 1=(e:ℤ)^2) (he : e=p^2*q*r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r) :
    let x := g 0 0-g 1 1
    let y := g 0 2-g 1 1
    (∃ n ∈ Binary.three_remaining, Binary.RealizesClass n p q r x y) ∨
      ∃ (S : CertifiedSquare p q r x y) (t : AuditCone.Certificate), t∈remaining ∧
        t.key=S.key ∧ ∃ b∈t.terms, ¬AuditCone.Meets S.primes b := by
  apply Or.imp_left (binary_cases_of_square lines prim inj sq center he hp hq hr pq pr qr)
  apply square_of_efe_exclusion lines prim inj sq center he hp hq hr pq pr qr
  intro m a b c na lower
  have E : g=grid ((e:ℤ)^2) (g 0 0-g 1 1) (g 0 2-g 1 1) := by
    calc g = grid (g 1 1) _ _ := ((lines_iff g s).mp lines).2
         _ = _ := congrArg (fun n => grid n (g 0 0-g 1 1) (g 0 2-g 1 1)) center
  rcases lower with ⟨nb,nc⟩|⟨nb,nc⟩
  · exact primitive_grid_avoids_four he hp hq hr pr (E ▸ prim) (E ▸ sq) m na nb nc
  · exact primitive_grid_avoids_four (by rw [he]; ring : e=p^2*r*q) hp hr hq pq (E ▸ prim) (E ▸ sq) m na nb nc

#print axioms primitive_grid_avoids_four
#print axioms primitive_square_remaining
end ThreePrimeResidual.EFERunge
