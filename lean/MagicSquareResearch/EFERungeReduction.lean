import MagicSquareResearch.EFERungeGrid
import MagicSquareResearch.ThreePrimeBinaryEdgeSquare
import MagicSquareResearch.ThreePrimeLedgerResidual

/-! Removing the residual EFE alternative at the original nine entries. -/
namespace ThreePrimeResidual.EFERunge

open MagicSquareCenter Audit Physical

private def byIndex : Fin 4 → EFEExceptional.Matrix :=
  ![.third,.second,.first,.fourth]

set_option maxRecDepth 8192 in
private theorem key_names : catalogue.all (fun e => decide
    (e.1∈efeKeys → ∃ j : Fin 4, e.2=matrixName (byIndex j))) = true := by decide +kernel

/-- Only the balanced/extreme alternative or a concrete failed ledger term remains
after excluding the four named matrices for each possible order of the lower norms. -/
theorem square_of_efe_exclusion {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} (lines : Lines g s)
    (prim : Primitive g) (inj : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    {e p q r : ℕ} (center : g 1 1=(e:ℤ)^2) (he : e=p^2*q*r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (exclude : ∀ (i : EFEExceptional.Matrix) (a b c : G),
      normZ a=p → SamePair (normZ b) (normZ c) q r →
      ¬ Fits (namedWord (matrixName i) a b c) (g 0 0-g 1 1) (g 0 2-g 1 1)) :
    let x := g 0 0-g 1 1
    let y := g 0 2-g 1 1
    BalancedExtremeRealization p q r x y ∨
      ∃ (S : CertifiedSquare p q r x y) (t : AuditCone.Certificate), t∈remaining ∧
        t.key=S.key ∧ ∃ b∈t.terms, ¬AuditCone.Meets S.primes b := by
  dsimp only
  rcases primitive_square_residual_cases lines prim inj sq center he hp hq hr pq pr qr with H|⟨S,h|h⟩
  · exact Or.inl H
  · obtain ⟨t,M,k,b,B,N⟩ := h
    exact Or.inr ⟨S,t,M,k,b,B,N⟩
  · have key : (S.key,S.name) ∈ catalogue := S.listed
    obtain ⟨j,J⟩ := (of_decide_eq_true (List.all_eq_true.mp key_names (S.key,S.name) key)) h.1
    have H := exclude (byIndex j) S.a S.b S.c S.ha S.lowerNorms
    rw [←J] at H
    exact (H S.physical).elim

/-- Locate a balanced/extreme realization among the three outstanding binary classes. -/
theorem binary_cases_of_square {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} (lines : Lines g s)
    (prim : Primitive g) (inj : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    {e p q r : ℕ} (center : g 1 1=(e:ℤ)^2) (he : e=p^2*q*r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (bal : BalancedExtremeRealization p q r (g 0 0-g 1 1) (g 0 2-g 1 1)) :
    ∃ n ∈ Binary.three_remaining, Binary.RealizesClass n p q r (g 0 0-g 1 1) (g 0 2-g 1 1) := by
  have H := primitive_square_iff lines prim inj sq center he hp hq hr pq pr qr
  apply (Binary.square_alternative_three lines prim inj sq center he hp hq hr pq pr qr).resolve_left
  intro named
  obtain ⟨j,J⟩ := H.2.mp named
  exact H.1.mp bal j J

#print axioms binary_cases_of_square

#print axioms square_of_efe_exclusion
end ThreePrimeResidual.EFERunge
