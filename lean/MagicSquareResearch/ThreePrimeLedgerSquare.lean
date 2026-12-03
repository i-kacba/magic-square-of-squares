import MagicSquareResearch.ThreePrimeLedgerCombined
import MagicSquareResearch.ThreePrimePhysicalSquare

/-! Ledger alternatives on the nine original square entries. -/
namespace ThreePrimeResidual.Physical

open MagicSquareCenter Audit AuditCone

def CertifiedSquare.key {p q r : ℕ} {x y : ℤ} (S : CertifiedSquare p q r x y) :=
  rawKey S.I.m (code S.I.M.Q) (code S.I.M.R)

def CertifiedSquare.primes {p q r : ℕ} {x y : ℤ} (S : CertifiedSquare p q r x y) : Fin 3 → ℚ :=
  ![(p:ℚ),((normZ S.b).natAbs:ℚ),((normZ S.c).natAbs:ℚ)]

/-- The order of the two lower primes is determined by the actual named
representative, which can interchange them. -/
theorem CertifiedSquare.ledger_alternative {p q r : ℕ} {x y : ℤ} (S : CertifiedSquare p q r x y)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (po : p%4=1) (qo : q%4=1) (ro : r%4=1) :
    S.key ∈ AuditCone.residual ∨ ∃ t∈remaining, t.key=S.key ∧ ∃ b∈t.terms, ¬Meets S.primes b := by
  classical
  by_cases B : ∀ t∈remaining, t.key=S.key → ∀ b∈t.terms, Meets S.primes b
  swap
  · right
    push_neg at B
    exact B
  left
  rcases S.lowerNorms with ⟨nb,nc⟩|⟨nb,nc⟩
  · apply residual_of_remaining_bounds S.listed hp hq hr pq pr qr po qo ro S.ha nb nc S.signed
    simpa [CertifiedSquare.primes,CertifiedSquare.key,nb,nc] using B
  · apply residual_of_remaining_bounds S.listed hp hr hq pr pq qr.symm po ro qo S.ha nb nc S.signed
    simpa [CertifiedSquare.primes,CertifiedSquare.key,nb,nc] using B

/-- An unconditional alternative for a primitive magic square of center root
p²qr. In the last alternative it identifies a particular failed strict term. -/
theorem primitive_square_ledger {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} (lines : Lines g s)
    (prim : Primitive g) (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    {e p q r : ℕ} (center : g 1 1=(e:ℤ)^2) (he : e=p^2*q*r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r) :
    let x := g 0 0-g 1 1
    let y := g 0 2-g 1 1
    BalancedExtremeRealization p q r x y ∨
      ∃ S : CertifiedSquare p q r x y, S.key ∈ AuditCone.residual ∨
        ∃ t∈remaining, t.key=S.key ∧ ∃ b∈t.terms, ¬Meets S.primes b := by
  classical
  dsimp only
  by_cases binary : BalancedExtremeRealization p q r (g 0 0-g 1 1) (g 0 2-g 1 1)
  · exact Or.inl binary
  obtain ⟨S⟩ := primitive_square_named lines prim distinct sq center he hp hq hr pq pr qr binary
  have norm : g=grid ((e:ℤ)^2) (g 0 0-g 1 1) (g 0 2-g 1 1) := by
    calc g = grid (g 1 1) _ _ := ((lines_iff g s).mp lines).2
         _ = _ := congrArg (fun m => grid m (g 0 0-g 1 1) (g 0 2-g 1 1)) center
  have sp {v : ℕ} (vp : v.Prime) (ve : v∣e) : v%4=1 :=
    primitive_center_prime_mod_four vp ve (norm ▸ prim) (norm ▸ sq)
  have pd : p∣e := by rw [he,pow_two]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right p p) _) _
  have qd : q∣e := by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_left q _) _
  have rd : r∣e := by rw [he]; exact dvd_mul_left r _
  exact Or.inr ⟨S,S.ledger_alternative hp hq hr pq pr qr (sp hp pd) (sp hq qd) (sp hr rd)⟩

#print axioms CertifiedSquare.ledger_alternative
#print axioms primitive_square_ledger
end ThreePrimeResidual.Physical
