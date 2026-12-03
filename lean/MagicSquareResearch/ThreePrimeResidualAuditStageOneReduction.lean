import MagicSquareResearch.ThreePrimeResidualAuditStageOneEEE
import MagicSquareResearch.ThreePrimeResidualAuditStageOneCCC
import MagicSquareResearch.ThreePrimeResidualAuditStageOneECC

/-! The EEE, CCC and ECC subfamilies discharge eighteen of the original 115 physical premises. -/
namespace ThreePrimeResidual.AuditStageOne

open Audit AuditCone

def directStageOneRows : List (ℕ × String) := stageOneEEE ++ (stageOneCCC ++ stageOneECC)

def directStageOneKeys : List ℕ := directStageOneRows.map Prod.fst

private theorem named_direct : catalogue.all (fun e =>
    decide (e.1 ∈ directStageOneKeys → e ∈ directStageOneRows)) = true := by
  decide +kernel

/-- The outstanding numerical certificates after the three earlier direct
exclusions and the eighteen stage-one layouts. -/
def outstanding : List Certificate :=
  ledger.filter fun t => t.key != 389 && t.key != 471 && !directStageOneKeys.contains t.key

theorem outstanding_stageOne_count : outstanding.length = 97 := by
  decide +kernel

theorem signed_catalogue_reduction_stage_one {k : ℕ} {name : String}
    (listed : (k,name) ∈ catalogue) {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (po : p%4=1) (qo : q%4=1) (ro : r%4=1)
    {a b c : G} (na : normZ a=(p:ℤ)) (nb : normZ b=(q:ℤ)) (nc : normZ c=(r:ℤ))
    (physical : let d := fun j => offset (namedWord name a b c j)
                Layout (d 0) (d 1) (d 2) (d 3))
    (bounds : ∀ t ∈ outstanding, t.key=k →
      let x : Fin 3 → ℚ := ![(p:ℚ),(q:ℚ),(r:ℚ)]
      (∀ i, t.floors i ≤ x i) ∧ (∀ b∈t.terms, Meets x b)) :
    k ∈ AuditCone.residual := by
  by_cases hk : k ∈ directStageOneKeys
  · have row : (k,name)∈directStageOneRows :=
      of_decide_eq_true (List.all_eq_true.mp named_direct _ listed) hk
    simp only [directStageOneRows,List.mem_append] at row
    rcases row with h|h|h
    · exact (eee_no_layout h hp hq hr pq pr qr (by omega) (by omega) (by omega) na nb nc physical).elim
    · exact (ccc_no_layout h hp hq hr pq pr qr (by omega) (by omega) (by omega) na nb nc physical).elim
    · exact (ecc_no_layout h hp hq hr pq pr qr (by omega) (by omega) (by omega) na nb nc physical).elim
  · apply signed_catalogue_reduction listed hp hq hr pq pr qr po qo ro na nb nc physical
    intro t ht tk k0 k1
    apply bounds t _ tk
    simp [outstanding,ht,tk,k0,k1,hk]

#print axioms outstanding_stageOne_count
#print axioms signed_catalogue_reduction_stage_one
end ThreePrimeResidual.AuditStageOne
