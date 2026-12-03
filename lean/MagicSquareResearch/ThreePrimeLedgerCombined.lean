import MagicSquareResearch.ThreePrimeLedger2155
import MagicSquareResearch.ThreePrimeResidualAuditStageOneReduction
import MagicSquareResearch.ThreePrimeAlignedCorner
import MagicSquareResearch.ThreePrimeResidualAuditStageOneFullRowKeys
import MagicSquareResearch.ThreePrimeStageTwo
import MagicSquareResearch.ThreePrimeContentCensusRows
import MagicSquareResearch.ThreePrimeStageThree

/-! The selected strict inequalities after the direct layout exclusions. -/

namespace ThreePrimeResidual.Audit

open AuditCone AuditStageOne

/-- The selected certificates surviving the direct stage-one exclusions. -/
def remainingStageOne : List Certificate := outstanding.filter fun t =>
  t.key != 2155 && !Physical.lowerAlignedKeys.contains t.key &&
    !Physical.fullRowStageOneKeys.contains t.key

/-- The selected certificates surviving the direct stage-two exclusions. -/
def remainingStageTwo : List Certificate := remainingStageOne.filter fun t =>
  !(StageTwo.stageTwo.map Prod.fst).contains t.key

/-- The selected certificates surviving the direct content-census exclusions. -/
def remainingCensus : List Certificate := remainingStageTwo.filter fun t =>
  !ContentCensus.directKeys.contains t.key

/-- The selected inequalities still needed after the direct layout exclusions. -/
def remaining : List Certificate := remainingCensus.filter fun t =>
  !StageThree.stageThreeKeys.contains t.key

theorem remaining_stage_one_count : remainingStageOne.length = 77 := by decide +kernel

theorem stage_two_overlap :
    (StageTwo.stageTwo.map Prod.fst).filter
      (fun k => !(remainingStageOne.map Certificate.key).contains k) = [] := by
  decide +kernel

theorem remaining_stage_two_count : remainingStageTwo.length = 50 := by decide +kernel

theorem content_census_overlap :
    ContentCensus.directKeys.filter
      (fun k => !(remainingStageTwo.map Certificate.key).contains k) =
        [845,1778,1780,1938,1944,2024] := by
  decide +kernel

theorem remaining_census_count : remainingCensus.length = 35 := by decide +kernel

theorem stage_three_overlap :
    StageThree.stageThreeKeys.filter
      (fun k => !(remainingCensus.map Certificate.key).contains k) = [] := by
  decide +kernel

theorem remaining_count : remaining.length = 30 := by decide +kernel

theorem residual_of_remaining_bounds {k : ℕ} {label : String} (listed : (k,label)∈catalogue)
    {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (po : p%4=1) (qo : q%4=1) (ro : r%4=1)
    {a b c : G} (na : normZ a=p) (nb : normZ b=q) (nc : normZ c=r)
    (physical : let d := fun j => offset (namedWord label a b c j)
                Layout (d 0) (d 1) (d 2) (d 3))
    (bounds : ∀ t∈remaining, t.key=k →
      ∀ b∈t.terms, Meets (![ (p:ℚ),(q:ℚ),(r:ℚ)] : Fin 3 → ℚ) b) :
    k ∈ AuditCone.residual := by
  by_cases stageThree : k ∈ StageThree.stageThreeKeys
  · exact (StageThree.stage_three_excludes_key listed stageThree hp hq hr pq pr qr
      po qo ro na nb nc physical).elim
  by_cases census : k ∈ ContentCensus.directKeys
  · exact (ContentCensus.excluded_of_key listed census hp hq hr pq pr qr
      po qo ro na nb nc physical).elim
  by_cases stageTwo : k ∈ StageTwo.stageTwo.map Prod.fst
  · exact (StageTwo.stage_two_excludes_key listed stageTwo hp hq hr pq pr qr
      po qo ro na nb nc physical).elim
  by_cases fullRow : k ∈ Physical.fullRowStageOneKeys
  · exact (Physical.excluded_full_row_stage_one listed fullRow hp hq hr pq pr qr
      (by omega) (by omega) (by omega) na nb nc physical).elim
  by_cases aligned : k ∈ Physical.lowerAlignedKeys
  · exact (Physical.excluded_lower_aligned listed aligned hp hq hr pq pr qr
      (by omega) (by omega) (by omega) na nb nc physical).elim
  by_cases key : k=2155
  · have name_test : catalogue.all (fun e => decide (e.1=2155 → e.2="I2:0000/*001/01*0")) = true := by
      decide +kernel
    have name_eq : label="I2:0000/*001/01*0" := (of_decide_eq_true (List.all_eq_true.mp name_test (k,label) listed)) key
    rw [name_eq] at physical
    exact (AuditFloors.excluded_2155 hp hq hr pq pr qr po qo ro na nb nc physical).elim
  apply signed_catalogue_reduction_stage_one listed hp hq hr pq pr qr po qo ro na nb nc physical
  intro t ht tk
  have member : t ∈ ledger := (List.mem_filter.mp ht).1
  refine ⟨AuditFloors.ledger_floors listed hp hq hr pq pr qr po qo ro na nb nc physical member tk,?_⟩
  exact bounds t (by
    simp [remaining,remainingCensus,remainingStageTwo,remainingStageOne,
      ht,tk,key,aligned,fullRow,stageTwo,census,stageThree]) tk

#print axioms remaining_stage_one_count
#print axioms stage_two_overlap
#print axioms remaining_stage_two_count
#print axioms content_census_overlap
#print axioms remaining_census_count
#print axioms stage_three_overlap
#print axioms remaining_count
#print axioms residual_of_remaining_bounds
end ThreePrimeResidual.Audit
