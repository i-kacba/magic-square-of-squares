import MagicSquareResearch.ThreePrimeLedgerCombined
import MagicSquareResearch.ThreePrimeStageSeven

/-! Intersections with the 30 rows after stage three in the pinned replay. -/
namespace ThreePrimeResidual.StageSeven

open Audit AuditCone

-- Stage assignments from ThreePrimeResidualAudit.log
-- (SHA-256 cb711c9bf8074115195091e71b7ce78c04013e42e9a54108f250c13bced6b956).
private def replayStageSeven : List ℕ := [2398, 2439, 2484]
private def replayStageEight : List ℕ := [2155]

private def afterStageThree : List Certificate := remainingCensus.filter fun t =>
  !StageThree.stageThreeKeys.contains t.key

private def remainingKeys : List ℕ := afterStageThree.map Certificate.key

theorem stage_seven_intersection :
    replayStageSeven.filter remainingKeys.contains = stageSevenKeys := by decide +kernel

theorem stage_eight_intersection :
    replayStageEight.filter remainingKeys.contains = [] := by decide +kernel

theorem remaining_after_stage_seven :
    (afterStageThree.filter fun t => !stageSevenKeys.contains t.key).length = 27 := by
  decide +kernel

#check AuditFloors.excluded_2155
#print axioms stage_seven_intersection
#print axioms stage_eight_intersection
#print axioms remaining_after_stage_seven

end ThreePrimeResidual.StageSeven
