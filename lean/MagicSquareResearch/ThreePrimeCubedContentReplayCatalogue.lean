import MagicSquareResearch.ThreePrimeCubedContentReplayCorner0
import MagicSquareResearch.ThreePrimeCubedContentReplayCorner6
import MagicSquareResearch.ThreePrimeCubedContentReplayCorner18
import MagicSquareResearch.ThreePrimeCubedContentReplayCorner30
import MagicSquareResearch.ThreePrimeCubedContentReplayCorner42
import MagicSquareResearch.ThreePrimeCubedContentReplayCorner54
import MagicSquareResearch.ThreePrimeCubedContentReplayCorner66
import MagicSquareResearch.ThreePrimeCubedContentReplayAxis0
import MagicSquareResearch.ThreePrimeCubedContentReplayAxis6
import MagicSquareResearch.ThreePrimeCubedContentReplayAxis18
import MagicSquareResearch.ThreePrimeCubedContentReplayAxis30
import MagicSquareResearch.ThreePrimeCubedContentReplayAxis42
import MagicSquareResearch.ThreePrimeCubedContentReplayAxis54
import MagicSquareResearch.ThreePrimeCubedContentReplayAxis66
import MagicSquareResearch.ThreePrimeCubedContentRows
import MagicSquareResearch.ThreePrimeCubedContentBounded
import MagicSquareResearch.ThreePrimeCubedContentCornerControl
import MagicSquareResearch.ThreePrimeCubedContentAxisControl

/-! The exact residual list of the cubed-profile census. -/
namespace ThreePrimeResidual.CubedContent
open StageTwo Physical MagicSquareCenter
abbrev ProfileCode := ℕ × ℕ × ℕ

def ProfileCode.indices (code : ProfileCode) :=
  profile code.1 code.2.1 code.2.2

def replayCornerRows : List CornerRow := replayCornerBatch0 ++ replayCornerBatch6 ++ replayCornerBatch18 ++ replayCornerBatch30 ++ replayCornerBatch42 ++ replayCornerBatch54 ++ replayCornerBatch66
theorem replayCornerRows_checked : replayCornerRows.all CornerRow.checked = true := by
  simp only [replayCornerRows,List.all_append,Bool.and_self,replayCornerBatch0_checked,replayCornerBatch6_checked,replayCornerBatch18_checked,replayCornerBatch30_checked,replayCornerBatch42_checked,replayCornerBatch54_checked,replayCornerBatch66_checked]

def replayAxisRows : List AxisRow := replayAxisBatch0 ++ replayAxisBatch6 ++ replayAxisBatch18 ++ replayAxisBatch30 ++ replayAxisBatch42 ++ replayAxisBatch54 ++ replayAxisBatch66
theorem replayAxisRows_checked : replayAxisRows.all AxisRow.checked = true := by
  simp only [replayAxisRows,List.all_append,Bool.and_self,replayAxisBatch0_checked,replayAxisBatch6_checked,replayAxisBatch18_checked,replayAxisBatch30_checked,replayAxisBatch42_checked,replayAxisBatch54_checked,replayAxisBatch66_checked]


def newExcludedCodes : List ProfileCode :=
  replayCornerRows.map (fun row => (row.p,row.q,row.r)) ++
    replayAxisRows.map (fun row => (row.p,row.q,row.r))

set_option maxRecDepth 8192 in
theorem new_excluded_count : newExcludedCodes.length = 150 := rfl

/-- Each checked certificate is applied to the four opposite pairs of the
original board via the eight-line layout theorem. -/
theorem new_square_excluded {code : ProfileCode} (listed : code ∈ newExcludedCodes)
    (D : PrimeWords) {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} (lines : Lines g s)
    (distinct : g.Injective2)
    (fit : Fits (words D code.indices) (g 0 0 - g 1 1) (g 0 2 - g 1 1)) : False := by
  rcases List.mem_append.mp listed with m|m
  · obtain ⟨row,hm,rfl⟩ := List.mem_map.mp m
    exact excluded_of_lines (row.excluded
      (List.all_eq_true.mp replayCornerRows_checked row hm) D) lines distinct fit
  · obtain ⟨row,hm,rfl⟩ := List.mem_map.mp m
    exact excluded_of_lines (row.excluded
      (List.all_eq_true.mp replayAxisRows_checked row hm) D) lines distinct fit

def previousSpecialCodes : List ProfileCode :=
  [(20,120,221),(20,201,202),(10,102,120),(10,12,120)]

def remainingCodes : List ProfileCode := [
  (10, 12, 201), (10, 12, 210), (10, 21, 201), (10, 102, 210), (10, 102, 221),
  (10, 122, 201), (10, 122, 210), (20, 12, 201), (20, 12, 210), (20, 21, 201),
  (20, 102, 122), (20, 102, 210), (20, 102, 212), (20, 102, 221), (20, 102, 1022),
  (20, 120, 201), (20, 122, 201), (20, 122, 210), (20, 201, 212), (20, 201, 221),
  (20, 210, 212), (1000, 12, 120), (1000, 12, 201), (1000, 12, 210), (1000, 12, 212),
  (1000, 12, 221), (1000, 12, 1020), (1000, 102, 210), (1000, 201, 1002), (2000, 12, 120),
  (2000, 12, 201), (2000, 12, 210), (2000, 12, 212), (2000, 12, 221), (2000, 12, 1020),
  (2000, 102, 210), (2000, 122, 201), (2000, 201, 1002), (10, 2, 210), (10, 12, 202),
  (10, 20, 201), (10, 22, 201), (10, 22, 210), (10, 102, 220), (10, 122, 202),
  (10, 122, 220), (10, 201, 220), (10, 202, 210), (20, 2, 201), (20, 2, 210),
  (20, 12, 202), (20, 20, 201), (20, 22, 201), (20, 22, 210), (20, 102, 220),
  (20, 122, 202), (20, 122, 220), (20, 201, 220), (20, 202, 210), (1000, 2, 210),
  (1000, 2, 212), (1000, 12, 200), (1000, 12, 202), (1000, 12, 220), (1000, 12, 222),
  (1000, 22, 201), (2000, 2, 201), (2000, 2, 210), (2000, 2, 212), (2000, 12, 200),
  (2000, 12, 202), (2000, 12, 220), (2000, 12, 222), (2000, 22, 201),
]
theorem remaining_count : remainingCodes.length = 74 := rfl

/-- The 396 representative labels in the original census, grouped by the
certificates which exclude them and the unresolved labels. -/
def censusCodes : List ProfileCode :=
  newExcludedCodes ++ (directRows.map (fun row => (row.p,row.q,row.r)) ++
    (previousSpecialCodes ++ remainingCodes))

theorem census_count : censusCodes.length = 396 := by
  have direct := direct_count.1
  norm_num [censusCodes,new_excluded_count,direct,previousSpecialCodes,remaining_count]

/-- A realized profile in the recorded census must occur on the residual list. -/
theorem remaining_of_census {code : ProfileCode} (listed : code ∈ censusCodes)
    (D : PrimeWords) {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} (lines : Lines g s)
    (distinct : g.Injective2)
    (fit : Fits (words D code.indices) (g 0 0 - g 1 1) (g 0 2 - g 1 1)) :
    code ∈ remainingCodes := by
  rcases List.mem_append.mp listed with new|rest
  · exact (new_square_excluded new D lines distinct fit).elim
  rcases List.mem_append.mp rest with direct|rest
  · obtain ⟨row,hm,rfl⟩ := List.mem_map.mp direct
    exact (direct_square_excluded hm D lines distinct fit).elim
  rcases List.mem_append.mp rest with special|residual
  · simp only [previousSpecialCodes,List.mem_cons,List.mem_nil_iff,or_false] at special
    rcases special with rfl|rfl|rfl|rfl
    · exact (square_excluded_0020_0120_0221 D lines distinct fit).elim
    · exact (square_excluded_0020_0201_0202 D lines distinct fit).elim
    · exact (square_excluded_0010_0102_0120 D lines distinct fit).elim
    · exact (square_excluded_0010_0012_0120 D lines distinct fit).elim
  · exact residual

#print axioms new_square_excluded
#print axioms remaining_of_census
end ThreePrimeResidual.CubedContent
