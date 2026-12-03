import MagicSquareResearch.ThreePrimeCubedContentSingleStarBatch10
import MagicSquareResearch.ThreePrimeCubedContentSingleStarDeterminantSwap
import MagicSquareResearch.ThreePrimeCubedContentSingleStarEdge
import MagicSquareResearch.ThreePrimeCubedContentSingleStarBatch0
import MagicSquareResearch.ThreePrimeCubedContentSingleStarBatch5
import MagicSquareResearch.ThreePrimeCubedContentSingleStarPhysical
import MagicSquareResearch.ThreePrimeCubedContentSingleStarDeterminant

/-! The exact one-star catalogue after the signed-projection and content exclusions. -/
namespace ThreePrimeResidual.CubedContent.SingleStar
open MagicSquareCenter StageTwo Physical

/-- The order records the locations of the cubed marker and simple star,
followed by whether they are on the same direction. -/
def physicalStructure (code : ProfileCode) : Bool × Bool × Bool :=
  let I := code.indices
  let i : Fin 3 := if rowStar I 1 then 1 else 2
  (I 0 0 != 0 || I 1 0 != 0,
    I 0 i == 1 || I 1 i == 1,
    (List.ofFn fun j : Fin 4 => I j 0 != 0 && I j i == 1).contains true)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem initial_structure_counts :
    (Coupled.remaining.filter (fun c => physicalStructure c == (true,false,false))).length = 15 ∧
    (Coupled.remaining.filter (fun c => physicalStructure c == (false,false,true))).length = 8 ∧
    (Coupled.remaining.filter (fun c => physicalStructure c == (false,false,false))).length = 7 ∧
    (Coupled.remaining.filter (fun c => physicalStructure c == (false,true,false))).length = 6 := by
  rw [Coupled.catalogue_exact]
  decide +kernel

def checkedRows : List Coupled.Row := auditBatch0 ++ auditBatch5 ++ auditBatch10

theorem checked_rows : checkedRows.all Coupled.Row.checked = true := by
  simp only [checkedRows,List.all_append,auditBatch0_checked,auditBatch5_checked,auditBatch10_checked,Bool.and_self]

def excludedCodes : List ProfileCode :=
  checkedRows.map Coupled.Row.code ++ [cornerCode false,cornerCode true,swappedCode,edgeCode]

def remaining : List ProfileCode :=
  Coupled.remaining.filter (fun c => !excludedCodes.contains c)

set_option maxRecDepth 8192 in
theorem excluded_subset :
    excludedCodes.Nodup ∧ excludedCodes.length = 18 ∧
      excludedCodes.all (fun c => Coupled.remaining.contains c) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem remaining_exact : remaining =
  [
    (10, 12, 202), (10, 22, 201), (10, 22, 210), (10, 102, 220), (10, 122, 202),
    (10, 122, 220), (10, 201, 220), (10, 202, 210), (20, 2, 210), (20, 12, 202),
    (20, 22, 201), (20, 22, 210), (20, 102, 220), (20, 122, 202), (20, 122, 220),
    (20, 201, 220), (20, 202, 210), (1000, 12, 202)
  ] := by decide +kernel

theorem remaining_count : remaining.length = 18 := by rw [remaining_exact] <;> rfl

set_option maxRecDepth 8192 in
theorem remaining_structure_counts :
    (remaining.filter (fun c => physicalStructure c == (true,false,false))).length = 1 ∧
    (remaining.filter (fun c => physicalStructure c == (false,false,true))).length = 7 ∧
    (remaining.filter (fun c => physicalStructure c == (false,false,false))).length = 4 ∧
    (remaining.filter (fun c => physicalStructure c == (false,true,false))).length = 6 := by
  rw [remaining_exact]
  decide +kernel

theorem refined_remaining_of_fit {code : ProfileCode} (old : code ∈ Coupled.remaining)
    (D : PrimeWords) {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} (lines : Lines g s)
    (distinct : g.Injective2)
    (fit : Fits (words D code.indices) (g 0 0-g 1 1) (g 0 2-g 1 1)) :
    code ∈ remaining := by
  apply List.mem_filter.mpr
  refine ⟨old,?_⟩
  cases pick : excludedCodes.contains code
  · rfl
  · exfalso
    rcases List.mem_append.mp (List.contains_iff_mem.mp pick) with row|corner
    · obtain ⟨entry,atRow,rfl⟩ := List.mem_map.mp row
      exact excluded_of_lines (entry.excluded (List.all_eq_true.mp checked_rows entry atRow) D)
        lines distinct fit
    · simp only [List.mem_cons,List.mem_nil_iff,or_false] at corner
      rcases corner with rfl|rfl|rfl|rfl
      · exact square_excluded_corner D false lines distinct fit
      · exact square_excluded_corner D true lines distinct fit
      · exact square_excluded_swapped D lines distinct fit
      · exact square_excluded_edge D lines distinct fit

/-- Every board in the one-star arithmetic scope has a representative in
the narrowed list, with the original cubed prime and both simple primes. -/
theorem square_remaining_after_faces {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} (lines : Lines g s)
    (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    {e p q r : ℕ} (center : g 1 1=(e:ℤ)^2) (root : e=p^3*q*r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (someDivisor : HasDivisor q (g 0 0-g 1 1) (g 0 2-g 1 1) ∨
      HasDivisor r (g 0 0-g 1 1) (g 0 2-g 1 1)) :
    ∃ (code : ProfileCode) (D : PrimeWords), code ∈ remaining ∧
      D.p=p ∧ ((D.q=q ∧ D.r=r) ∨ (D.q=r ∧ D.r=q)) ∧
      Fits (words D code.indices) (g 0 0-g 1 1) (g 0 2-g 1 1) := by
  obtain ⟨code,D,mem,cube,lows,fit,_⟩ := square_remaining_with_primes lines distinct sq center root
    hp hq hr pq pr qr someDivisor
  exact ⟨code,D,refined_remaining_of_fit mem D lines distinct fit,cube,lows,fit⟩

#print axioms initial_structure_counts
#print axioms remaining_exact
#print axioms excluded_subset
#print axioms remaining_structure_counts
#print axioms square_remaining_after_faces
end ThreePrimeResidual.CubedContent.SingleStar
