import MagicSquareResearch.ThreePrimeCubedContentCoupledExact
import MagicSquareResearch.ThreePrimeCubedContentCoupledBounded
import MagicSquareResearch.ThreePrimeCubedContentCoupledDeep
import MagicSquareResearch.ThreePrimeCubedContentCoupledReplay0
import MagicSquareResearch.ThreePrimeCubedContentCoupledReplay6
import MagicSquareResearch.ThreePrimeCubedContentCoupledReplay12
import MagicSquareResearch.ThreePrimeCubedContentCoupledReplay18
import MagicSquareResearch.ThreePrimeCubedContentCoupledReplay24
import MagicSquareResearch.ThreePrimeCubedContentCoupledReplay30

/-! Exact narrowing of the 74-profile catalogue by the coupled simple-prime
certificates. -/
namespace ThreePrimeResidual.CubedContent.Coupled
open MagicSquareCenter StageTwo Physical
open Physical.Binary.ThreeBlock

def rows : List Row := batch0 ++ batch6 ++ batch12 ++ batch18 ++ batch24 ++ batch30

theorem rows_checked : rows.all Row.checked = true := by
  simp only [rows,List.all_append,batch0_checked,batch6_checked,batch12_checked,batch18_checked,batch24_checked,batch30_checked,Bool.and_self]

def extraCodes : List ProfileCode := [(20, 201, 221), (20, 122, 201), (20, 12, 201), (20, 102, 221), (20, 210, 212)]

def excludedCodes : List ProfileCode := rows.map Row.code ++ extraCodes

def remaining : List ProfileCode :=
  remainingCodes.filter (fun c => !excludedCodes.contains c)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem catalogue_counts :
    excludedCodes.Nodup ∧ excludedCodes.length = 38 ∧
      excludedCodes.all (fun c => remainingCodes.contains c) = true ∧ remaining.length = 36 := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
/-- The order and membership of the narrowed list are checked against the
previous kernel catalogue and the new checked rows. -/
theorem catalogue_exact : remaining =
  [
    (10, 2, 210), (10, 12, 202), (10, 20, 201), (10, 22, 201), (10, 22, 210),
    (10, 102, 220), (10, 122, 202), (10, 122, 220), (10, 201, 220), (10, 202, 210),
    (20, 2, 201), (20, 2, 210), (20, 12, 202), (20, 20, 201), (20, 22, 201),
    (20, 22, 210), (20, 102, 220), (20, 122, 202), (20, 122, 220), (20, 201, 220),
    (20, 202, 210), (1000, 2, 210), (1000, 2, 212), (1000, 12, 200), (1000, 12, 202),
    (1000, 12, 220), (1000, 12, 222), (1000, 22, 201), (2000, 2, 201), (2000, 2, 210),
    (2000, 2, 212), (2000, 12, 200), (2000, 12, 202), (2000, 12, 220), (2000, 12, 222),
    (2000, 22, 201)
  ] := by decide +kernel

def hasStar (c : ProfileCode) (i : Fin 3) : Bool :=
  (List.ofFn (fun j : Fin 4 => c.indices j i)).contains 1

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem remaining_one_star :
    remaining.all (fun c => hasStar c 1 != hasStar c 2) = true := by
  rw [catalogue_exact]
  decide +kernel

/-- Each exclusion concerns the original board and its eight common line sums. -/
theorem square_excluded {code : ProfileCode} (listed : code ∈ excludedCodes)
    (D : PrimeWords) {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} (lines : Lines g s)
    (distinct : g.Injective2)
    (fit : Fits (words D code.indices) (g 0 0 - g 1 1) (g 0 2 - g 1 1)) : False := by
  rcases List.mem_append.mp listed with batch|extra
  · obtain ⟨row,hm,rfl⟩ := List.mem_map.mp batch
    exact excluded_of_lines (row.excluded (List.all_eq_true.mp rows_checked row hm) D) lines distinct fit
  · simp only [extraCodes,List.mem_cons,List.mem_nil_iff,or_false] at extra
    rcases extra with rfl|rfl|rfl|rfl|rfl
    · exact square_excluded_shared_0020_0201_0221 D lines distinct fit
    · exact square_excluded_bounded_0020_0122_0201 D lines distinct fit
    · exact excluded_of_lines (fun L _ => excluded_deep_0020_0012_0201 D L) lines distinct fit
    · exact excluded_of_lines (fun L _ => excluded_deep_0020_0102_0221 D L) lines distinct fit
    · exact excluded_of_lines (fun L _ => excluded_deep_0020_0210_0212 D L) lines distinct fit

/-- A board already attached to the previous catalogue stays on the narrowed list. -/
theorem remaining_of_fit {code : ProfileCode} (old : code ∈ remainingCodes)
    (D : PrimeWords) {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} (lines : Lines g s)
    (distinct : g.Injective2)
    (fit : Fits (words D code.indices) (g 0 0 - g 1 1) (g 0 2 - g 1 1)) :
    code ∈ remaining := by
  apply List.mem_filter.mpr
  refine ⟨old,?_⟩
  cases h : excludedCodes.contains code
  · rfl
  · exact (square_excluded (List.contains_iff_mem.mp h) D lines distinct fit).elim

/-- Return a representative on the narrowed list for a positive-square
board with center root p³qr in the one- or two-star scope. -/
theorem square_remaining {D : PrimeWords} {I : Indices}
    {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} (lines : Lines g s) (distinct : g.Injective2)
    (sq : ∀ i j, PositiveSquare (g i j)) {e : ℕ} (center : g 1 1=(e:ℤ)^2)
    (he : e=D.p^3*D.q*D.r) (range : InRange I)
    (rep : Represents (generators D) exponents I (g 0 0 - g 1 1) (g 0 2 - g 1 1))
    (middle : ∃ j, I j 0=1 ∨ I j 0=2 ∨ I j 0=4 ∨ I j 0=5)
    (star : ∃ j : Fin 4, I j 1=1 ∨ I j 2=1) :
    ∃ (code : ProfileCode) (D' : PrimeWords), code ∈ remaining ∧
      Fits (words D' code.indices) (g 0 0 - g 1 1) (g 0 2 - g 1 1) := by
  obtain ⟨code,D',listed,fit⟩ :=
    CubedContent.square_remaining lines distinct sq center he range rep middle star
  exact ⟨code,D',remaining_of_fit listed D' lines distinct fit,fit⟩

#print axioms catalogue_counts
#print axioms catalogue_exact
#print axioms remaining_one_star
#print axioms square_excluded
#print axioms square_remaining
end ThreePrimeResidual.CubedContent.Coupled
