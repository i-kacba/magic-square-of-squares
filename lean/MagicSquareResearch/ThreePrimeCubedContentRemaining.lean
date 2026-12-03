import MagicSquareResearch.ThreePrimeCubedContentReplayCatalogue
import MagicSquareResearch.ThreePrimeCubedContentScopeCount

/-! The exact residual catalogue for the physical one- and two-star scope. -/
namespace ThreePrimeResidual.CubedContent
open StageTwo Physical MagicSquareCenter
open Physical.Binary.ThreeBlock

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem geometric_catalogue_checked :
    Geometry.geometricCodes.all (fun c => censusCodes.contains c) = true := by
  decide +kernel

theorem geometric_catalogue_mem {code : ProfileCode} (h : code ∈ Geometry.geometricCodes) :
    code ∈ censusCodes :=
  List.contains_iff_mem.mp (List.all_eq_true.mp geometric_catalogue_checked code h)

/-- Every realization in the stipulated scope has a legal representative
on the exact residual list, with the original board's four opposite pairs. -/
theorem square_remaining_of_fit {D : PrimeWords} {I : Indices}
    {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} (lines : Lines g s) (distinct : g.Injective2)
    (range : InRange I)
    (fit : Fits (words D I) (g 0 0 - g 1 1) (g 0 2 - g 1 1))
    (unique : ∀ i, AtMostOne (fun j => 0<I j i ∧ I j i<2*exponents i))
    (middle : ∃ j, I j 0=1 ∨ I j 0=2 ∨ I j 0=4 ∨ I j 0=5)
    (star : ∃ j : Fin 4, I j 1=1 ∨ I j 2=1) :
    ∃ (code : ProfileCode) (D' : PrimeWords), code ∈ remainingCodes ∧
      Fits (words D' code.indices) (g 0 0 - g 1 1) (g 0 2 - g 1 1) := by
  have B := ((lines_iff g s).mp lines).2
  obtain ⟨code,D',mem,F⟩ :=
    Geometry.geometric_of_fit range (B ▸ distinct) fit unique middle star
  exact ⟨code,D',remaining_of_census (geometric_catalogue_mem mem) D' lines distinct F,F⟩

/-- At cubed-root height, primitivity and the one-interior-per-row condition
follow from the original nine squares and their eight equal line sums. -/
theorem square_remaining {D : PrimeWords} {I : Indices}
    {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} (lines : Lines g s) (distinct : g.Injective2)
    (sq : ∀ i j, PositiveSquare (g i j)) {e : ℕ} (center : g 1 1=(e:ℤ)^2)
    (he : e=D.p^3*D.q*D.r) (range : InRange I)
    (rep : Represents (generators D) exponents I (g 0 0 - g 1 1) (g 0 2 - g 1 1))
    (middle : ∃ j, I j 0=1 ∨ I j 0=2 ∨ I j 0=4 ∨ I j 0=5)
    (star : ∃ j : Fin 4, I j 1=1 ∨ I j 2=1) :
    ∃ (code : ProfileCode) (D' : PrimeWords), code ∈ remainingCodes ∧
      Fits (words D' code.indices) (g 0 0 - g 1 1) (g 0 2 - g 1 1) := by
  have root : e=D.p^3*D.q^1*D.r^1 := by simpa only [pow_one] using he
  have prim := primitive_three_prime_powers_of_total_five lines distinct sq center root
    D.hp D.hq D.hr (by decide)
  have board := ((lines_iff g s).mp lines).2.trans
    (congrArg (fun c => grid c (g 0 0 - g 1 1) (g 0 2 - g 1 1)) center)
  let p : Fin 3 → ℕ := ![D.p,D.q,D.r]
  have H : Powers e p exponents := by
    refine ⟨?_,?_,by decide,?_⟩
    · intro i
      fin_cases i <;> first | exact D.hp | exact D.hq | exact D.hr
    · intro i j eq
      fin_cases i <;> fin_cases j
      · rfl
      · exact (D.pq eq).elim
      · exact (D.pr eq).elim
      · exact (D.pq eq.symm).elim
      · rfl
      · exact (D.qr eq).elim
      · exact (D.pr eq.symm).elim
      · exact (D.qr eq.symm).elim
      · rfl
    · simpa [p,exponents] using he
  have norm (i : Fin 3) : normZ (generators D i)=p i := by
    fin_cases i <;> first | exact D.na | exact D.nb | exact D.nc
  exact square_remaining_of_fit lines distinct range (fits_of_represents rep)
    (fun i => single_interior H (board ▸ prim) (board ▸ sq) norm rep i) middle star

set_option maxRecDepth 8192 in
theorem remaining_distinct : remainingCodes.Nodup := by decide +kernel

#print axioms geometric_catalogue_checked
#print axioms square_remaining
end ThreePrimeResidual.CubedContent
