import MagicSquareResearch.ThreePrimeCubedContentSingleStarLastCorner

/-! The integral free-prime condition on the complete remaining catalogue. -/
namespace ThreePrimeResidual.CubedContent.SingleStar
open MagicSquareCenter StageTwo Physical EFEPhaseFibers
open Physical.Binary.ThreeBlock
open MagicSquareCenter.Witness.ResidualFourBlock (errors)

private def checksFreeRow (c : ProfileCode) : Bool :=
  decide (InRange c.indices ∧ (FreeRow c.indices false ∨ FreeRow c.indices true))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem catalogue_free_rows : remaining.all checksFreeRow = true := by
  rw [remaining_exact]
  decide +kernel

/-- On the original board, the representative and the two integer errors
use one sign vector. Both errors vanish in the same split component at
the fourth power of the free prime. The corner conditions use these same
signs when the selected profile is the last corner. -/
theorem square_free_line_candidates {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} (lines : Lines g s)
    (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    {e p q r : ℕ} (center : g 1 1=(e:ℤ)^2) (root : e=p^3*q*r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (someDivisor : HasDivisor q (g 0 0-g 1 1) (g 0 2-g 1 1) ∨
      HasDivisor r (g 0 0-g 1 1) (g 0 2-g 1 1)) :
    ∃ (code : ProfileCode) (D : PrimeWords), code ∈ remaining ∧
      D.p=p ∧ ((D.q=q ∧ D.r=r) ∨ (D.q=r ∧ D.r=q)) ∧
      Fits (words D code.indices) (g 0 0-g 1 1) (g 0 2-g 1 1) ∧
      ∃ (b : Bool) (σ : Fin 4 → Bool), FreeRow code.indices b ∧ FitsFreeLine D code.indices b σ ∧
        (let prime := Coupled.activePrime D b
         let E := errors (signedFree D code.indices b σ)
         ∃ f : G →+* ZMod ((prime^2)^2),
           f (star ((freeGen D b)^4))=0 ∧ f E.1=0 ∧ f E.2=0) ∧
        (code=LastCorner.code →
          LastCorner.equation (phase D.a) (phase D.b) (LastCorner.signs σ 0)
            (LastCorner.signs σ 1) (LastCorner.signs σ 2) (LastCorner.signs σ 3)=0 ∧
          LastCorner.CornerCongruences D σ) := by
  obtain ⟨code,D,mem,cube,low,fit⟩ :=
    square_remaining_after_faces lines distinct sq center root hp hq hr pq pr qr someDivisor
  have P := List.all_eq_true.mp catalogue_free_rows code mem
  unfold checksFreeRow at P
  obtain ⟨range,F⟩ := of_decide_eq_true P
  have free : ∃ b, FreeRow code.indices b :=
    F.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  obtain ⟨b,hb⟩ := free
  obtain ⟨σ,line⟩ := free_line_of_layout D range b hb (MagicNumbers.layout_of_fits fit)
  refine ⟨code,D,mem,cube,low,fit,b,σ,hb,line,free_line_component line,?_⟩
  rintro rfl
  have bt : b=true := by
    cases b
    · exact False.elim ((by decide : ¬ FreeRow LastCorner.code.indices false) hb)
    · rfl
  subst b
  exact ⟨(LastCorner.determinant_iff_curve D σ).mp (cross_of_free_line line),
    LastCorner.free_prime_equation D σ line⟩

#print axioms catalogue_free_rows
#print axioms square_free_line_candidates
end ThreePrimeResidual.CubedContent.SingleStar
