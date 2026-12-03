import MagicSquareResearch.EFESaturatedCertificateData17
import MagicSquareResearch.EFESaturatedCertificateOrientations

/-! A/C exclusions for p = 17. -/
namespace ThreePrimeResidual.EFESaturatedCertificate

open FullPrime EFEFullPrime
open EFEDyadicFactor (pat)

theorem frame_nonzero_17 (first : Bool) {r : ℕ} (hr : r.Prime) (pr : 17 ≠ r)
    {a : G} (na : normZ a = 17) : FrameNonzero first r a :=
  all_orientations 0 na
    (frame_nonzero_of_data 0 first hr pr (data17 first) (data17_valid first))

theorem no_layout_17 {q r : ℕ} (hq : q.Prime) (qo : q % 2 = 1)
    (hr : r.Prime) (ro : r % 2 = 1) (pr : 17 ≠ r) (first : Bool)
    {a b c : G} (na : normZ a = 17) (nb : normZ b = q) (nc : normZ c = r) :
    let w := fun j => offset (EFEFullPrime.column (pat first) a b c j)
    ¬ Layout (w 0) (w 1) (w 2) (w 3) := by
  have ao : Odd (normZ a) := by rw [na, Int.odd_iff]; decide
  have co : Odd (normZ c) := by
    rw [nc, Int.odd_iff]
    exact_mod_cast ro
  exact no_layout_of_frame hq qo nb nc ao co (frame_nonzero_17 first hr pr na)

#print axioms frame_nonzero_17
#print axioms no_layout_17
end ThreePrimeResidual.EFESaturatedCertificate
