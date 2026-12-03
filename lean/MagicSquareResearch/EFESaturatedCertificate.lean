import MagicSquareResearch.EFESaturatedCertificate17
import MagicSquareResearch.EFESaturatedCertificateDataOther

/-! A/C exclusions for the eight listed norms of the first Gaussian prime. -/
namespace ThreePrimeResidual.EFESaturatedCertificate

open FullPrime EFEFullPrime
open EFEDyadicFactor (pat)

def table (i : Fin 8) : Bool → Bool → Bool → Bool → Data :=
  ![data17, data41, data73, data89, data97, data113, data137, data193] i

theorem table_valid (i : Fin 8) (first s t v : Bool) :
    (table i first s t v).Valid first s t v (generator i) := by
  fin_cases i
  · exact data17_valid first s t v
  · exact data41_valid first s t v
  · exact data73_valid first s t v
  · exact data89_valid first s t v
  · exact data97_valid first s t v
  · exact data113_valid first s t v
  · exact data137_valid first s t v
  · exact data193_valid first s t v

/-- All signed stripped determinants are nonzero for the given distinct prime
norms, including every Gaussian orientation of both generators. -/
theorem frame_nonzero_of_listed_prime (i : Fin 8) (first : Bool)
    {r : ℕ} (hr : r.Prime) (pr : primes i ≠ r) {a : G} (na : normZ a = primes i) :
    FrameNonzero first r a :=
  all_orientations i na
    (frame_nonzero_of_data i first hr pr (table i first) (table_valid i first))

/-- The A and C layouts from the exact full-middle-prime test are impossible
for all listed p and distinct odd prime norms r, with arbitrary odd prime q. -/
theorem no_layout_for_listed_prime (i : Fin 8)
    {q r : ℕ} (hq : q.Prime) (qo : q % 2 = 1) (hr : r.Prime) (ro : r % 2 = 1)
    (pr : primes i ≠ r) (first : Bool) {a b c : G}
    (na : normZ a = primes i) (nb : normZ b = q) (nc : normZ c = r) :
    let w := fun j => offset (EFEFullPrime.column (pat first) a b c j)
    ¬ Layout (w 0) (w 1) (w 2) (w 3) := by
  have ao : Odd (normZ a) := by
    rw [na, Int.odd_iff]
    exact_mod_cast odd_primes i
  have co : Odd (normZ c) := by
    rw [nc, Int.odd_iff]
    exact_mod_cast ro
  exact no_layout_of_frame hq qo nb nc ao co (frame_nonzero_of_listed_prime i first hr pr na)

#print axioms frame_nonzero_of_listed_prime
#print axioms no_layout_for_listed_prime
end ThreePrimeResidual.EFESaturatedCertificate
