import MagicSquareResearch.EFESaturatedCertificate
import MagicSquareResearch.EFEProjectiveCertificates
import MagicSquareResearch.EFEExceptionalWeights

/-! The four actual EFE matrices on a primitive grid of center root p²qr. -/
namespace ThreePrimeResidual.EFESaturatedCertificate

open MagicSquareCenter
open FullPrime EFEFullPrime
open EFEExceptional (Matrix Realizes)

private def pattern : Matrix → Pattern
  | .first => .A
  | .second => .B
  | .third => .C
  | .fourth => .D

private theorem column_eq (m : Matrix) (a b c : G) :
    EFEFullPrime.column (pattern m) a b c = EFEExceptional.column m a b c := by
  funext j
  cases m <;> fin_cases j <;> rfl

/-- The full-prime layout with the four columns of the original EFE matrix. -/
def MatrixLayout (m : Matrix) (a b c : G) : Prop :=
  let w := fun j => offset (EFEFullPrime.column (pattern m) a b c j)
  Layout (w 0) (w 1) (w 2) (w 3)

private theorem realizes_iff (m : Matrix) (a b c : G) :
    Realizes m a b c ↔ MatrixLayout m a b c := by
  unfold MatrixLayout
  rw [column_eq, EFEExceptional.columns_eq]
  rfl

/-- Both unordered physical pairs of a primitive p²qr grid determine the
signed full-prime layout. The grid supplies oddness of all three primes. -/
theorem primitive_grid_avoids_of_layout {e p q r : ℕ} (he : e = p^2*q*r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) {x y : ℤ}
    (primitive : Primitive (grid ((e : ℤ)^2) x y))
    (squares : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) x y i j))
    (m : Matrix) (a b c : G)
    (excluded : p%2=1 → q%2=1 → r%2=1 → ¬ MatrixLayout m a b c) :
    let d := fun j => |offset (EFEExceptional.column m a b c j)|
    ¬ (SamePair (d 0) (d 1) |x| |y| ∧ SamePair (d 2) (d 3) |x+y| |x-y|) := by
  have pe : p ∣ e := by
    rw [he, pow_two]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right p p) _) _
  have qe : q ∣ e := by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_left q _) _
  have re : r ∣ e := by rw [he]; exact dvd_mul_left r _
  have P := primitive_center_prime_mod_four hp pe primitive squares
  have Q := primitive_center_prime_mod_four hq qe primitive squares
  have R := primitive_center_prime_mod_four hr re primitive squares
  dsimp only
  rintro ⟨corners, edges⟩
  exact excluded (by omega) (by omega) (by omega)
    ((realizes_iff m a b c).mp (EFEExceptional.realizes_of_physical_pairs m a b c corners edges))

/-- The four original EFE matrices cannot supply either physical corner or
edge ordering of a primitive grid when p is one of the eight listed primes. -/
theorem primitive_grid_avoids_listed_efe (i : Fin 8) {e q r : ℕ}
    (he : e = (primes i)^2*q*r) (hq : q.Prime) (hr : r.Prime) (pr : primes i ≠ r)
    {x y : ℤ} (primitive : Primitive (grid ((e : ℤ)^2) x y))
    (squares : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) x y i j))
    (m : Matrix) {a b c : G} (na : normZ a = primes i) (nb : normZ b = q) (nc : normZ c = r) :
    let d := fun j => |offset (EFEExceptional.column m a b c j)|
    ¬ (SamePair (d 0) (d 1) |x| |y| ∧ SamePair (d 2) (d 3) |x+y| |x-y|) := by
  apply primitive_grid_avoids_of_layout he (prime_primes i) hq hr primitive squares m a b c
  intro _ qo ro
  have na' : normZ a = EFEProjective.listedPrime i := na
  cases m
  · exact no_layout_for_listed_prime i hq qo hr ro pr true na nb nc
  · exact EFEProjective.no_layout_for_listed_prime i hq qo hr ro false na' nb nc
  · exact no_layout_for_listed_prime i hq qo hr ro pr false na nb nc
  · exact EFEProjective.no_layout_for_listed_prime i hq qo hr ro true na' nb nc

#print axioms primitive_grid_avoids_listed_efe
end ThreePrimeResidual.EFESaturatedCertificate
