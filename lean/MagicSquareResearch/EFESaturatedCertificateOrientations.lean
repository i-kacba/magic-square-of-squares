import MagicSquareResearch.EFESaturatedCertificateCore
import MagicSquareResearch.EFESaturatedAxes

/-! Transport A/C determinant exclusions to all orientations of the eight prime generators. -/
namespace ThreePrimeResidual.EFESaturatedCertificate

open FullPrime EFEFullPrime
open EFEDyadicFactor (pat)

def primes : Fin 8 → ℕ := ![17, 41, 73, 89, 97, 113, 137, 193]
private def re : Fin 8 → ℕ := ![1, 5, 3, 5, 9, 7, 11, 7]
private def im : Fin 8 → ℕ := ![4, 4, 8, 8, 4, 8, 4, 12]

def generator (i : Fin 8) : G := ⟨re i, im i⟩

theorem norm_generator (i : Fin 8) : normZ (generator i) = primes i := by
  fin_cases i <;> decide

set_option maxRecDepth 8192 in
theorem prime_primes (i : Fin 8) : (primes i).Prime := by
  fin_cases i <;> decide

theorem odd_primes (i : Fin 8) : primes i % 2 = 1 := by
  fin_cases i <;> decide

def FrameNonzero (first : Bool) (r : ℕ) (a : G) : Prop :=
  ∀ c : G, normZ c = r → ∀ s t v : Bool, det first s t v a c ≠ 0

private theorem FrameNonzero.rotate {first : Bool} {r : ℕ} {a : G}
    (h : FrameNonzero first r a) : FrameNonzero first r (rotate a) := by
  intro c nc s t v
  rw [det_rotate]
  exact h c nc s t v

private theorem FrameNonzero.neg {first : Bool} {r : ℕ} {a : G}
    (h : FrameNonzero first r a) : FrameNonzero first r (-a) :=
  rotate_twice a ▸ h.rotate.rotate

private theorem FrameNonzero.conj {first : Bool} {r : ℕ} {a : G}
    (h : FrameNonzero first r a) : FrameNonzero first r (star a) := by
  intro c nc s t v
  have he : det first s t v (star a) c = -det first s t v a (star c) := by
    simpa only [star_star] using det_star first s t v a (star c)
  rw [he]
  exact neg_ne_zero.mpr (h (star c) ((normZ_star c).trans nc) s t v)

private theorem unsigned_coords {first : Bool} {r : ℕ} {a b : G}
    (h : FrameNonzero first r b)
    (hre : a.re.natAbs = b.re.natAbs) (him : a.im.natAbs = b.im.natAbs) :
    FrameNonzero first r a := by
  rcases Int.natAbs_eq_natAbs_iff.mp hre with hx | hx <;>
    rcases Int.natAbs_eq_natAbs_iff.mp him with hy | hy
  · have eq : a = b := by ext <;> assumption
    rwa [eq]
  · have eq : a = star b := by ext <;> simp [hx, hy]
    exact eq ▸ h.conj
  · have eq : a = -star b := by ext <;> simp [hx, hy]
    exact eq ▸ h.conj.neg
  · have eq : a = -b := by ext <;> simp [hx, hy]
    exact eq ▸ h.neg

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem finite_coords :
    ∀ (i : Fin 8) (x y : Fin 14), x.val^2 + y.val^2 = primes i →
      (x.val = (generator i).re.natAbs ∧ y.val = (generator i).im.natAbs) ∨
      (x.val = (generator i).im.natAbs ∧ y.val = (generator i).re.natAbs) := by
  decide +kernel

theorem all_orientations (i : Fin 8) {first : Bool} {r : ℕ} {a : G}
    (na : normZ a = primes i) (h : FrameNonzero first r (generator i)) :
    FrameNonzero first r a := by
  have hN : a.re.natAbs^2 + a.im.natAbs^2 = primes i := by
    have H : ((a.re.natAbs : ℤ)^2 + (a.im.natAbs : ℤ)^2) = (primes i : ℤ) := by
      simpa only [Int.natCast_natAbs, sq_abs, normZ] using na
    exact_mod_cast H
  have bound : primes i ≤ 193 := by fin_cases i <;> decide
  have hx : a.re.natAbs < 14 := by
    by_contra! h
    have := Nat.mul_le_mul h h
    nlinarith
  have hy : a.im.natAbs < 14 := by
    by_contra! h
    have := Nat.mul_le_mul h h
    nlinarith
  rcases finite_coords i ⟨a.re.natAbs,hx⟩ ⟨a.im.natAbs,hy⟩ hN with ⟨hr,hi⟩ | ⟨hr,hi⟩
  · exact unsigned_coords h hr hi
  · exact unsigned_coords h.rotate (by simpa [rotate] using hr) hi

/-- Verify a canonical coefficient table using the nonvanishing of the axial factors. -/
theorem frame_nonzero_of_data (i : Fin 8) (first : Bool) {r : ℕ}
    (hr : r.Prime) (pr : primes i ≠ r) (table : Bool → Bool → Bool → Data)
    (correct : ∀ s t v, (table s t v).Valid first s t v (generator i)) :
    FrameNonzero first r (generator i) := by
  intro c nc s t v
  exact (correct s t v).det_ne hr nc
    (EFESaturatedAxes.coords_ne (prime_primes i) hr pr (odd_primes i) (norm_generator i) nc)

/-- Uses only the determinant condition of the exact full-prime frame. -/
theorem no_layout_of_frame {q r : ℕ} (hq : q.Prime) (qo : q % 2 = 1)
    {first : Bool} {a b c : G} (nb : normZ b = q) (nc : normZ c = r)
    (ao : Odd (normZ a)) (co : Odd (normZ c)) (h : FrameNonzero first r a) :
    let w := fun j => offset (EFEFullPrime.column (pat first) a b c j)
    ¬ Layout (w 0) (w 1) (w 2) (w 3) := by
  dsimp only
  intro layout
  obtain ⟨s,t,v,hzero,_,_,_⟩ := (exact_frame hq qo (pat first) nb ao co).mp layout
  exact h c nc s t v ((det_stripped _ _ _ _ _ _).trans hzero)

end ThreePrimeResidual.EFESaturatedCertificate
