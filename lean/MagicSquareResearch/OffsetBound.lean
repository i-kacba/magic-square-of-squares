import MagicSquareResearch.DenominatorHeight
import MagicSquareResearch.WitnessDescent
import MagicSquareResearch.Corner195
import Mathlib.Algebra.GCDMonoid.Finset

/-! A complete S-unit parameter list bounds every primitive center with two
supported normalized offset numerators, whichever two positions they occupy. -/

namespace MagicSquareOffsetBound

open MagicSquareCenter MagicSquares.Witness MagicSquareOffsetUnits MagicSquareCorner

/-- Positive complementary rational S-units, parametrized in lowest terms.
The exceptional factor 2 accounts for cancellation in the half-angle formula. -/
def CoversParameters (S : Finset ℕ) (T : Finset ℚ) : Prop :=
  ∀ m n : ℕ, 0 < m → m < n → m.Coprime n →
    (∀ p : ℕ, p.Prime → p ∣ m*n*(n-m) → p = 2 ∨ p ∈ S) → (m:ℚ)/n ∈ T

def bound (T : Finset ℚ) := T.lcm fun t => (offsetParam t).den

def Supported (S : Finset ℕ) (w : ℚ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ |w|.num.natAbs → p ∈ S

private theorem abs_den (w : ℚ) : |w|.den = w.den := by
  rcases le_total 0 w with h | h
  · rw [abs_of_nonneg h]
  · simp [abs_of_nonpos h]

private theorem den_dvd_bound {S : Finset ℕ} {T : Finset ℚ} (covers : CoversParameters S T)
    {w : ℚ} (plus : PosSq (1+w)) (minus : PosSq (1-w)) (support : Supported S w) :
    w.den ∣ bound T := by
  by_cases zero : w = 0
  · simp [zero]
  have pos := abs_pos.mpr zero
  have pair : PosSq (1+|w|) ∧ PosSq (1-|w|) := by
    rcases le_total 0 w with h | h
    · simpa only [abs_of_nonneg h] using And.intro plus minus
    · simpa only [abs_of_nonpos h,← sub_eq_add_neg,sub_neg_eq_add] using And.intro minus plus
  obtain ⟨_,x,hx⟩ := pair.1
  obtain ⟨h0,y,hy⟩ := pair.2
  have xeq : |x|^2=1+|w| := by rw [sq_abs,pow_two,← hx]
  have yeq : |y|^2=1-|w| := by rw [sq_abs,pow_two,← hy]
  have yp : 0 < |y| := abs_pos.mpr (fun z => by simp [z] at hy; linarith)
  have yx : |y| < |x| := by
    by_contra! h
    have H := pow_le_pow_left₀ (abs_nonneg x) h 2
    linarith only [H,yeq,xeq,pos]
  obtain ⟨m,n,hm,hlt,cop,repr,primes⟩ := reduced_pair_parameter yp yx xeq yeq
  have mem := covers m n hm hlt cop (fun p hp hd => by
    by_cases two : p=2
    · exact Or.inl two
    · exact Or.inr (support p hp (primes p hp two hd)))
  rw [← abs_den w,repr]
  exact Finset.dvd_lcm mem

theorem center_sq_lcm_any_pair {e : ℕ} {a b : ℤ} {i j : Fin 4} (he : 0<e) (ij : i≠j)
    (prim : Primitive (grid ((e:ℤ)^2) a b))
    (sq : ∀ r s, PositiveSquare (grid ((e:ℤ)^2) a b r s)) :
    let w := fun k => normalizedCorner e (directions a b k)
    e^2 = (w i).den.lcm (w j).den := by
  dsimp only
  have cop : ((e^2).gcd (directions a b i).natAbs).Coprime
       ((e^2).gcd (directions a b j).natAbs) := by
    apply Nat.coprime_of_dvd'
    intro p hp hx hy
    have pe := hp.dvd_of_dvd_pow (hx.trans (Nat.gcd_dvd_left _ _))
    have odd : p ≠ 2 := by
      rintro rfl
      have := Nat.odd_iff.mp (primitive_center_odd prim sq)
      omega
    exact False.elim (no_two_directions hp odd ij (primitive_center_prime_not_dvd_both_offsets prim hp pe)
      ⟨Int.natCast_dvd.mpr (hx.trans (Nat.gcd_dvd_right _ _)),
       Int.natCast_dvd.mpr (hy.trans (Nat.gcd_dvd_right _ _))⟩)
  rw [corner_den he,corner_den he,Nat.div_lcm_eq_div_gcd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _),
    cop.gcd_eq_one,Nat.div_one]

private theorem grid_pairs {e : ℕ} {a b : ℤ} (he : 0<e)
    (sq : ∀ r s, PositiveSquare (grid ((e:ℤ)^2) a b r s)) (k : Fin 4) :
    let w := normalizedCorner e (directions a b k)
    PosSq (1+w) ∧ PosSq (1-w) := by
  have box := box_of_grid he sq
  dsimp only
  fin_cases k
  · have P := box (1) (0) (by decide) (by decide) (by decide) (by decide)
    have M := box (-1) (0) (by decide) (by decide) (by decide) (by decide)
    constructor
    · convert P using 1
      simp [directions,normalizedCorner]
    · convert M using 1
      simp [directions,normalizedCorner]
      ring
  · have P := box (0) (1) (by decide) (by decide) (by decide) (by decide)
    have M := box (0) (-1) (by decide) (by decide) (by decide) (by decide)
    constructor
    · convert P using 1
      simp [directions,normalizedCorner]
    · convert M using 1
      simp [directions,normalizedCorner]
      ring
  · have P := box (1) (1) (by decide) (by decide) (by decide) (by decide)
    have M := box (-1) (-1) (by decide) (by decide) (by decide) (by decide)
    constructor
    · convert P using 1
      simp [directions,normalizedCorner]
      ring
    · convert M using 1
      simp [directions,normalizedCorner]
      ring
  · have P := box (1) (-1) (by decide) (by decide) (by decide) (by decide)
    have M := box (-1) (1) (by decide) (by decide) (by decide) (by decide)
    constructor
    · convert P using 1
      simp [directions,normalizedCorner]
      ring
    · convert M using 1
      simp [directions,normalizedCorner]
      ring

theorem two_supported_center_bound {e : ℕ} {a b : ℤ} {i j : Fin 4} (he : 0<e) (ij : i≠j)
    (prim : Primitive (grid ((e:ℤ)^2) a b))
    (sq : ∀ r s, PositiveSquare (grid ((e:ℤ)^2) a b r s))
    {S : Finset ℕ} {T : Finset ℚ} (covers : CoversParameters S T)
    (hi : Supported S (normalizedCorner e (directions a b i)))
    (hj : Supported S (normalizedCorner e (directions a b j))) :
    e^2 ∣ bound T ∧ e^2 ≤ bound T := by
  have fi := grid_pairs he sq i
  have fj := grid_pairs he sq j
  have d : e^2 ∣ bound T := by
    rw [center_sq_lcm_any_pair he ij prim sq]
    exact Nat.lcm_dvd (den_dvd_bound covers fi.1 fi.2 hi) (den_dvd_bound covers fj.1 fj.2 hj)
  refine ⟨d,Nat.le_of_dvd ?_ d⟩
  apply Nat.pos_of_ne_zero
  simp [bound,Finset.lcm_eq_zero_iff]

#print axioms center_sq_lcm_any_pair
#print axioms two_supported_center_bound

end MagicSquareOffsetBound
