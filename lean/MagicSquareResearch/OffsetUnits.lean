import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Recovering an S-unit parameter from one normalized pair of squares. -/

namespace MagicSquareOffsetUnits

def offsetParam (t : ℚ) : ℚ := 4*t*(1-t^2)/(1+t^2)^2

/-- Rational positive roots at opposite cells determine the positive half-angle. -/
theorem parameter_of_pair {x y w : ℚ} (hy : 0 < y) (hxy : y < x)
    (hx : x^2 = 1+w) (hs : y^2 = 1-w) :
    ∃ t : ℚ, 0<t ∧ t<1 ∧ w = offsetParam t := by
  let U := (x+y)/2
  let V := (x-y)/2
  have circ : U^2+V^2=1 := by dsimp [U,V]; linear_combination (hx+hs)/2
  have area : w=2*U*V := by dsimp [U,V]; linear_combination (hs-hx)/2
  have hu : 0<U := by dsimp [U]; linarith
  have hv : 0<V := by dsimp [V]; linarith
  have hvu : V<1+U := by dsimp [U,V]; linarith
  have h : 0<1+U := by linarith
  let t := V/(1+U)
  refine ⟨t,div_pos hv h,(div_lt_one h).mpr hvu,?_⟩
  have add : 1+t^2 = 2/(1+U) := by
    dsimp [t]; field_simp; nlinarith only [circ]
  have sub : 1-t^2 = 2*U/(1+U) := by
    dsimp [t]; field_simp; nlinarith only [circ]
  rw [offsetParam,sub,add,area]
  dsimp [t]; field_simp; ring

theorem offset_fraction {m n : ℕ} (hmn : m < n) :
    offsetParam ((m:ℚ)/n) =
      ((4*m*n*(n-m)*(n+m):ℕ):ℚ)/(((n^2+m^2)^2:ℕ):ℚ) := by
  have hn : (n:ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn' : (n:ℚ)^2 + (m:ℚ)^2 ≠ 0 := by positivity
  simp only [offsetParam,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_pow,
    Nat.cast_sub hmn.le]
  field_simp
  ring

private theorem odd_no_cancel {m n p : ℕ} (hmn : m<n) (cop : m.Coprime n)
    (hp : p.Prime) (ho : p ≠ 2) (h : p ∣ m*n*(n-m)) :
    ¬p ∣ n^2+m^2 := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro hd
  have eq := (ZMod.natCast_eq_zero_iff ..).mpr hd
  push_cast at eq
  have nc (a : (m:ZMod p)=0) (b : (n:ZMod p)=0) : False :=
    hp.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff ..).mp a)
      ((ZMod.natCast_eq_zero_iff ..).mp b))
  have two : (2:ZMod p) ≠ 0 := by
    intro z
    exact ((Nat.dvd_prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp z)).elim hp.ne_one ho
  rcases hp.dvd_mul.mp h with prod | gap
  · rcases hp.dvd_mul.mp prod with a | b
    · have a' := (ZMod.natCast_eq_zero_iff ..).mpr a
      exact nc a' (by simpa [a'] using eq)
    · have b' := (ZMod.natCast_eq_zero_iff ..).mpr b
      exact nc (by simpa [b'] using eq) b'
  · have g := (ZMod.natCast_eq_zero_iff ..).mpr gap
    rw [Nat.cast_sub hmn.le,sub_eq_zero] at g
    have z : (2:ZMod p)*(m:ZMod p)^2=0 := by rw [g] at eq; linear_combination eq
    have mz := (mul_eq_zero.mp z).resolve_left two
    have zero : (m:ZMod p) = 0 := by simpa using mz
    exact nc zero (g.trans zero)

/-- The reduced numerator contains every odd prime needed by the two positive
S-units m/n and (n-m)/n. -/
theorem parameter_prime_dvd_offset_num {p m n : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (hmn : m<n) (cop : m.Coprime n) (h : p ∣ m*n*(n-m)) :
    p ∣ (offsetParam ((m:ℚ)/n)).num.natAbs := by
  let P := 4*m*n*(n-m)*(n+m)
  let T := (n^2+m^2)^2
  let w := offsetParam ((m:ℚ)/n)
  have hn : 0<n := by omega
  have ht : 0 < T := by dsimp [T]; positivity
  have raw : (w.num:ℤ)*(T:ℤ) = (P:ℤ)*(w.den:ℤ) := by
    have eq : (w.num:ℚ) / w.den = (P:ℚ)/T := w.num_div_den.trans (offset_fraction hmn)
    exact_mod_cast (div_eq_div_iff (by exact_mod_cast w.den_nz)
      (by exact_mod_cast ht.ne')).mp eq
  have pd : p ∣ P := by
    change p ∣ 4*m*n*(n-m)*(n+m)
    rw [show 4*m*n*(n-m)*(n+m) = (m*n*(n-m))*(4*(n+m)) by ring]
    exact h.trans (dvd_mul_right ..)
  have rd := (Int.natCast_dvd.mpr pd).trans (dvd_mul_right (P:ℤ) (w.den:ℤ))
  rw [← raw] at rd
  have pi := Nat.prime_iff_prime_int.mp hp
  have wt : (p:ℤ) ∣ w.num := (pi.dvd_or_dvd rd).resolve_right (by
    intro k
    exact odd_no_cancel hmn cop hp ho h (hp.dvd_of_dvd_pow (Int.natCast_dvd.mp k)))
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr wt

theorem reduced_pair_parameter {x y w : ℚ} (hy : 0<y) (hxy : y<x)
    (hx : x^2=1+w) (hs : y^2=1-w) :
    ∃ m n : ℕ, 0<m ∧ m<n ∧ m.Coprime n ∧ w = offsetParam ((m:ℚ)/n) ∧
    ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ m*n*(n-m) → p ∣ w.num.natAbs := by
  obtain ⟨t,ht,ht1,r⟩ := parameter_of_pair hy hxy hx hs
  have pos := Rat.num_pos.mpr ht
  have nabs : ((t.num.natAbs:ℕ):ℤ) = t.num := Int.natAbs_of_nonneg pos.le
  have nrat : (t.num.natAbs:ℚ) = (t.num:ℚ) := by
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℚ)) nabs
  have quot : (t.num.natAbs:ℚ)/t.den = t := by rw [nrat,t.num_div_den]
  have lt : t.num.natAbs < t.den := by
    have q := (div_lt_one (show 0<(t.den:ℚ) by exact_mod_cast t.den_pos)).mp (quot.trans_lt ht1)
    exact_mod_cast q
  refine ⟨t.num.natAbs,t.den,Int.natAbs_pos.mpr pos.ne',lt,t.reduced,by rwa [quot],?_⟩
  intro p hp ho h
  rw [r,← quot]
  exact parameter_prime_dvd_offset_num hp ho lt t.reduced h

#print axioms reduced_pair_parameter
#print axioms parameter_of_pair
#print axioms offset_fraction
#print axioms parameter_prime_dvd_offset_num

end MagicSquareOffsetUnits
