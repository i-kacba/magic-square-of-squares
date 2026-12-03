import MagicSquareResearch.MixedFullPrimeSieve
import MagicSquareResearch.SmallCenterDirections

/-! Sharp finite-field bounds for both factors of the mixed full-prime sieve. -/

namespace MagicSquareCenter.MixedFullPrimeSieve

open SquarefreeDoublePair

theorem none_5 : ∀ r : ZMod 5, ¬Allowed r := by
  unfold Allowed SquareTests IsSquare
  decide +kernel

theorem allowed_13 : ∀ r : ZMod 13, Allowed r ↔ r=7 := by
  unfold Allowed SquareTests IsSquare
  decide +kernel

theorem allowed_17 : ∀ r : ZMod 17, Allowed r ↔ r=14 := by
  unfold Allowed SquareTests IsSquare
  decide +kernel

theorem allowed_29 : ∀ r : ZMod 29, Allowed r ↔ r=16 := by
  unfold Allowed SquareTests IsSquare
  decide +kernel

theorem allowed_37 : ∀ r : ZMod 37, Allowed r ↔ r=16 := by
  unfold Allowed SquareTests IsSquare
  decide +kernel

/-- Each split prime that passes the resultant and all three square
tests is at least 13. -/
theorem lower_bound {p : ℕ} (hp : p.Prime) (split : p%4=1)
    {r : ZMod p} (h : Allowed r) : 13≤p := by
  by_contra! hsmall
  have table : ∀ k : Fin 13, k.val.Prime → k.val%4=1 → k.val=5 := by decide +kernel
  obtain rfl := table ⟨p,hsmall⟩ hp split
  exact none_5 r h

/-- The right cubic first passes at a split prime at least 17. -/
theorem right_lower_bound {p : ℕ} (hp : p.Prime) (split : p%4=1)
    {r : ZMod p} (h : mixedRightCubic r 1=0) (sq : SquareTests r) : 17≤p := by
  have ok : Allowed r := ⟨Or.inr h,sq⟩
  have low := lower_bound hp split ok
  by_contra! hsmall
  have only : p=13 := by omega
  subst p
  have R := (allowed_13 r).mp ok
  rw [R] at h
  exact (by decide : mixedRightCubic (7:ZMod 13) 1≠0) h

/-- If an independent bound has already given 29, the first possible
right-cubic prime is 37. -/
theorem right_lower_bound_of_29_le {p : ℕ} (hp : p.Prime) (split : p%4=1) (low : 29≤p)
    {r : ZMod p} (h : mixedRightCubic r 1=0) (sq : SquareTests r) : 37≤p := by
  by_contra! hsmall
  have only : p=29 ∨ p=33 := by omega
  rcases only with rfl|rfl
  · have R := (allowed_29 r).mp ⟨Or.inr h,sq⟩
    rw [R] at h
    exact (by decide : mixedRightCubic (16:ZMod 29) 1≠0) h
  · exact (by decide : ¬Nat.Prime 33) hp

/-- A prime avoiding all four offsets of a square grid already lies above
the three small split primes, by the existing grid residue restrictions. -/
theorem grid_full_prime_lower_bound {p e : ℕ} (hp : p.Prime) (split : p%4=1)
    (pe : p∣e) {a b : ℤ}
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (ha : ¬(p:ℤ)∣a) (hb : ¬(p:ℤ)∣b) (hs : ¬(p:ℤ)∣a+b) (hd : ¬(p:ℤ)∣a-b) :
    29≤p := by
  by_contra! hsmall
  have table : ∀ k : Fin 29, k.val.Prime → k.val%4=1 →
      k.val=5 ∨ k.val=13 ∨ k.val=17 := by decide +kernel
  rcases table ⟨p,hsmall⟩ hp split with h5|h13|h17
  · exact (small_center_corner (Or.inl h5) pe sq).elim ha hb
  · exact (small_center_corner (Or.inr h13) pe sq).elim ha hb
  · change p=17 at h17
    subst p
    rcases seventeen_direction pe sq with H|H|H|H <;> contradiction

/-- Concrete square roots at both sharp split-prime thresholds, in
the order quartic, plus, minus. -/
theorem witness_13 :
    mixedLeftCubic (7:ZMod 13) 1=0 ∧
    quarticForm (7:ZMod 13) 1=0^2 ∧
    2*(1+(7:ZMod 13))=4^2 ∧ 2*(1-(7:ZMod 13))=1^2 := by decide +kernel

theorem witness_17 :
    mixedRightCubic (14:ZMod 17) 1=0 ∧
    quarticForm (14:ZMod 17) 1=8^2 ∧
    2*(1+(14:ZMod 17))=8^2 ∧ 2*(1-(14:ZMod 17))=5^2 := by decide +kernel

theorem witness_29 :
    mixedLeftCubic (16:ZMod 29) 1=0 ∧
    quarticForm (16:ZMod 29) 1=11^2 ∧
    2*(1+(16:ZMod 29))=11^2 ∧ 2*(1-(16:ZMod 29))=12^2 := by decide +kernel

theorem witness_37 :
    mixedRightCubic (16:ZMod 37) 1=0 ∧
    quarticForm (16:ZMod 37) 1=11^2 ∧
    2*(1+(16:ZMod 37))=16^2 ∧ 2*(1-(16:ZMod 37))=9^2 := by decide +kernel

/-- The sharp modulo-prime examples also pass the fourth-power
resultant and the three square tests at that precision. -/
theorem witness_13_pow4 :
    mixedLeftCubic (3179:ZMod (13^4)) 1=0 ∧
    quarticForm (3179:ZMod (13^4)) 1=702^2 ∧
    2*(1+(3179:ZMod (13^4)))=7050^2 ∧
    2*(1-(3179:ZMod (13^4)))=5357^2 := by decide +kernel

theorem witness_17_pow4 :
    mixedRightCubic (77449:ZMod (17^4)) 1=0 ∧
    quarticForm (77449:ZMod (17^4)) 1=31084^2 ∧
    2*(1+(77449:ZMod (17^4)))=3255^2 ∧
    2*(1-(77449:ZMod (17^4)))=39792^2 := by decide +kernel

#print axioms lower_bound
#print axioms right_lower_bound
#print axioms right_lower_bound_of_29_le
#print axioms grid_full_prime_lower_bound
#print axioms witness_13_pow4
#print axioms witness_17_pow4

end MagicSquareCenter.MixedFullPrimeSieve
