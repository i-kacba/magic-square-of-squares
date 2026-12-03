import MagicSquareResearch.EFEExceptionalJoint
import MagicSquareResearch.EFECompositePrimitive
import MagicSquareResearch.WitnessPrimePowerGrid

/-! Prime-square restrictions from a shared interior corner. -/
namespace ThreePrimeResidual.DoubleInterior

open EFEExceptional

/-- Two extreme words with one common side at (p) compare the two
conjugate eighth powers of the other prime. -/
theorem pair_reduction {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (pr : p ≠ r)
    (po : p % 2 = 1) {P Q R : G} (NP : normZ P = p) (NR : normZ R = r)
    (rel : PM ((offset ((star P)^4 * Q^4 * R^2) : ℤ) : ZMod (p^2))
      ((offset ((star P)^4 * (star Q)^4 * R^2) : ℤ) : ZMod (p^2))) :
    ∃ C : Component p P, PM (C.f (Q^8)) (C.f (star (Q^8))) := by
  obtain ⟨C⟩ := component hp po NP
  refine ⟨C, ?_⟩
  let f := C.f
  have kill : f P^8 = 0 := by
    change C.f P^8 = 0
    rw [show 8 = 2*4 by decide, pow_mul, C.kill, zero_pow (by decide)]
  let K := f (star P)^8 * f R^4
  have UK : IsUnit K := (C.other.pow 8).mul ((norm_units hp hr pr NR f).1.pow 4)
  have D (V : G) : diff f ((star P)^4 * V^4 * R^2) = f V^8*K := by
    simp only [diff, star_mul, star_pow, star_star, map_mul, map_pow, mul_pow, ← pow_mul,
      Nat.reduceMul, kill, K]
    ring
  apply pm_cancel UK
  change PM (f (Q^8)*K) (f (star (Q^8))*K)
  rw [star_pow, map_pow, map_pow, ← D Q, ← D (star Q)]
  simp only [diff_eq]
  rcases rel with E | E
  · exact Or.inl (congrArg (fun z => f (⟨0,2⟩ : G) * z) E)
  · exact Or.inr (by rw [E, mul_neg])

private theorem square_pm {p : ℕ} (hp : p.Prime) (po : p % 2 = 1)
    {x y : ZMod (p^2)} (uy : IsUnit y) (h : x^2 = y^2) : PM x y := by
  let : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : Fact p.Prime := ⟨hp⟩
  let red := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  have lift (z : ZMod (p^2)) (nz : red z ≠ 0) : IsUnit z := by
    have H : (z.val : ZMod p) ≠ 0 := by
      simpa only [red, ZMod.natCast_val, ZMod.castHom_apply] using nz
    simpa [ZMod.cast_id] using
      (ZMod.isUnit_natCast_iff_not_dvd_pow hp (d:=2) (by decide) (a:=z.val)).2
        (fun d => H ((ZMod.natCast_eq_zero_iff ..).2 d))
  have prod : (x-y)*(x+y)=0 := by linear_combination h
  by_cases diff : red (x-y) = 0
  · have u : IsUnit (x+y) := by
      apply lift
      intro sum
      have E : red (x+y) - red (x-y) = red (2*y) := by rw [← map_sub]; congr 1; ring
      rw [sum, diff, sub_self] at E
      exact (((two_unit hp po).mul uy).map red).ne_zero E.symm
    exact Or.inl (sub_eq_zero.mp (u.mul_left_inj.mp (by simpa using prod)))
  · have u := lift _ diff
    exact Or.inr (eq_neg_of_add_eq_zero_left (u.mul_right_inj.mp (by simpa using prod)))

private theorem order_sixteen {p : ℕ} (hp : p.Prime) (po : p % 2 = 1)
    (f : G →+* ZMod (p^2)) {Q : G} (u : IsUnit (f (star Q)))
    (h : f (Q^8) = -f (star (Q^8))) : p % 16 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let red := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  obtain ⟨t, ht⟩ := unit_ratio u
  have E := ratio_pow f ht 8
  rw [h] at E
  have t8 : t^8 = -1 := by
    apply (u.pow 8).mul_left_inj.mp
    simpa only [star_pow, map_pow, neg_one_mul] using E.symm
  have a8 : (red t)^8 = -1 := by simpa using congrArg red t8
  have a16 : (red t)^16 = 1 := by
    rw [show 16 = 8*2 by decide, pow_mul, a8]
    norm_num
  have a8ne : (red t)^8 ≠ 1 := by
    rw [a8]
    intro E
    have zero : (2 : ZMod p) = 0 := by linear_combination -E
    apply ((two_unit hp po).map red).ne_zero
    rwa [map_ofNat]
  have ord16 : orderOf (red t) = 16 := by
    obtain ⟨k, hk, eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (show orderOf (red t) ∣ 2^4 from orderOf_dvd_of_pow_eq_one a16)
    have kh : k = 4 := by
      by_contra bad
      have L : k ≤ 3 := by omega
      exact a8ne (orderOf_dvd_iff_pow_eq_one.mp
        (show orderOf (red t) ∣ 2^3 by rw [eq]; exact pow_dvd_pow 2 L))
    simp [eq, kh]
  have td : red t ≠ 0 := by
    intro hz
    simp [hz] at a16
  have D := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one td)
  rw [ord16] at D
  omega

/-- The two sign branches of a depth-two row at a shared corner. -/
def CornerRestriction (p : ℕ) (Q : G) : Prop :=
  (↑(p^2):ℤ) ∣ (Q^4).re ∨ (↑(p^2):ℤ) ∣ (Q^4).im ∨
      (p % 16 = 1 ∧ (↑(p^2):ℤ) ∣ (Q^8).re)

/-- The diagonal side of a common corner gives either a fourth-power
height bound or the order-sixteen branch. -/
theorem corner_bound {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p ≠ q)
    (po : p % 2 = 1) {P Q : G} (NQ : normZ Q = q)
    (C : Component p P) (h : PM (C.f (Q^8)) (C.f (star (Q^8)))) :
    CornerRestriction p Q := by
  have u := (norm_units hp hq pq NQ C.f).2
  rcases h with E | E
  · have sq : (C.f (Q^4))^2 = (C.f (star (Q^4)))^2 := by
      simpa only [← map_pow, ← star_pow, ← pow_mul, Nat.reduceMul] using E
    have pm := square_pm hp po (show IsUnit (C.f (star (Q^4))) by simpa using u.pow 4) sq
    exact (diff_coords hp po _ pm).imp_right Or.inl
  · exact Or.inr (Or.inr ⟨order_sixteen hp po _ u E, real_dvd_of_neg hp po _ E⟩)

/-- The first branch is impossible when the modulus prime is the larger of
the two norms. The bounds hold together when applied at both primes. -/
theorem branch_heights {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p ≠ q)
    (po : p % 2 = 1) (qo : q % 2 = 1) {Q : G} (NQ : normZ Q = q)
    (h : CornerRestriction p Q) :
    p^4 ≤ 2*q^2 ∨ (p % 16 = 1 ∧ (↑(p^2):ℤ) ∣ (Q^8).re ∧ p^4 ≤ 2*q^4) := by
  have axes (k : ℕ) (hk : 0 < k) : (Q^k).re ≠ 0 ∧ (Q^k).im ≠ 0 := by
    apply EFEComposite.pow_off_axes
      (by simpa using FullPrime.primitive_gaussian_power hq qo NQ 1) _ _ hk
    · rw [NQ]; exact_mod_cast Nat.odd_iff.mpr qo
    · rw [NQ]; exact_mod_cast hq.one_lt
  have free (k : ℕ) : ¬ (p:ℤ) ∣ normZ (Q^k) := by
    rw [normZ_pow, NQ]
    intro D
    have H := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow D
    exact pq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (by exact_mod_cast H))
  have D₄ (d : (↑(p^2):ℤ) ∣ (Q^4).re ∨ (↑(p^2):ℤ) ∣ (Q^4).im) :
      p^4 ≤ 2*q^2 := by
    have H := edge_height hp po (free 2) (w:=Q^2)
      (by simpa only [← pow_mul, Nat.reduceMul] using axes 4 (by decide))
      (by simpa only [← pow_mul, Nat.reduceMul] using d)
    rw [normZ_pow, NQ] at H
    exact_mod_cast H
  rcases h with re | im | ⟨cls, re⟩
  · exact Or.inl (D₄ (Or.inl re))
  · exact Or.inl (D₄ (Or.inr im))
  · have H := edge_height hp po (free 4) (w:=Q^4)
      (by simpa only [← pow_mul, Nat.reduceMul] using axes 8 (by decide))
      (Or.inl (by simpa only [← pow_mul, Nat.reduceMul] using re))
    rw [normZ_pow, NQ] at H
    exact Or.inr ⟨cls, re, by exact_mod_cast H⟩

#print axioms pair_reduction
#print axioms branch_heights
#print axioms corner_bound

end ThreePrimeResidual.DoubleInterior

