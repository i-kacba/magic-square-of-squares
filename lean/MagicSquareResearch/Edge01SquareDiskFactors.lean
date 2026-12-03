import Mathlib

/-! Separating the two factors on the square-abscissa cover of 01. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01SquareDisk

private def first (a b : ℤ) : ℤ := 21*b^4-20*a^4
private def second (a b : ℤ) : ℤ := 80*b^4-77*a^4

private theorem not_both_zero (p : ℕ) (one : (1 : ZMod p) ≠ 0) {a b : ℤ} (h : IsCoprime a b) :
    (a : ZMod p) ≠ 0 ∨ (b : ZMod p) ≠ 0 := by
  by_contra! hz
  obtain ⟨u,v,e⟩ := h.map (Int.castRingHom (ZMod p))
  change u*(a:ZMod p)+v*(b:ZMod p)=1 at e
  rw [hz.1,hz.2,mul_zero,mul_zero,zero_add] at e
  exact one e.symm

private theorem factors_mod17 :
    ∀ a b : ZMod 17, a ≠ 0 ∨ b ≠ 0 →
      21*b^4-20*a^4 ≠ 0 ∧ 80*b^4-77*a^4 ≠ 0 := by
  decide +kernel

private theorem prime_to_17 {a b : ℤ} (h : IsCoprime a b) :
    ¬(17 : ℤ) ∣ first a b ∧ ¬(17 : ℤ) ∣ second a b := by
  have H := factors_mod17 a b (not_both_zero 17 (by decide) h)
  exact ⟨fun h => H.1 (by simpa [first] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 17).mpr h),
    fun h => H.2 (by simpa [second] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 17).mpr h)⟩

private theorem factors_coprime {a b : ℤ} (h : IsCoprime a b) :
    IsCoprime (first a b) (second a b) := by
  let g := (first a b).gcd (second a b)
  have f : (g : ℤ) ∣ first a b := Int.gcd_dvd_left ..
  have s : (g : ℤ) ∣ second a b := Int.gcd_dvd_right ..
  have hb : (g : ℤ) ∣ 17*b^4 := by
    have d := dvd_sub (dvd_mul_of_dvd_right f 77) (dvd_mul_of_dvd_right s 20)
    rwa [show 77*first a b-20*second a b=17*b^4 by unfold first second; ring] at d
  have ha : (g : ℤ) ∣ 17*a^4 := by
    have d := dvd_sub (dvd_mul_of_dvd_right f 80) (dvd_mul_of_dvd_right s 21)
    rwa [show 80*first a b-21*second a b=17*a^4 by unfold first second; ring] at d
  have H : IsCoprime (a^4) (b^4) := h.pow_left.pow_right
  obtain ⟨u,v,e⟩ := H
  have hg : (g : ℤ) ∣ 17 := by
    have d := dvd_add (dvd_mul_of_dvd_right ha u) (dvd_mul_of_dvd_right hb v)
    rwa [show u*(17*a^4)+v*(17*b^4)=17 by linear_combination 17*e] at d
  have gp : g ∣ 17 := by exact_mod_cast hg
  rcases (Nat.dvd_prime (by decide : Nat.Prime 17)).mp gp with g1 | g17
  · exact Int.isCoprime_iff_gcd_eq_one.mpr g1
  · exact ((prime_to_17 h).1 (by simpa [g17] using f)).elim

private theorem first_not_div_three {a b z : ℤ} (h : IsCoprime a b)
    (e : 3*first a b*second a b = z^2) : ¬(3 : ℤ) ∣ first a b := by
  intro hd
  have hA : (a : ZMod 3) = 0 := by
    have H := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hd
    have test : ∀ a b : ZMod 3, 21*b^4-20*a^4=0 → a=0 := by decide +kernel
    exact test a b (by simpa [first] using H)
  have hB : (b : ZMod 3) ≠ 0 := (not_both_zero 3 (by decide) h).resolve_left (not_not_intro hA)
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hA
  have dz : (3 : ℤ) ∣ z^2 := e ▸ dvd_mul_of_dvd_left (dvd_mul_right 3 (first a b)) (second a b)
  obtain ⟨j,hj⟩ := Int.Prime.dvd_pow' (by decide : Nat.Prime 3) dz
  have c : (7*b^4-540*k^4)*second a b = j^2 := by
    have fa : first a b = 3*(7*b^4-540*k^4) := by unfold first; rw [hk]; ring
    rw [fa,hj] at e
    have c' : (9:ℤ)*((7*b^4-540*k^4)*second a b)=9*j^2 := by linear_combination e
    exact mul_left_cancel₀ (by decide : (9:ℤ) ≠ 0) c'
  have H := congrArg (Int.castRingHom (ZMod 3)) c
  have test : ∀ b j : ZMod 3, b ≠ 0 → (7*b^4)*(80*b^4) ≠ j^2 := by decide +kernel
  have z540 : (540 : ZMod 3)=0 := by decide
  exact test b j hB (by simpa [second,hA,z540] using H)

private theorem fourth_mod16 (a : ZMod 16) : a^4 = 0 ∨ a^4 = 1 := by
  revert a
  decide +kernel

private theorem fourth_zero_mod2 :
    ∀ a : ZMod 16, a^4=0 → ZMod.castHom (by decide : 2 ∣ 16) (ZMod 2) a=0 := by
  decide +kernel

private theorem not_both_neg_mod16 {a b r s : ZMod 16}
    (hn : ¬(a^4=0 ∧ b^4=0)) :
    ¬(21*b^4-20*a^4= -r^2 ∧ 80*b^4-77*a^4= -3*s^2) := by
  rcases fourth_mod16 a with ha | ha <;> rcases fourth_mod16 b with hb | hb
  · exact (hn ⟨ha,hb⟩).elim
  · have H : ∀ z : ZMod 16, 21 ≠ -z^2 := by decide +kernel
    intro e
    apply H r
    simpa [ha,hb] using e.1
  · have H : ∀ z : ZMod 16, -77 ≠ -3*z^2 := by decide +kernel
    intro e
    apply H s
    simpa [ha,hb] using e.2
  · have H : ∀ z : ZMod 16, 21-20 ≠ -z^2 := by decide +kernel
    intro e
    apply H r
    simpa [ha,hb] using e.1

theorem integral_factors {a b z : ℤ} (h : IsCoprime a b)
    (e : 3*(21*b^4-20*a^4)*(80*b^4-77*a^4) = z^2) :
    ∃ r s : ℤ, 21*b^4-20*a^4 = r^2 ∧ 80*b^4-77*a^4 = 3*s^2 := by
  change 3*first a b*second a b = z^2 at e
  have c : IsCoprime (first a b) (3*second a b) := by
    apply IsCoprime.mul_right _ (factors_coprime h)
    rw [Int.isCoprime_iff_gcd_eq_one]
    have g : (first a b).gcd 3 ∣ 3 := by
      exact_mod_cast Int.gcd_dvd_right (first a b) 3
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp g with g1 | g3
    · exact g1
    · exact (first_not_div_three h e (by simpa [g3] using Int.gcd_dvd_left (first a b) 3)).elim
  have eq : first a b*(3*second a b)=z^2 := by linear_combination e
  obtain ⟨r, hr⟩ := Int.sq_of_isCoprime c eq
  obtain ⟨w, hw⟩ := Int.sq_of_isCoprime c.symm (by simpa only [mul_comm] using eq)
  have dw : (3 : ℤ) ∣ w^2 := by
    rcases hw with hw | hw
    · rw [← hw]
      exact dvd_mul_right _ _
    · have hneg : (3 : ℤ) ∣ -w^2 := hw ▸ dvd_mul_right 3 (second a b)
      exact dvd_neg.mp hneg
  obtain ⟨s,hs⟩ := Int.Prime.dvd_pow' (by decide : Nat.Prime 3) dw
  have sw : second a b=3*s^2 ∨ second a b= -3*s^2 := by
    rcases hw with hw | hw <;> rw [hs] at hw
    · left
      apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
      calc
        3*second a b = (3*s)^2 := hw
        _ = 3*(3*s^2) := by ring
    · right
      apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
      calc
        3*second a b = -(3*s)^2 := hw
        _ = 3*(-3*s^2) := by ring
  have nA : first a b ≠ 0 := fun q => (prime_to_17 h).1 (q ▸ dvd_zero _)
  have nB : second a b ≠ 0 := fun q => (prime_to_17 h).2 (q ▸ dvd_zero _)
  have sign : 0 < first a b ∧ 0 < second a b ∨ first a b < 0 ∧ second a b < 0 := by
    have prod : 0 < first a b*second a b := by
      have hh := mul_ne_zero nA nB
      have hn : 0 ≤ first a b*second a b := by nlinarith only [eq,sq_nonneg z]
      exact lt_of_le_of_ne hn hh.symm
    exact mul_pos_iff.mp prod
  rcases sign with ⟨x,y⟩ | ⟨x,y⟩
  · exact ⟨r,s,hr.resolve_right (by nlinarith only [x,sq_nonneg r]),
      sw.resolve_right (by nlinarith only [y,sq_nonneg s])⟩
  · have rneg := hr.resolve_left (by nlinarith only [x,sq_nonneg r])
    have sneg := sw.resolve_left (by nlinarith only [y,sq_nonneg s])
    have hn : ¬((a : ZMod 16)^4=0 ∧ (b : ZMod 16)^4=0) := by
      intro q
      have aa := fourth_zero_mod2 _ q.1
      have bb := fourth_zero_mod2 _ q.2
      exact (not_both_zero 2 (by decide) h).elim (fun h => h (by simpa using aa)) (fun h => h (by simpa using bb))
    apply False.elim
    apply not_both_neg_mod16 (r := (r : ZMod 16)) (s := (s : ZMod 16)) hn
    exact ⟨by simpa [first] using congrArg (Int.castRingHom (ZMod 16)) rneg,
      by simpa [second] using congrArg (Int.castRingHom (ZMod 16)) sneg⟩

#print axioms integral_factors

end MagicSquares.Witness.EdgeSieve.Edge01SquareDisk

