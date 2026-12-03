import MagicSquareResearch.ThreePrimeResidualPhase

namespace ThreePrimeResidual

theorem coords_nonzero {s : ℕ} [NeZero s] (f : G →+* ZMod (s^2)) {w : G}
    (zero : f w=0) (unit : IsUnit (f (star w))) (hs : 1 < s) : w.re≠0 ∧ w.im≠0 := by
  have : Fact (1<s^2) := ⟨by nlinarith⟩
  have nz := unit.ne_zero
  constructor
  · intro h
    have e : star w= -w := by ext <;> simp [h]
    exact nz (by rw [e,map_neg,zero,neg_zero])
  · intro h
    have e : star w=w := by ext <;> simp [h]
    exact nz (by rw [e,zero])

private theorem dvd_height {s : ℕ} {a : ℤ} (h : (↑(s^2):ℤ) ∣ a) (n : a≠0) :
    (s:ℤ)^4 ≤ a^2 := by
  have le := Nat.le_of_dvd (Int.natAbs_pos.mpr n) (Int.natAbs_dvd_natAbs.mpr h)
  simp only [Int.natAbs_natCast] at le
  have hh : (s:ℤ)^2 ≤ |a| := by rw [←Int.natCast_natAbs]; exact_mod_cast le
  have squared := mul_self_le_mul_self (sq_nonneg (s:ℤ)) hh
  have abssq := sq_abs a
  nlinarith only [squared,abssq]

theorem corner_height {p q : ℕ} {a : G} (hn : normZ a=(p:ℤ))
    (nz : (a^4).re≠0 ∧ (a^4).im≠0)
    (div : (↑(q^2):ℤ) ∣ (a^4).re ∨ (↑(q^2):ℤ) ∣ (a^4).im) : q≤p := by
  have nrm := normZ_pow a 4
  rw [hn] at nrm
  change (a^4).re^2+(a^4).im^2=(p:ℤ)^4 at nrm
  have le : (q:ℤ)^4≤(p:ℤ)^4 := by
    rcases div with h|h
    · nlinarith only [dvd_height h nz.1,nrm,sq_nonneg (a^4).im]
    · nlinarith only [dvd_height h nz.2,nrm,sq_nonneg (a^4).re]
  exact_mod_cast (le_of_not_gt (fun h => (not_lt_of_ge le) (pow_lt_pow_left₀ h (by positivity) (by decide))))

private theorem cancel_dvd {s : ℕ} (hs : s.Prime) {x y : ℤ} (u : ¬(s:ℤ) ∣ x)
    (dv : (↑(s^2):ℤ) ∣ x*y) : (↑(s^2):ℤ) ∣ y := by
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr dv
  rw [Int.cast_mul] at h
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp ((intUnit hs u).mul_right_inj.mp (by simpa using h))

private theorem split_dvd {s : ℕ} (hs : s.Prime) {x y : ℤ}
    (free : ¬((s:ℤ) ∣ x ∧ (s:ℤ) ∣ y)) (dv : (↑(s^2):ℤ) ∣ x*y) :
    (↑(s^2):ℤ) ∣ x ∨ (↑(s^2):ℤ) ∣ y := by
  by_cases h : (s:ℤ) ∣ x
  · exact Or.inl (cancel_dvd hs (fun k => free ⟨h,k⟩) (mul_comm x y ▸ dv))
  · exact Or.inr (cancel_dvd hs h dv)

theorem edge_height {s : ℕ} (hs : s.Prime) (odd : s % 2=1) {w : G}
    (free : ¬(s:ℤ) ∣ normZ w)
    (nz : (w^2).re≠0 ∧ (w^2).im≠0)
    (div : (↑(s^2):ℤ) ∣ (w^2).re ∨ (↑(s^2):ℤ) ∣ (w^2).im) :
    (s:ℤ)^4 ≤ 2*normZ w := by
  let a := w.re
  let b := w.im
  have E : (w^2).re=(a-b)*(a+b) := by simp [pow_two,Zsqrtd.re_mul,a,b]; ring
  have F : (w^2).im=2*(a*b) := by simp [pow_two,Zsqrtd.im_mul,a,b]; ring
  have two : ¬(s:ℤ) ∣ 2 := by
    intro h
    have := Int.le_of_dvd (by decide : (0:ℤ)<2) h
    have := hs.two_le
    omega
  have pr : Prime (s:ℤ) := Nat.prime_iff_prime_int.mp hs
  have ab : ¬((s:ℤ) ∣ a ∧ (s:ℤ) ∣ b) := fun ⟨ha,hb⟩ =>
    free (dvd_add (ha.trans (dvd_pow_self _ (by decide : 2≠0))) (hb.trans (dvd_pow_self _ (by decide : 2≠0))))
  have pm : ¬((s:ℤ) ∣ a-b ∧ (s:ℤ) ∣ a+b) := by
    rintro ⟨hm,hp⟩
    have da : (s:ℤ) ∣ 2*a := by rw [show 2*a=(a+b)+(a-b) by ring]; exact dvd_add hp hm
    have db : (s:ℤ) ∣ 2*b := by rw [show 2*b=(a+b)-(a-b) by ring]; exact dvd_sub hp hm
    exact ab ⟨(pr.dvd_mul.mp da).resolve_left two,(pr.dvd_mul.mp db).resolve_left two⟩
  change (s:ℤ)^4 ≤ 2*(a^2+b^2)
  rcases div with h|h
  · rw [E] at h
    have n : (a-b)*(a+b) ≠ 0 := E ▸ nz.1
    rcases split_dvd hs pm h with hm|hp
    · nlinarith only [dvd_height hm (left_ne_zero_of_mul n),sq_nonneg (a+b)]
    · nlinarith only [dvd_height hp (right_ne_zero_of_mul n),sq_nonneg (a-b)]
  · rw [F] at h
    have n : a*b≠0 := by intro hh; exact nz.2 (by rw [F,hh,mul_zero])
    rcases split_dvd hs ab (cancel_dvd hs two h) with ha|hb
    · nlinarith only [dvd_height ha (left_ne_zero_of_mul n),sq_nonneg a,sq_nonneg b]
    · nlinarith only [dvd_height hb (right_ne_zero_of_mul n),sq_nonneg a,sq_nonneg b]

#print axioms edge_height
#print axioms corner_height
end ThreePrimeResidual
