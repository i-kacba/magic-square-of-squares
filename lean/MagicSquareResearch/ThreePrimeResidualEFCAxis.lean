import MagicSquareResearch.ThreePrimeResidualHeight

/-! The factored sixth-power axis estimate at a different odd prime. -/
namespace ThreePrimeResidual.EFC

private theorem not_dvd_small {d z : ℤ} (nz : z≠0) (lo : -d<z) (hi : z<d) :
    ¬ d ∣ z := by
  intro h
  rcases lt_or_gt_of_ne nz with hneg|hpos
  · have := Int.le_of_dvd (show 0< -z by omega) (dvd_neg.mpr h)
    omega
  · have := Int.le_of_dvd hpos h
    omega

private theorem remove_unit {s : ℕ} (hs : s.Prime) {A B : ℤ} (ha : ¬(s:ℤ) ∣ A)
    (h : (↑(s^2):ℤ) ∣ A*B) : (↑(s^2):ℤ) ∣ B := by
  have H := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr h
  rw [Int.cast_mul] at H
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp ((intUnit hs ha).mul_right_inj.mp (by simpa using H))

private theorem no_pair {s : ℕ} (hs : s.Prime) {A B : ℤ}
    (free : ¬((s:ℤ) ∣ A ∧ (s:ℤ) ∣ B))
    (hA : ¬(↑(s^2):ℤ) ∣ A) (hB : ¬(↑(s^2):ℤ) ∣ B) :
    ¬(↑(s^2):ℤ) ∣ A*B := by
  intro h
  by_cases a : (s:ℤ) ∣ A
  · exact hA (remove_unit hs (fun b => free ⟨a,b⟩) (mul_comm A B ▸ h))
  · exact hB (remove_unit hs a h)

theorem axis_height {p r : ℕ} (hr : r.Prime) (ro : r%2=1)
    {a : G} (na : normZ a=(p:ℤ)) (nz : (a^6).re≠0 ∧ (a^6).im≠0)
    (axis : (↑(r^2):ℤ) ∣ (a^6).re ∨ (↑(r^2):ℤ) ∣ (a^6).im) :
    (r:ℤ)^2 ≤ 3*p := by
  let x := a.re
  let y := a.im
  have nrm : x^2+y^2=(p:ℤ) := na
  have re : (a^6).re=(x-y)*(x+y)*((x^2-4*x*y+y^2)*(x^2+4*x*y+y^2)) := by
    simp [pow_succ,Zsqrtd.re_mul,Zsqrtd.im_mul,x,y]; ring
  have im : (a^6).im=2*x*y*((x^2-3*y^2)*(3*x^2-y^2)) := by
    simp [pow_succ,Zsqrtd.re_mul,Zsqrtd.im_mul,x,y]; ring
  have nzre := re ▸ nz.1
  have nzim := im ▸ nz.2
  by_contra! big
  have pos : (0:ℤ)<r := by exact_mod_cast hr.pos
  have small (z : ℤ) (n : z≠0) (h : z^2≤3*p) : ¬(r:ℤ) ∣ z :=
    not_dvd_small n (by nlinarith) (by nlinarith)
  have nx := small x (by intro h; simp [h] at nzim) (by nlinarith only [nrm,sq_nonneg x,sq_nonneg y])
  have ny := small y (by intro h; simp [h] at nzim) (by nlinarith only [nrm,sq_nonneg x,sq_nonneg y])
  have qSmall (z : ℤ) (n : z≠0) (lo : -(3*p:ℤ)≤z) (hi : z≤3*p) : ¬(↑(r^2):ℤ) ∣ z := by
    apply not_dvd_small n <;> push_cast <;> omega
  have prime : Prime (r:ℤ) := Nat.prime_iff_prime_int.mp hr
  have two : ¬(r:ℤ) ∣ 2 := by
    intro h
    have := Int.le_of_dvd (by decide : (0:ℤ)<2) h
    have := hr.two_le
    omega
  have eight : ¬(r:ℤ) ∣ 8 := fun h => two (prime.dvd_of_dvd_pow (n:=3) (by simpa using h))
  have pos8 (z : ℤ) (n : ¬(r:ℤ) ∣ z) : ¬(r:ℤ) ∣ 8*z^2 := fun h =>
    n (prime.dvd_of_dvd_pow ((prime.dvd_mul.mp h).resolve_left eight))
  rcases axis with A|B
  · rw [re] at A
    have hminus := small (x-y) (by intro h; simp [h] at nzre)
      (by nlinarith only [nrm,sq_nonneg (x+y),sq_nonneg x,sq_nonneg y])
    have hplus := small (x+y) (by intro h; simp [h] at nzre)
      (by nlinarith only [nrm,sq_nonneg (x-y),sq_nonneg x,sq_nonneg y])
    have H := remove_unit hr (prime.not_dvd_mul hminus hplus) A
    apply no_pair hr _ _ _ H
    · rintro ⟨u,v⟩
      have sub : (r:ℤ) ∣ 8*x*y := by
        rw [show 8*x*y=(x^2+4*x*y+y^2)-(x^2-4*x*y+y^2) by ring]
        exact dvd_sub v u
      exact (prime.not_dvd_mul (prime.not_dvd_mul eight nx) ny) sub
    · apply qSmall _ (by intro h; simp [h] at nzre) <;> nlinarith only [nrm,sq_nonneg (x-y),sq_nonneg (x+y)]
    · apply qSmall _ (by intro h; simp [h] at nzre) <;> nlinarith only [nrm,sq_nonneg (x-y),sq_nonneg (x+y)]
  · rw [im] at B
    have H := remove_unit hr (prime.not_dvd_mul (prime.not_dvd_mul two nx) ny) B
    apply no_pair hr _ _ _ H
    · rintro ⟨u,v⟩
      have sub : (r:ℤ) ∣ 8*y^2 := by
        rw [show 8*y^2=(3*x^2-y^2)-3*(x^2-3*y^2) by ring]
        exact dvd_sub v (dvd_mul_of_dvd_right u _)
      exact pos8 y ny sub
    · apply qSmall _ (by intro h; simp [h] at nzim) <;> nlinarith only [nrm,sq_nonneg x,sq_nonneg y]
    · apply qSmall _ (by intro h; simp [h] at nzim) <;> nlinarith only [nrm,sq_nonneg x,sq_nonneg y]

#print axioms axis_height
end ThreePrimeResidual.EFC
