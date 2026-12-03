import MagicSquareResearch.Descent195

/-! Extract the integral 2-isogeny descent classes directly from rational points. -/

namespace MagicSquareDescent195

private theorem cubic_den_square {a b : ℤ} {x y : ℚ}
    (h : y ^ 2 = x ^ 3 + (a : ℚ) * x ^ 2 + (b : ℚ) * x) :
    ∃ s : ℕ, x.den = s ^ 2 := by
  let u := x.num
  let v : ℤ := x.den
  let f := u ^ 3 + v * (a * u ^ 2 + b * u * v)
  have hv : 0 < v := by dsimp [v]; exact_mod_cast x.den_pos
  have hvq : (v : ℚ) ≠ 0 := by positivity
  have cp : IsCoprime u v := Int.isCoprime_iff_nat_coprime.mpr (by simpa [u, v] using x.reduced)
  have cf : IsCoprime f (v ^ 3) := ((cp.pow_left (m := 3)).add_mul_left_left _).pow_right
  have heq : y ^ 2 = (f : ℚ) / ((v ^ 3 : ℤ) : ℚ) := by
    have hu : x = (u : ℚ) / (v : ℚ) := by simpa [u, v] using x.num_div_den.symm
    rw [h, hu]
    push_cast [f]
    field_simp
    ring
  have hh := congrArg (fun q : ℚ => (q.den : ℤ)) heq
  rw [Rat.den_pow, Rat.den_div_eq_of_coprime (by positivity) (Int.isCoprime_iff_nat_coprime.mp cf)] at hh
  have hp : y.den ^ 2 = x.den ^ 3 := by dsimp [v] at hh; exact_mod_cast hh
  have hd : x.den ^ 2 ∣ y.den ^ 2 := ⟨x.den, by rw [hp, pow_succ]⟩
  obtain ⟨s, hs⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0)).mp hd
  refine ⟨s, ?_⟩
  have cancel : x.den ^ 2 * x.den = x.den ^ 2 * s ^ 2 := by
    rw [← pow_succ, ← mul_pow, ← hs, hp]
  exact mul_left_cancel₀ (pow_ne_zero _ x.den_ne_zero) cancel

private theorem int_of_squarefree_mul_square {d m : ℤ} {t : ℚ}
    (hd : Squarefree d) (eq : (d : ℚ) * t ^ 2 = (m : ℚ)) :
    ∃ n : ℤ, (n : ℚ) = t := by
  let D : ℤ := t.den
  have hD : 0 < D := by dsimp [D]; exact_mod_cast t.den_pos
  have hDq : (D : ℚ) ≠ 0 := by positivity
  have frac : t = (t.num : ℚ) / (D : ℚ) := by simpa [D] using t.num_div_den.symm
  have cross := eq
  rw [frac] at cross
  field_simp at cross
  have intCross : d * t.num ^ 2 = m * D ^ 2 := by rw [mul_comm m]; exact_mod_cast cross
  have cp : IsCoprime t.num D := Int.isCoprime_iff_nat_coprime.mpr (by simpa [D] using t.reduced)
  have hdvd : D ^ 2 ∣ d := (cp.symm.pow_left.pow_right).dvd_of_dvd_mul_right ⟨m, by rw [intCross, mul_comm]⟩
  have unit : IsUnit D := hd D (by simpa only [pow_two] using hdvd)
  have one : t.den = 1 := by
    have hu := isUnit_iff_dvd_one.mp unit
    have bound := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hu
    change (↑t.den : ℤ) ≤ 1 at bound
    have := t.den_pos
    omega
  exact ⟨t.num, (Rat.den_eq_one_iff _).mp one⟩

theorem quartic_of_point {a b : ℤ} {x y : ℚ} (hx : x ≠ 0)
    (h : y ^ 2 = x ^ 3 + (a : ℚ) * x ^ 2 + (b : ℚ) * x) :
    ∃ d : ℤ, Squarefree d ∧ d ∣ b ∧ Quartic d a (b / d) ∧
      ∃ q : ℚ, x = (d : ℚ) * q ^ 2 := by
  obtain ⟨s, hs⟩ := cubic_den_square h
  obtain ⟨d₀, r, hr, hsq⟩ := Nat.sq_mul_squarefree x.num.natAbs
  let d : ℤ := if x.num < 0 then -(d₀ : ℤ) else d₀
  have habs : d.natAbs = d₀ := by unfold d; split <;> simp
  have hnum : x.num = d * (r : ℤ) ^ 2 := by
    have hcast : ((x.num.natAbs : ℕ) : ℤ) = (r : ℤ) ^ 2 * (d₀ : ℤ) := by
      exact_mod_cast hr.symm
    unfold d
    split_ifs with hsign
    · have hneg : ((x.num.natAbs : ℕ) : ℤ) = -x.num := by omega
      rw [hneg] at hcast
      linear_combination -hcast
    · have hpos : ((x.num.natAbs : ℕ) : ℤ) = x.num := Int.natAbs_of_nonneg (by omega)
      rw [hpos] at hcast
      linear_combination hcast
  have hsq' : Squarefree d := Int.squarefree_natAbs.mp (habs ▸ hsq)
  have hd : d ≠ 0 := fun eq => not_squarefree_zero (eq ▸ hsq')
  have hs₀ : s ≠ 0 := fun eq => x.den_ne_zero (by simp [hs, eq])
  have hr₀ : r ≠ 0 := by
    intro eq
    apply hx
    rw [← x.num_div_den, hnum, eq]
    norm_num
  have hrep : x = (d : ℚ) * ((r : ℚ) / s) ^ 2 := by
    rw [← x.num_div_den, hs, hnum]
    push_cast
    ring
  have cp : IsCoprime (d * (r : ℤ) ^ 2) ((s : ℤ) ^ 2) := by
    rw [← hnum, ← Nat.cast_pow, ← hs]
    exact Int.isCoprime_iff_nat_coprime.mpr (by simpa using x.reduced)
  have hrs : IsCoprime (r : ℤ) (s : ℤ) :=
    IsCoprime.mono (by exact ⟨d * (r : ℤ), by ring⟩) (by exact ⟨(s : ℤ), by ring⟩) cp
  have cds : IsCoprime d (s : ℤ) :=
    IsCoprime.mono (dvd_mul_right _ _) (by exact ⟨(s : ℤ), by ring⟩) cp
  let t : ℚ := y * (s : ℚ) ^ 3 / ((d : ℚ) * r)
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have hrq : (r : ℚ) ≠ 0 := by exact_mod_cast hr₀
  have hsq0 : (s : ℚ) ≠ 0 := by exact_mod_cast hs₀
  have hInt : (d : ℚ) * t ^ 2 =
      ((d ^ 2 * (r : ℤ) ^ 4 + d * a * (r : ℤ) ^ 2 * (s : ℤ) ^ 2 + b * (s : ℤ) ^ 4 : ℤ) : ℚ) := by
    dsimp [t]
    push_cast
    rw [div_pow, mul_pow, h, hrep]
    field_simp
  obtain ⟨n, hn⟩ := int_of_squarefree_mul_square hsq' hInt
  rw [← hn] at hInt
  have e : d * n ^ 2 = d ^ 2 * (r : ℤ) ^ 4 + d * a * (r : ℤ) ^ 2 * (s : ℤ) ^ 2 + b * (s : ℤ) ^ 4 := by
    exact_mod_cast hInt
  have cps : IsCoprime d ((s : ℤ) ^ 4) := cds.pow_right
  have db : d ∣ b := cps.dvd_of_dvd_mul_right
    ⟨n ^ 2 - d * (r : ℤ) ^ 4 - a * (r : ℤ) ^ 2 * (s : ℤ) ^ 2, by linear_combination -e⟩
  refine ⟨d, hsq', db, ⟨r, s, n, hrs, ?_⟩, _, hrep⟩
  apply mul_left_cancel₀ hd
  have eqd := Int.ediv_mul_cancel db
  linear_combination e - (s : ℤ)^4 * eqd

#print axioms quartic_of_point

end MagicSquareDescent195
