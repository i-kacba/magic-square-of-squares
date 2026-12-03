import MagicSquareResearch.EdgeSingleCoverValuation

/-! All three split-cubic classes lift from squares to fourth powers. -/

namespace MagicSquares.Witness.EdgeSieve

private theorem prime_of_bad_divisor {p : ℕ} (hp : p.Prime) (hd : p ∣ 39270) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 17 := by
  change p ∣ 2*(3*(5*(7*(11*17)))) at hd
  simp only [hp.dvd_mul] at hd
  rcases hd with h | h | h | h | h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)
  · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h))
  · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)))))

private theorem near_collision_mod_four {a b h : ℤ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hm : min a b ≤ 1) (hs : 2*h = a+b)
    (ht : 1 < h → (1-h)%2 = 0) : (a-1)%4 = 0 ∧ (b-1)%4 = 0 := by
  by_cases he : 1 < h
  · have hd := ht he
    omega
  · omega

set_option maxHeartbeats 2200000 in
theorem fourth_power_valuations {t y r₀ r₁ r₂ q : ℚ} (ht : 0 < t)
    (hc : y^2 = t*(t+51)*(t+4851)) (h₀ : t = 1309*r₀^2)
    (h₁ : t+51 = 85*r₁^2) (h₂ : t+4851 = 385*r₂^2) (hq : t+99 = 22*q^2)
    (hs : IsSquare (50 + 2*|(t^2-247401)/(2*y)|)) {p : ℕ} (hp : p.Prime) :
    (padicValRat p t - padicValRat p 1309)%4 = 0 ∧
    (padicValRat p (t+51) - padicValRat p 85)%4 = 0 ∧
    (padicValRat p (t+4851) - padicValRat p 385)%4 = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let ord := padicValRat p
  let a := ord t
  let b := ord (t+51)
  let c := ord (t+4851)
  let h := ord y
  let A := t^2-247401
  have t₀ : t ≠ 0 := ht.ne'
  have t₁ : t+51 ≠ 0 := by positivity
  have t₂ : t+4851 ≠ 0 := by positivity
  have t₃ : t+99 ≠ 0 := by positivity
  have y₀ : y ≠ 0 := by
    intro hy
    exact (mul_ne_zero (mul_ne_zero t₀ t₁) t₂) (by simpa [hy] using hc.symm)
  have he : 2*h = a+b+c := by
    have e := congrArg ord hc
    dsimp [ord] at e
    rw [padicValRat.pow, padicValRat.mul (mul_ne_zero t₀ t₁) t₂, padicValRat.mul t₀ t₁] at e
    exact e
  have nonneg (k : ℕ) : 0 ≤ ord (k : ℚ) := by
    dsimp [ord]
    rw [singleValNat]
    positivity
  have twist {u d r : ℚ} (hu : u ≠ 0) (hd : d ≠ 0) (hu' : u = d*r^2) :
      ord u = ord d + 2*ord r := by
    have hn : r ≠ 0 := by
      intro hr
      exact hu (by simp [hu', hr])
    dsimp [ord]
    rw [hu', padicValRat.mul hd (pow_ne_zero _ hn), padicValRat.pow]
    norm_num
  have pa : (a-ord 1309)%2 = 0 := by have e := twist t₀ (by norm_num) h₀; change a = _ at e; omega
  have pb : (b-ord 85)%2 = 0 := by have e := twist t₁ (by norm_num) h₁; change b = _ at e; omega
  have pc : (c-ord 385)%2 = 0 := by have e := twist t₂ (by norm_num) h₂; change c = _ at e; omega
  have dab := shift_vals (p := p) t₀ t₁ (by norm_num : (51 : ℚ) ≠ 0) (by ring)
  have dac := shift_vals (p := p) t₀ t₂ (by norm_num : (4851 : ℚ) ≠ 0) (by ring)
  have dbc := shift_vals (p := p) t₁ t₂ (by norm_num : (4800 : ℚ) ≠ 0) (by ring)
  change ValShift a b (ord 51) at dab
  change ValShift a c (ord 4851) at dac
  change ValShift b c (ord 4800) at dbc
  obtain ⟨lab,eab⟩ := dab
  obtain ⟨lac,eac⟩ := dac
  obtain ⟨lbc,ebc⟩ := dbc
  have low : 0 ≤ ord 51 := nonneg 51
  have low' : 0 ≤ ord 4851 := nonneg 4851
  have lowB : 0 ≤ ord 247401 := nonneg 247401
  have test (hAn : A ≠ 0) (hh : ord A < h) : (ord A-h)%2 = 0 :=
    singleValTest (p := p) hAn y₀ hh hs
  have valA (hB : ord 247401 < 2*a) : A ≠ 0 ∧ ord A = ord 247401 := by
    have hl : ord (-247401) < ord (t^2) := by
      dsimp [ord]
      rw [padicValRat.neg, padicValRat.pow]
      exact hB
    simpa only [A, sub_eq_add_neg, add_comm, ord, padicValRat.neg] using
      singleValAdd (p := p) (by norm_num : (-247401 : ℚ) ≠ 0) (pow_ne_zero _ t₀) hl
  change (a-ord 1309)%4=0 ∧ (b-ord 85)%4=0 ∧ (c-ord 385)%4=0
  by_cases aneg : a < 0
  · have be : b = a := by
      by_contra hb
      have := eab (Ne.symm hb)
      omega
    have ce : c = a := by
      by_contra hc'
      have := eac (Ne.symm hc')
      omega
    have hl : ord (t^2) < ord (-247401) := by
      dsimp [ord]
      rw [padicValRat.pow, padicValRat.neg]
      change 2*a < ord 247401
      omega
    have ⟨hAn,hAval⟩ : A ≠ 0 ∧ ord A = 2*a := by
      simpa only [A, a, sub_eq_add_neg, ord, padicValRat.pow, Nat.cast_ofNat] using
        singleValAdd (p := p) (pow_ne_zero _ t₀) (by norm_num : (-247401 : ℚ) ≠ 0) hl
    have hv := test hAn (by rw [hAval]; omega)
    rw [hAval] at hv
    have d0 : 0 ≤ ord 1309 ∧ ord 1309 ≤ 1 :=
      singleValNatSquarefree (p := p) (by decide +kernel : Squarefree (1309 : ℕ))
    have d1 : 0 ≤ ord 85 ∧ ord 85 ≤ 1 :=
      singleValNatSquarefree (p := p) (by decide +kernel : Squarefree (85 : ℕ))
    have d2 : 0 ≤ ord 385 ∧ ord 385 ≤ 1 :=
      singleValNatSquarefree (p := p) (by decide +kernel : Squarefree (385 : ℕ))
    omega
  have bpos : 0 ≤ b := by
    by_contra! hneg
    have := eab (by omega)
    omega
  have cpos : 0 ≤ c := by
    by_contra! hneg
    have := eac (by omega)
    omega
  by_cases hbad : p ∣ 39270
  · rcases prime_of_bad_divisor hp hbad with k | k | k | k | k | k <;> subst p
    · obtain ⟨v0,v1,v2,v51,v4851,v4800⟩ : ord 1309 = 0 ∧ ord 85 = 0 ∧ ord 385 = 0 ∧ ord 51 = 0 ∧ ord 4851 = 0 ∧ ord 4800 = 6 := by decide +kernel
      simp only [v0,v1,v2,v51,v4851,v4800, sub_zero] at pa pb pc lab lac lbc eab eac ebc ⊢
      have qv := twist t₃ (by norm_num) hq
      have v22 : padicValRat 2 22 = 1 := by decide +kernel
      change ord (t+99) = ord 22 + 2*ord q at qv
      rw [show ord 22 = 1 from v22] at qv
      have de := shift_vals (p := 2) t₁ t₃ (by norm_num : (48 : ℚ) ≠ 0) (by ring)
      change ValShift b (ord (t+99)) (ord 48) at de
      have v48 : ord 48 = 4 := by decide +kernel
      rw [v48] at de
      obtain ⟨_,de⟩ := de
      have bb := de (by omega)
      have bc : b = c := by
        by_contra hne
        have := ebc hne
        omega
      omega
    · obtain ⟨v0,v1,v2,v51,v4851,v4800⟩ : ord 1309 = 0 ∧ ord 85 = 0 ∧ ord 385 = 0 ∧ ord 51 = 1 ∧ ord 4851 = 2 ∧ ord 4800 = 1 := by decide +kernel
      simp only [v0,v1,v2,v51,v4851,v4800, sub_zero] at pa pb pc lab lac lbc eab eac ebc ⊢
      have ab : a = b := by
        by_contra hne
        have := eab hne
        omega
      have ac : a = c := by
        by_contra hne
        have := eac hne
        omega
      omega
    · obtain ⟨v0,v1,v2,v51,v4851,v4800⟩ : ord 1309 = 0 ∧ ord 85 = 1 ∧ ord 385 = 1 ∧ ord 51 = 0 ∧ ord 4851 = 0 ∧ ord 4800 = 2 := by decide +kernel
      simp only [v0,v1,v2,v51,v4851,v4800, sub_zero] at pa pb pc lab lac lbc eab eac ebc ⊢
      have bc : b = c := by
        by_contra hne
        have := ebc hne
        omega
      omega
    · obtain ⟨v0,v1,v2,v51,v4851,v4800⟩ : ord 1309 = 1 ∧ ord 85 = 0 ∧ ord 385 = 1 ∧ ord 51 = 0 ∧ ord 4851 = 2 ∧ ord 4800 = 0 := by decide +kernel
      simp only [v0,v1,v2,v51,v4851,v4800, sub_zero] at pa pb pc lab lac lbc eab eac ebc ⊢
      have ac : a = c := by
        by_contra hne
        have := eac hne
        omega
      omega
    · obtain ⟨v0,v1,v2,v51,v4851,v4800⟩ : ord 1309 = 1 ∧ ord 85 = 0 ∧ ord 385 = 1 ∧ ord 51 = 0 ∧ ord 4851 = 1 ∧ ord 4800 = 0 := by decide +kernel
      simp only [v0,v1,v2,v51,v4851,v4800, sub_zero] at pa pb pc lab lac lbc eab eac ebc ⊢
      have va : 1 ≤ a := by omega
      have vc : 1 ≤ c := by omega
      have vb : b = 0 := by omega
      have vB : ord 247401 = 1 := by decide +kernel
      obtain ⟨An,Av⟩ := valA (by rw [vB]; omega)
      rw [vB] at Av
      obtain ⟨hl,hr⟩ := near_collision_mod_four (h := h) va vc lac (by omega)
        (fun hh => by
          have htest := test An (by rw [Av]; exact hh)
          rw [Av] at htest
          exact htest)
      exact ⟨hl, by omega, hr⟩
    · obtain ⟨v0,v1,v2,v51,v4851,v4800⟩ : ord 1309 = 1 ∧ ord 85 = 1 ∧ ord 385 = 0 ∧ ord 51 = 1 ∧ ord 4851 = 0 ∧ ord 4800 = 0 := by decide +kernel
      simp only [v0,v1,v2,v51,v4851,v4800, sub_zero] at pa pb pc lab lac lbc eab eac ebc ⊢
      have va : 1 ≤ a := by omega
      have vb : 1 ≤ b := by omega
      have vc : c = 0 := by omega
      have vB : ord 247401 = 1 := by decide +kernel
      obtain ⟨An,Av⟩ := valA (by rw [vB]; omega)
      rw [vB] at Av
      obtain ⟨hl,hr⟩ := near_collision_mod_four (h := h) va vb lab (by omega)
        (fun hh => by
          have htest := test An (by rw [Av]; exact hh)
          rw [Av] at htest
          exact htest)
      exact ⟨hl, hr, by omega⟩
  · have unit (k : ℕ) (hk : k ∣ 39270^6) : ord (k : ℚ) = 0 :=
      singleValNatUnit (fun hd => hbad (hp.dvd_of_dvd_pow (hd.trans hk)))
    have v0 : ord 1309 = 0 := unit 1309 (by decide)
    have v1 : ord 85 = 0 := unit 85 (by decide)
    have v2 : ord 385 = 0 := unit 385 (by decide)
    have v51 : ord 51 = 0 := unit 51 (by decide)
    have v4851 : ord 4851 = 0 := unit 4851 (by decide)
    have v4800 : ord 4800 = 0 := unit 4800 (by decide)
    simp only [v0,v1,v2,v51,v4851,v4800,sub_zero] at pa pb pc lab lac lbc ⊢
    have sub_nonneg (k : ℕ) : 0 ≤ ord (t-(k : ℚ)) := by
      by_cases hk : t-(k : ℚ) = 0
      · simp [hk, ord]
      · have hk' : t + (-(k : ℚ)) ≠ 0 := by simpa only [sub_eq_add_neg] using hk
        have le := padicValRat.min_le_padicValRat_add (p := p) hk'
        change min (ord t) (ord (-(k : ℚ))) ≤ ord (t+(-(k : ℚ))) at le
        rw [show ord (-(k : ℚ)) = ord (k : ℚ) from padicValRat.neg _] at le
        have := nonneg k
        rw [sub_eq_add_neg]
        omega
    by_cases hap : 0 < a
    · have hB : ord 247401 = 0 := unit 247401 (by decide)
      obtain ⟨hn,ea⟩ := valA (by rw [hB]; omega)
      rw [hB] at ea
      have hv := test hn (by rw [ea]; omega)
      rw [ea] at hv
      omega
    by_cases hbp : 0 < b
    · have hB : ord 244800 = 0 := unit 244800 (by decide)
      have eq : A = (t+51)*(t-51)+(-244800) := by dsimp [A]; ring
      obtain ⟨hn,ea⟩ := unit_plus_product (p := p) (z := t-51) hbp
        (by simpa only [Nat.cast_ofNat] using sub_nonneg 51)
        (show ord (-244800) = 0 by simpa only [ord, padicValRat.neg] using hB)
        (by norm_num : (-244800 : ℚ) ≠ 0)
      rw [← eq] at hn ea
      change ord A = 0 at ea
      have hv := test hn (by rw [ea]; omega)
      rw [ea] at hv
      omega
    by_cases hcp : 0 < c
    · have hB : ord 23284800 = 0 := unit 23284800 (by decide)
      have eq : A = (t+4851)*(t-4851)+23284800 := by dsimp [A]; ring
      obtain ⟨hn,ea⟩ := unit_plus_product (p := p) (z := t-4851) hcp
        (by simpa only [Nat.cast_ofNat] using sub_nonneg 4851) hB
        (by norm_num : (23284800 : ℚ) ≠ 0)
      rw [← eq] at hn ea
      change ord A = 0 at ea
      have hv := test hn (by rw [ea]; omega)
      rw [ea] at hv
      omega
    omega

#print axioms fourth_power_valuations

end MagicSquares.Witness.EdgeSieve
