import MagicSquareResearch.Corner195

/-! Dyadic restrictions on the secant of the three product roots of a square box. -/

namespace MagicSquareSecantDyadic

open MagicSquareCorner

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local notation "ord₂" => padicValRat 2

private theorem val_two : ord₂ 2 = 1 := padicValRat.self (by decide)

private theorem val_four : ord₂ 4 = 2 := by
  rw [show (4 : ℚ) = 2 ^ 2 by norm_num, padicValRat.pow, val_two]
  norm_num

private theorem val_eight : ord₂ 8 = 3 := by
  rw [show (8 : ℚ) = 2 ^ 3 by norm_num, padicValRat.pow, val_two]
  norm_num

private theorem val_sub {x y : ℚ} (h : x - y ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hv : ord₂ x ≠ ord₂ y) : ord₂ (x - y) = min (ord₂ x) (ord₂ y) := by
  rw [sub_eq_add_neg] at h ⊢
  simpa only [padicValRat.neg] using
    padicValRat.add_eq_min h hx (neg_ne_zero.mpr hy) (by simpa only [padicValRat.neg] using hv)

private theorem odd_square {a : ℤ} (ha : ¬(2 : ℤ) ∣ a) : (a : ZMod 8) ^ 2 = 1 := by
  have h : ∀ t : ZMod 8, t.val % 2 = 1 → t ^ 2 = 1 := by decide +kernel
  have val := ZMod.val_intCast (n := 8) a
  exact h a (by omega)

private theorem square_unit_num_den {q : ℚ} (hq : q ≠ 0) (hv : ord₂ q = 0) :
    ¬(2 : ℤ) ∣ q.num ∧ ¬2 ∣ q.den := by
  have hn : q.num.natAbs ≠ 0 := by
    have := Rat.num_ne_zero.mpr hq
    omega
  have e : padicValNat 2 q.num.natAbs = padicValNat 2 q.den := by
    change (↑(padicValNat 2 q.num.natAbs) : ℤ) - ↑(padicValNat 2 q.den) = 0 at hv
    omega
  have iff_dvd : 2 ∣ q.num.natAbs ↔ 2 ∣ q.den := by
    rw [dvd_iff_padicValNat_ne_zero hn, dvd_iff_padicValNat_ne_zero q.den_ne_zero, e]
  have hd : ¬2 ∣ q.den := by
    intro hd
    have hg := Nat.dvd_gcd (iff_dvd.mpr hd) hd
    rw [q.reduced.gcd_eq_one] at hg
    omega
  refine ⟨fun h => hd (iff_dvd.mp ?_), hd⟩
  simpa using Int.natAbs_dvd_natAbs.mpr h

private theorem val_integer_exact {c : ℤ} {n : ℕ} (hc : c ≠ 0)
    (hd : (2 : ℤ) ^ n ∣ c) (hu : ¬(2 : ℤ) ^ (n + 1) ∣ c) :
    ord₂ (c : ℚ) = n := by
  have hc' : c.natAbs ≠ 0 := by omega
  have hlow : n ≤ padicValNat 2 c.natAbs := (padicValNat_dvd_iff_le (p := 2) hc').mp
    (by simpa using Int.natAbs_dvd_natAbs.mpr hd)
  have hhigh : ¬n + 1 ≤ padicValNat 2 c.natAbs := by
    intro h
    apply hu
    apply Int.natAbs_dvd_natAbs.mp
    simpa using (padicValNat_dvd_iff_le (p := 2) hc').mpr h
  rw [padicValRat.of_int]
  change (↑(padicValNat 2 c.natAbs) : ℤ) = ↑n
  omega

private theorem val_unit_square_add_sub {q : ℚ} (hq : q ≠ 0) (hv : ord₂ q = 0) :
    ord₂ (q ^ 2 + 1) = 1 ∧ (q ^ 2 - 1 ≠ 0 → 3 ≤ ord₂ (q ^ 2 - 1)) := by
  obtain ⟨hn, hd⟩ := square_unit_num_den hq hv
  let d : ℤ := q.den
  have hd0 : d ≠ 0 := by dsimp [d]; exact_mod_cast q.den_ne_zero
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd0
  have hdI : ¬(2 : ℤ) ∣ d := by dsimp [d]; exact_mod_cast hd
  have hvd : ord₂ (d : ℚ) = 0 := by
    rw [padicValRat.of_int]
    change (↑(padicValNat 2 q.den) : ℤ) = 0
    simp [padicValNat.eq_zero_of_not_dvd hd]
  have hfrac : q = (q.num : ℚ) / d := by simpa [d] using q.num_div_den.symm
  have vfrac {c : ℤ} (hc : c ≠ 0) : ord₂ ((c : ℚ) / (d : ℚ) ^ 2) = ord₂ (c : ℚ) := by
    rw [padicValRat.div (by exact_mod_cast hc) (pow_ne_zero _ hdQ), padicValRat.pow, hvd]
    ring
  have dn := odd_square hn
  have dd := odd_square hdI
  constructor
  · let c : ℤ := q.num ^ 2 + d ^ 2
    have hc : c ≠ 0 := (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hd0)).ne'
    have mod8 : ((c - 2 : ℤ) : ZMod 8) = 0 := by
      push_cast [c]
      rw [dn, dd]
      ring
    have dvd8 := (ZMod.intCast_zmod_eq_zero_iff_dvd (c - 2) 8).mp mod8
    have frac : q ^ 2 + 1 = (c : ℚ) / (d : ℚ) ^ 2 := by
      rw [hfrac]
      push_cast [c]
      field_simp
    rw [frac, vfrac hc]
    exact val_integer_exact hc (by norm_num; omega) (by norm_num; omega)
  · intro h
    let c : ℤ := q.num ^ 2 - d ^ 2
    have frac : q ^ 2 - 1 = (c : ℚ) / (d : ℚ) ^ 2 := by
      rw [hfrac]
      push_cast [c]
      field_simp
    have hc : c ≠ 0 := fun eq => h (by simp [frac, eq])
    have mod8 : (c : ZMod 8) = 0 := by push_cast [c]; rw [dn, dd, sub_self]
    have dvd8 := (ZMod.intCast_zmod_eq_zero_iff_dvd c 8).mp mod8
    have hc' : c.natAbs ≠ 0 := by omega
    have hb : 3 ≤ padicValNat 2 c.natAbs := (padicValNat_dvd_iff_le hc').mp
      (by simpa using Int.natAbs_dvd_natAbs.mpr dvd8)
    rw [frac, vfrac hc, padicValRat.of_int]
    exact_mod_cast hb

theorem offset_valuation {u : ℚ} (hu : 0 < u) (hu' : u < 1)
    (hp : IsSquare (1 + u)) (hm : IsSquare (1 - u)) : 3 ≤ ord₂ u := by
  obtain ⟨x, hx⟩ := (isSquare_iff_exists_sq _).mp hp
  obtain ⟨y, hy⟩ := (isSquare_iff_exists_sq _).mp hm
  have hx0 : x ≠ 0 := by intro e; simp [e] at hx; linarith
  have hy0 : y ≠ 0 := by intro e; simp [e] at hy; linarith
  have hs : x ^ 2 + y ^ 2 = 2 := by linarith
  have ve : ord₂ (x ^ 2) ≠ ord₂ (y ^ 2) → False := by
    intro hv
    have h := padicValRat.add_eq_min (p := 2) (show x ^ 2 + y ^ 2 ≠ 0 by rw [hs]; norm_num)
      (pow_ne_zero _ hx0) (pow_ne_zero _ hy0) hv
    rw [hs, val_two, padicValRat.pow, padicValRat.pow] at h
    norm_num at h
    omega
  have eq : ord₂ x = ord₂ y := by
    have h := not_ne_iff.mp ve
    rw [padicValRat.pow, padicValRat.pow] at h
    norm_num at h
    omega
  have hvq : ord₂ (x / y) = 0 := by rw [padicValRat.div hx0 hy0, eq, sub_self]
  have hq := (val_unit_square_add_sub (div_ne_zero hx0 hy0) hvq).1
  have factor : x ^ 2 + y ^ 2 = y ^ 2 * ((x / y) ^ 2 + 1) := by field_simp
  have hz : (x / y) ^ 2 + 1 ≠ 0 := by positivity
  have hval := congrArg (padicValRat 2) (hs.symm.trans factor)
  rw [val_two, padicValRat.mul (pow_ne_zero _ hy0) hz, padicValRat.pow, hq] at hval
  norm_num at hval
  have hunit : ord₂ x = 0 := by omega
  have hdiff : x ^ 2 - 1 = u := by linarith
  have h := (val_unit_square_add_sub hx0 hunit).2 (by rw [hdiff]; exact hu.ne')
  rwa [hdiff] at h

private theorem level_unit {s v t : ℚ} (hs : s ≠ 0) (hv : v ≠ 0) (ht : t ≠ 0)
    (us : ord₂ s = 0) (iv : 0 < ord₂ v) (eq : t ^ 2 = s ^ 2 - v ^ 2) : ord₂ t = 0 := by
  have hne : s ^ 2 - v ^ 2 ≠ 0 := eq ▸ pow_ne_zero _ ht
  have h := val_sub hne (pow_ne_zero _ hs) (pow_ne_zero _ hv) (by simp [us]; omega)
  rw [← eq, padicValRat.pow, padicValRat.pow, padicValRat.pow, us] at h
  norm_num at h
  omega

private theorem paired_vals {s t : ℚ} {a : ℤ} (hs : s ≠ 0) (ht : t ≠ 0)
    (ha : 1 < a) (hst : s + t ≠ 0) (hadd : ord₂ (s + t) = 1)
    (hmul : ord₂ s + ord₂ t = 1 + a) :
    (ord₂ s = 1 ∧ ord₂ t = a) ∨ (ord₂ s = a ∧ ord₂ t = 1) := by
  have le := padicValRat.min_le_padicValRat_add (p := 2) hst
  by_cases eq : ord₂ s = ord₂ t
  · omega
  · have v := padicValRat.add_eq_min hst hs ht eq
    omega

private theorem large_add {c x y : ℚ} (hc : c ≠ 0) (hne : c + (x + y) ≠ 0)
    (hx : ord₂ c < ord₂ x) (hy : ord₂ c < ord₂ y) :
    ord₂ (c + (x + y)) = ord₂ c := by
  by_cases h : x + y = 0
  · simp [h]
  · exact padicValRat.add_eq_of_lt hne hc h (padicValRat.lt_add_of_lt h hx hy)

/-- The unit cases identify the valuations of the distances from the two signs. -/
def SecantLaw (u v k : ℚ) : Prop :=
  (ord₂ k = 0 ∧ (ord₂ (k - 1) = ord₂ u ∨ ord₂ (k + 1) = ord₂ u + 2 * ord₂ v)) ∨
    ord₂ k = ord₂ u - 1 ∨ ord₂ k = 1 - ord₂ u

theorem secant_law {u v l m r : ℚ} (hu : 0 < u) (hv : 0 < v) (huv : u + v < 1)
    (au : 3 ≤ ord₂ u) (av : 3 ≤ ord₂ v)
    (hl : 0 < l) (hm : 0 < m) (hr : 0 < r)
    (el : l ^ 2 = (1 - u) ^ 2 - v ^ 2) (em : m ^ 2 = 1 - v ^ 2)
    (er : r ^ 2 = (1 + u) ^ 2 - v ^ 2) :
    SecantLaw u v ((r - m) / (l - m)) := by
  have low : 0 < 1 - u := by linarith
  have high : 0 < 1 + u := by linarith
  have vl : ord₂ l = 0 := level_unit low.ne' hv.ne' hl.ne'
    (by rw [val_sub low.ne' one_ne_zero hu.ne' (by simp; omega)]; simp; omega)
    (by omega) el
  have vm : ord₂ m = 0 := level_unit one_ne_zero hv.ne' hm.ne' (padicValRat.one)
    (by omega) (by simpa using em)
  have vr : ord₂ r = 0 := level_unit high.ne' hv.ne' hr.ne'
    (by simpa using padicValRat.add_eq_of_lt high.ne' one_ne_zero hu.ne' (by simp; omega))
    (by omega) er
  have plus : ord₂ (2 + u) = 1 := by
    rw [padicValRat.add_eq_of_lt (by positivity) (by norm_num) hu.ne' (by rw [val_two]; omega), val_two]
  have minus : ord₂ (2 - u) = 1 := by
    rw [val_sub (by linarith) (by norm_num) hu.ne' (by rw [val_two]; omega), val_two]
    omega
  have rprod : (r - m) * (r + m) = u * (2 + u) := by linear_combination er - em
  have lprod : (l - m) * (l + m) = -(u * (2 - u)) := by linear_combination el - em
  have hr0 : r - m ≠ 0 := by
    intro eq
    rw [eq, zero_mul] at rprod
    exact (by positivity : 0 < u * (2 + u)).ne' rprod.symm
  have hl0 : l - m ≠ 0 := by
    intro eq
    rw [eq, zero_mul] at lprod
    have hp : 0 < u * (2 - u) := mul_pos hu (by linarith)
    linarith
  have rp : r + m ≠ 0 := by positivity
  have lp : l + m ≠ 0 := by positivity
  have evalR : ord₂ (r - m) + ord₂ (r + m) = 1 + ord₂ u := by
    rw [← padicValRat.mul hr0 rp, rprod, padicValRat.mul hu.ne' (by positivity), plus, add_comm]
  have evalL : ord₂ (l - m) + ord₂ (l + m) = 1 + ord₂ u := by
    rw [← padicValRat.mul hl0 lp, lprod, padicValRat.neg,
      padicValRat.mul hu.ne' (by linarith), minus, add_comm]
  have pairsR := paired_vals hr0 rp (by omega : 1 < ord₂ u) (by linarith : r - m + (r + m) ≠ 0)
    (by rw [show r - m + (r + m) = 2 * r by ring, padicValRat.mul (by norm_num) hr.ne', val_two, vr]; ring)
    evalR
  have pairsL := paired_vals hl0 lp (by omega : 1 < ord₂ u) (by linarith : l - m + (l + m) ≠ 0)
    (by rw [show l - m + (l + m) = 2 * l by ring, padicValRat.mul (by norm_num) hl.ne', val_two, vl]; ring)
    evalL
  let k := (r - m) / (l - m)
  have vk : ord₂ k = ord₂ (r - m) - ord₂ (l - m) := padicValRat.div hr0 hl0
  change SecantLaw u v k
  rcases pairsR with ⟨rd, rs⟩ | ⟨rd, rs⟩ <;> rcases pairsL with ⟨ld, ls⟩ | ⟨ld, ls⟩
  · left
    refine ⟨by omega, Or.inl ?_⟩
    have sum : ord₂ (r + l) = 1 := by
      have e : r + l = -(2 * m) + ((r + m) + (l + m)) := by ring
      have v2m : ord₂ (-(2 * m)) = 1 := by
        rw [padicValRat.neg, padicValRat.mul (by norm_num) hm.ne', val_two, vm, add_zero]
      have neg2m : -(2 * m) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (by norm_num) hm.ne')
      rw [e, large_add neg2m (by rw [← e]; positivity)
        (by rw [v2m, rs]; omega) (by rw [v2m, ls]; omega), v2m]
    have prod : (r - l) * (r + l) = 4 * u := by linear_combination er - el
    have hrl : r - l ≠ 0 := by intro e; rw [e, zero_mul] at prod; linarith
    have ev := congrArg (padicValRat 2) prod
    rw [padicValRat.mul hrl (by positivity), padicValRat.mul (by norm_num) hu.ne',
      val_four, sum] at ev
    have sub : k - 1 = (r - l) / (l - m) := by dsimp [k]; field_simp; ring
    rw [sub, padicValRat.div hrl hl0, ld]
    omega
  · right; right
    omega
  · right; left
    omega
  · left
    refine ⟨by omega, Or.inr ?_⟩
    let delta := r * l - (m ^ 2 - u ^ 2)
    let sigma := r * l + (m ^ 2 - u ^ 2)
    have identity : delta * sigma = -(4 * u ^ 2 * v ^ 2) := by
      have r' : r ^ 2 = m ^ 2 + u ^ 2 + 2 * u := by linear_combination er - em
      have l' : l ^ 2 = m ^ 2 + u ^ 2 - 2 * u := by linear_combination el - em
      dsimp [delta, sigma]
      rw [show (r * l - (m ^ 2 - u ^ 2)) * (r * l + (m ^ 2 - u ^ 2)) =
        r ^ 2 * l ^ 2 - (m ^ 2 - u ^ 2) ^ 2 by ring, r', l']
      linear_combination 4 * u ^ 2 * em
    have delta0 : delta ≠ 0 := (mul_ne_zero_iff.mp (identity ▸ neg_ne_zero.mpr
      (by positivity : 4 * u ^ 2 * v ^ 2 ≠ 0))).1
    have sprod : ((r - m) + (l - m)) * (r + l + 2 * m) = 2 * delta := by
      dsimp [delta]
      linear_combination er + el - 2 * em
    have s0 : (r - m) + (l - m) ≠ 0 := by
      intro e
      rw [e, zero_mul] at sprod
      exact mul_ne_zero (by norm_num) delta0 sprod.symm
    have sBig := padicValRat.min_le_padicValRat_add (p := 2) s0
    rw [rd, ld, min_self] at sBig
    have splus : ord₂ (r + l + 2 * m) = 2 := by
      have e : r + l + 2 * m = 4 * m + ((r - m) + (l - m)) := by ring
      have v4m : ord₂ (4 * m) = 2 := by
        rw [padicValRat.mul (by norm_num) hm.ne', val_four, vm, add_zero]
      rw [e, padicValRat.add_eq_of_lt (by rw [← e]; positivity) (by positivity) s0
        (by rw [v4m]; omega), v4m]
    have sVal := congrArg (padicValRat 2) sprod
    rw [padicValRat.mul s0 (by positivity), splus,
      padicValRat.mul (by norm_num) delta0, val_two] at sVal
    have t0 : m ^ 2 - u ^ 2 ≠ 0 := by
      have pos : 0 < (1 - u - v) * (1 + u + v) := mul_pos (by linarith) (by linarith)
      nlinarith only [pos, em, mul_pos hu hv]
    have vt : ord₂ (m ^ 2 - u ^ 2) = 0 := by
      rw [val_sub t0 (pow_ne_zero _ hm.ne') (pow_ne_zero _ hu.ne') (by simp [vm]; omega)]
      simp [vm]
      omega
    have sigma0 : sigma ≠ 0 := (mul_ne_zero_iff.mp (identity ▸ neg_ne_zero.mpr
      (by positivity : 4 * u ^ 2 * v ^ 2 ≠ 0))).2
    have sigmaVal : ord₂ sigma = 1 := by
      have e : sigma = 2 * (m ^ 2 - u ^ 2) + delta := by dsimp [sigma, delta]; ring
      have val : ord₂ (2 * (m ^ 2 - u ^ 2)) = 1 := by
        rw [padicValRat.mul (by norm_num) t0, val_two, vt, add_zero]
      rw [e, padicValRat.add_eq_of_lt (e ▸ sigma0) (mul_ne_zero (by norm_num) t0) delta0
        (by rw [val]; omega), val]
    have hvprod := congrArg (padicValRat 2) identity
    rw [padicValRat.mul delta0 sigma0, sigmaVal, padicValRat.neg,
      padicValRat.mul (by positivity) (pow_ne_zero _ hv.ne'),
      padicValRat.mul (by norm_num) (pow_ne_zero _ hu.ne'), val_four,
      padicValRat.pow, padicValRat.pow] at hvprod
    norm_num at hvprod
    have add : k + 1 = ((r - m) + (l - m)) / (l - m) := by dsimp [k]; field_simp
    rw [add, padicValRat.div s0 hl0, ld]
    omega

theorem box_offset_valuations {u v : ℚ} (h : Box u v) (hu : 0 < u) (hv : 0 < v)
    (huv : u + v < 1) : 3 ≤ ord₂ u ∧ 3 ≤ ord₂ v := by
  have uPlus := (h 1 0 (by decide) (by decide) (by decide) (by decide)).2
  have uMinus := (h (-1) 0 (by decide) (by decide) (by decide) (by decide)).2
  have vPlus := (h 0 1 (by decide) (by decide) (by decide) (by decide)).2
  have vMinus := (h 0 (-1) (by decide) (by decide) (by decide) (by decide)).2
  exact ⟨offset_valuation hu (by linarith) (by simpa using uPlus)
    (by simpa [sub_eq_add_neg] using uMinus),
    offset_valuation hv (by linarith) (by simpa using vPlus)
    (by simpa [sub_eq_add_neg] using vMinus)⟩

theorem box_secant_law {u v l m r : ℚ} (box : Box u v)
    (hu : 0 < u) (hv : 0 < v) (huv : u + v < 1)
    (hl : 0 < l) (hm : 0 < m) (hr : 0 < r)
    (el : l ^ 2 = (1 - u) ^ 2 - v ^ 2) (em : m ^ 2 = 1 - v ^ 2)
    (er : r ^ 2 = (1 + u) ^ 2 - v ^ 2) :
    SecantLaw u v ((r - m) / (l - m)) ∧
      ord₂ ((r - m) / (l - m)) ≠ 1 ∧ ord₂ ((r - m) / (l - m)) ≠ -1 := by
  obtain ⟨au, av⟩ := box_offset_valuations box hu hv huv
  have law := secant_law hu hv huv au av hl hm hr el em er
  refine ⟨law, ?_⟩
  rcases law with h | h | h <;> omega

private theorem level_roots {u v : ℚ} (box : Box u v) (i : ℤ) (lo : -1 ≤ i) (hi : i ≤ 1) :
    ∃ t : ℚ, 0 < t ∧ t ^ 2 = (1 + (i : ℚ) * u) ^ 2 - v ^ 2 := by
  obtain ⟨hp, sp⟩ := box i 1 lo hi (by decide) (by decide)
  obtain ⟨hn, sn⟩ := box i (-1) lo hi (by decide) (by decide)
  obtain ⟨p, ep⟩ := (isSquare_iff_exists_sq _).mp sp
  obtain ⟨q, eq⟩ := (isSquare_iff_exists_sq _).mp sn
  have hp0 : p ≠ 0 := by intro h; rw [ep, h] at hp; norm_num at hp
  have hq0 : q ≠ 0 := by intro h; rw [eq, h] at hn; norm_num at hn
  refine ⟨|p * q|, abs_pos.mpr (mul_ne_zero hp0 hq0), ?_⟩
  rw [sq_abs, mul_pow, ← ep, ← eq]
  norm_num
  ring

theorem box_secant {u v : ℚ} (box : Box u v) (hu : 0 < u) (hv : 0 < v) (huv : u + v < 1) :
    ∃ l m r : ℚ, 0 < l ∧ 0 < m ∧ 0 < r ∧
      l ^ 2 = (1 - u) ^ 2 - v ^ 2 ∧ m ^ 2 = 1 - v ^ 2 ∧ r ^ 2 = (1 + u) ^ 2 - v ^ 2 ∧
      SecantLaw u v ((r - m) / (l - m)) := by
  obtain ⟨l, hl, el⟩ := level_roots box (-1) (by decide) (by decide)
  obtain ⟨m, hm, em⟩ := level_roots box 0 (by decide) (by decide)
  obtain ⟨r, hr, er⟩ := level_roots box 1 (by decide) (by decide)
  norm_num at el em er
  have el' : l ^ 2 = (1 - u) ^ 2 - v ^ 2 := by simpa [sub_eq_add_neg] using el
  exact ⟨l, m, r, hl, hm, hr, el', em, er, (box_secant_law box hu hv huv hl hm hr el' em er).1⟩


private theorem mod_eight_of_near_integer {k : ℚ} {s : ℤ} (hk0 : k ≠ 0) (hk : ord₂ k = 0)
    (h : 3 ≤ ord₂ (k - (s : ℚ))) :
    (k.num : ZMod 8) = (s : ZMod 8) * (k.den : ZMod 8) := by
  obtain ⟨_, odd⟩ := square_unit_num_den hk0 hk
  let d : ℤ := k.den
  let c : ℤ := k.num - s * d
  have d0 : (d : ℚ) ≠ 0 := by dsimp [d]; exact_mod_cast k.den_ne_zero
  have vd : ord₂ (d : ℚ) = 0 := by
    rw [padicValRat.of_int]
    change (↑(padicValNat 2 k.den) : ℤ) = 0
    simp [padicValNat.eq_zero_of_not_dvd odd]
  have frac : k - (s : ℚ) = (c : ℚ) / d := by
    have e : k = (k.num : ℚ) / d := by simpa [d] using k.num_div_den.symm
    rw [e]
    push_cast [c]
    field_simp
  have c0 : c ≠ 0 := by
    intro e
    rw [frac, e, Int.cast_zero, zero_div, padicValRat.zero] at h
    omega
  have hnat : c.natAbs ≠ 0 := by omega
  rw [frac, padicValRat.div (by exact_mod_cast c0) d0, vd, sub_zero, padicValRat.of_int] at h
  have hnatval : 3 ≤ padicValNat 2 c.natAbs := by exact_mod_cast h
  have hn := (padicValNat_dvd_iff_le (p := 2) hnat).mpr hnatval
  have hi : (8 : ℤ) ∣ c := Int.natAbs_dvd_natAbs.mp (by simpa using hn)
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd c 8).mpr hi
  push_cast [c, d] at hz
  exact sub_eq_zero.mp hz

theorem unit_secant_mod_eight {u v k : ℚ} (law : SecantLaw u v k)
    (au : 3 ≤ ord₂ u) (av : 3 ≤ ord₂ v) (hk : ord₂ k = 0) :
    (k.num : ZMod 8) = (k.den : ZMod 8) ∨ (k.num : ZMod 8) = -(k.den : ZMod 8) := by
  rcases law with h | h | h
  · rcases h.2 with near | near
    · have h0 : k ≠ 0 := by
        intro e
        rw [e, zero_sub, padicValRat.neg, padicValRat.one] at near
        omega
      exact Or.inl (by simpa using mod_eight_of_near_integer (s := 1) h0 hk (by simpa [near] using au))
    · have h0 : k ≠ 0 := by
        intro e
        rw [e, zero_add, padicValRat.one] at near
        omega
      have hnear : 3 ≤ ord₂ (k - ((-1 : ℤ) : ℚ)) := by
        simp [sub_eq_add_neg, near]
        omega
      exact Or.inr (by simpa using mod_eight_of_near_integer h0 hk hnear)
  · omega
  · omega

#print axioms unit_secant_mod_eight
#print axioms offset_valuation
#print axioms secant_law
#print axioms box_offset_valuations
#print axioms box_secant_law
#print axioms box_secant

end MagicSquareSecantDyadic
