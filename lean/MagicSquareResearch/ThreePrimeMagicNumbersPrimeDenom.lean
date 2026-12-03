import MagicSquareResearch.ThreePrimeResidualSplit

/-! A rational square at prime-square denominator would have to equal the
polynomial part of its Laurent expansion at infinity. -/
namespace ThreePrimeResidual.MagicNumbers

private theorem abs_lt_of_small_sub {a b k : ℤ} (h : |a|+|b|<k) : |a-b|<k := by
  have H := abs_add_le a (-b)
  rw [sub_eq_add_neg]
  exact lt_of_le_of_lt (by simpa only [abs_neg] using H) h

/-- At most one of the two differences can contain the prime. If its
entire prime power is larger than both differences, one vanishes. -/
theorem square_eq_of_prime_power {p : ℕ} (hp : p.Prime) {n : ℕ} {a b : ℤ}
    (free : ¬ (p:ℤ) ∣ 2*b) (dvd : (p:ℤ)^n ∣ a^2-b^2)
    (small : |a|+|b| < (p:ℤ)^n) : a^2=b^2 := by
  have cop {z : ℤ} (h : ¬ (p:ℤ) ∣ z) : IsCoprime ((p:ℤ)^n) z := by
    have H : ¬ p ∣ z.natAbs := by
      intro hd
      exact h (Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast] using hd))
    have L : IsCoprime (p:ℤ) z := by
      apply Int.isCoprime_iff_nat_coprime.mpr
      simpa only [Int.natAbs_natCast] using hp.coprime_iff_not_dvd.mpr H
    exact L.pow_left
  have product : (p:ℤ)^n ∣ (a-b)*(a+b) := by
    convert dvd using 1 <;> ring
  have smallzero {z : ℤ} (hz : |z|<(p:ℤ)^n) (hd : (p:ℤ)^n∣z) : z=0 := by
    by_contra nz
    have h := Int.le_of_dvd (abs_pos.mpr nz) (hd.trans (self_dvd_abs z))
    omega
  by_cases hab : (p:ℤ) ∣ a-b
  · have hnot : ¬ (p:ℤ) ∣ a+b := by
      intro h
      apply free
      rw [show 2*b=(a+b)-(a-b) by ring]
      exact dvd_sub h hab
    have D := (cop hnot).dvd_of_dvd_mul_right product
    have E := smallzero (abs_lt_of_small_sub small) D
    exact congrArg (·^2) (sub_eq_zero.mp E)
  · have D := (cop hab).dvd_of_dvd_mul_left product
    have E := smallzero (lt_of_le_of_lt (abs_add_le a b) small) D
    rw [eq_neg_of_add_eq_zero_left E]
    ring

private theorem two_pow_free {p : ℕ} (hp : p.Prime) (p5 : 5≤p) (n : ℕ) :
    ¬ (p:ℤ) ∣ (2:ℤ)^n := by
  intro h
  have H := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h
  have le := Int.le_of_dvd (by decide : (0:ℤ)<2) H
  have pl : (5:ℤ)≤p := by exact_mod_cast p5
  omega

theorem free_of_leading {p : ℕ} (hp : p.Prime) (p5 : 5≤p)
    {w z g : ℤ} (hw : ¬ (p:ℤ)∣w) {n k : ℕ}
    (hg : g=(2:ℤ)^k*w^n+(p:ℤ)*z) : ¬ (p:ℤ)∣2*g := by
  intro h
  have prime := Nat.prime_iff_prime_int.mp hp
  have hg' := (prime.dvd_mul.mp h).resolve_left (by simpa using two_pow_free hp p5 1)
  have D : (p:ℤ)∣ (2:ℤ)^k*w^n := by
    rw [hg] at hg'
    simpa only [add_sub_cancel_right] using dvd_sub hg' (dvd_mul_right (p:ℤ) z)
  exact (prime.dvd_mul.mp D).elim (two_pow_free hp p5 k) (fun d => hw (prime.dvd_of_dvd_pow d))

theorem abs_of_sq_bound {h b : ℤ} (bp : 0≤b) (bound : h^2≤b^2) : |h|≤b := by
  by_contra! tooBig
  have H := mul_self_lt_mul_self bp tooBig
  nlinarith only [H,bound,sq_abs h]

theorem int_of_rat_square {x : ℚ} {n : ℤ} (h : x^2 = (n:ℚ)) :
    ∃ y : ℤ, (y:ℚ)=x := by
  refine ⟨x.num,Rat.coe_int_num_of_den_eq_one ?_⟩
  have d := congrArg Rat.den h
  rw [Rat.den_pow,Rat.den_intCast] at d
  exact (Nat.pow_eq_one.mp d).resolve_right (by decide)

/-- The CFF like-pair quotient already has no points when its argument has
denominator p² with p≥5 prime, in the closed interval [-1,1]. -/
theorem cff_like_poly_not_square {p : ℕ} (hp : p.Prime) (p5 : 5≤p)
    {w : ℤ} (bound : |w|≤(p:ℤ)^2) (free : ¬ (p:ℤ)∣w) :
    let x := (w:ℚ)/(p:ℚ)^2
    ¬ ∃ h : ℚ, h^2=16*x^6-16*x^4-4*x^2+5 := by
  dsimp only
  rintro ⟨h,hh⟩
  let P : ℤ := (p:ℤ)^2
  have Ppos : 0<P := by
    have pp : (0:ℤ)<p := by exact_mod_cast hp.pos
    exact pow_pos pp 2
  have P5 : 25≤P := by
    have pp : (5:ℤ)≤p := by exact_mod_cast p5
    dsimp [P]
    nlinarith only [mul_self_le_mul_self (show (0:ℤ)≤5 by decide) pp]
  have R : (h*(P:ℚ)^3)^2 = ((16*w^6-16*w^4*P^2-4*w^2*P^4+5*P^6:ℤ):ℚ) := by
    have p0 : (p:ℚ)≠0 := by exact_mod_cast hp.ne_zero
    push_cast [P]
    rw [mul_pow,hh]
    field_simp [p0] <;> ring
  obtain ⟨H,j⟩ := int_of_rat_square R
  rw [←j] at R
  have H2 : H^2=16*w^6-16*w^4*P^2-4*w^2*P^4+5*P^6 := by exact_mod_cast R
  let G := 4*w^3-2*w*P^2
  have w6 : w^6≤P^6 := by
    have Q := pow_le_pow_left₀ (abs_nonneg w) bound 6
    have I : |w|^6=w^6 := by rw [show 6=2*3 by decide,pow_mul,pow_mul,sq_abs]
    exact I ▸ Q
  have w3 : |w^3|≤P^3 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg w) bound 3
  have HH : |H|≤5*P^3 := by
    apply abs_of_sq_bound (by positivity)
    have w4 : 0≤w^4 := by rw [show 4=2*2 by decide,pow_mul]; exact sq_nonneg _
    have S1 := mul_nonneg w4 (sq_nonneg P)
    have S2 := mul_nonneg (sq_nonneg w) (pow_nonneg Ppos.le 4)
    nlinarith only [w6,H2,S1,S2,pow_nonneg Ppos.le 6]
  have GG : |G|≤6*P^3 := by
    calc
      _ ≤ |4*w^3|+|2*w*P^2| := by
        dsimp [G]
        calc
          _ ≤ |4*w^3-0|+|0-(2*w*P^2)| := abs_sub_le _ _ _
          _ = _ := by rw [sub_zero,abs_sub_comm 0,sub_zero]
      _ ≤ 4*P^3+2*P*P^2 := by
        rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg P)]
        norm_num
        gcongr
      _ = _ := by ring
  have small : |H|+|G|<(p:ℤ)^8 := by
    have B : 11*P^3<P*P^3 := mul_lt_mul_of_pos_right (by omega) (by positivity)
    have E : P*P^3=(p:ℤ)^8 := by dsimp [P]; ring
    rw [←E]
    linarith only [B,HH,GG]
  have gfree : ¬ (p:ℤ)∣2*G := by
    apply free_of_leading hp p5 free (n:=3) (k:=2) (z:= -2*w*(p:ℤ)^3)
    dsimp [G,P]
    ring
  have diff : H^2-G^2=(p:ℤ)^8*(5*P^2-8*w^2) := by
    rw [H2]
    dsimp [G,P]
    ring
  have E := square_eq_of_prime_power hp gfree ⟨_,diff⟩ small
  have E' : 5*P^2=8*w^2 := by
    have prod : (p:ℤ)^8*(5*P^2-8*w^2)=0 := by rw [←diff,E,sub_self]
    have p0 : (p:ℤ)≠0 := by exact_mod_cast hp.ne_zero
    exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left (pow_ne_zero _ p0))
  have D : (p:ℤ)∣8*w^2 := E' ▸ ⟨5*(p:ℤ)^3,by dsimp [P]; ring⟩
  have prime := Nat.prime_iff_prime_int.mp hp
  exact (prime.dvd_mul.mp D).elim (by simpa using two_pow_free hp p5 3)
    (fun d => free (prime.dvd_of_dvd_pow d))


/-- The EFF like-pair quotient has no square at a reduced denominator p².
Its even degree-eight polynomial gives the stronger divisor p¹². -/
theorem eff_like_poly_not_square {p : ℕ} (hp : p.Prime) (p5 : 5≤p)
    {w : ℤ} (bound : |w|≤(p:ℤ)^2) (free : ¬ (p:ℤ)∣w) :
    let x := (w:ℚ)/(p:ℚ)^2
    ¬ ∃ h : ℚ, h^2=256*x^8-496*x^6+296*x^4-55*x^2+3 := by
  dsimp only
  rintro ⟨h,hh⟩
  let P : ℤ := (p:ℤ)^2
  have Ppos : 0<P := by
    have pp : (0:ℤ)<p := by exact_mod_cast hp.pos
    exact pow_pos pp 2
  have p0 : (p:ℚ)≠0 := by exact_mod_cast hp.ne_zero
  have Pr : (0:ℚ)<P := by exact_mod_cast Ppos
  have R : (128*h*(P:ℚ)^4)^2 =
      ((16384*(256*w^8-496*w^6*P^2+296*w^4*P^4-55*w^2*P^6+3*P^8):ℤ):ℚ) := by
    push_cast [P]
    rw [mul_pow,mul_pow,hh]
    field_simp [p0] <;> ring
  obtain ⟨H,j⟩ := int_of_rat_square R
  rw [←j] at R
  have H2 : H^2=16384*(256*w^8-496*w^6*P^2+296*w^4*P^4-55*w^2*P^6+3*P^8) := by
    exact_mod_cast R
  let G := 2048*w^4-1984*w^2*P^2+223*P^4
  let x : ℚ := (w:ℚ)/(P:ℚ)
  have xAbs : |x|≤1 := by
    dsimp [x]
    rw [abs_div,abs_of_pos Pr]
    apply (div_le_iff₀ Pr).mpr
    rw [one_mul,←Int.cast_abs]
    exact_mod_cast bound
  have x2 : x^2≤1 := by
    have le := mul_self_le_mul_self (abs_nonneg x) xAbs
    nlinarith only [le,sq_abs x]
  have C3 : (4*x^3-3*x)^2≤1 := by
    have h := mul_nonneg (show 0≤1-x^2 by linarith only [x2]) (sq_nonneg (4*x^2-1))
    linarith only [h, show 1-(4*x^3-3*x)^2=(1-x^2)*(4*x^2-1)^2 by ring]
  have C4 : (8*x^4-8*x^2+1)^2≤1 := by
    have h := mul_nonneg (show 0≤1-x^2 by linarith only [x2]) (sq_nonneg (8*x^3-4*x))
    linarith only [h, show 1-(8*x^4-8*x^2+1)^2=(1-x^2)*(8*x^3-4*x)^2 by ring]
  have hh2 : h^2≤4 := by
    change h^2=256*x^8-496*x^6+296*x^4-55*x^2+3 at hh
    have E : 256*x^8-496*x^6+296*x^4-55*x^2+3 =
        4*(8*x^4-8*x^2+1)^2+(4*x^3-3*x)^2-1 := by ring
    linarith only [hh,E,C3,C4]
  have HH : |H|≤256*P^4 := by
    apply abs_of_sq_bound (by positivity)
    have E := mul_le_mul_of_nonneg_right hh2 (show (0:ℚ)≤16384*(P:ℚ)^8 by positivity)
    have J : ((H:ℚ)^2) = 16384*h^2*(P:ℚ)^8 := by rw [j]; ring
    have B : (H:ℚ)^2≤(256*(P:ℚ)^4)^2 := by
      linarith only [E,J,show (256*(P:ℚ)^4)^2=65536*(P:ℚ)^8 by ring]
    exact_mod_cast B
  have GG : |G|≤287*P^4 := by
    apply abs_le.mpr
    have w2 : w^2≤P^2 := by
      have le := mul_self_le_mul_self (abs_nonneg w) bound
      nlinarith only [le,sq_abs w]
    have w4 : w^4≤w^2*P^2 := by
      have H := mul_le_mul_of_nonneg_left w2 (sq_nonneg w)
      nlinarith only [H]
    have cross : w^2*P^2≤P^4 := by
      have H := mul_le_mul_of_nonneg_right w2 (sq_nonneg P)
      nlinarith only [H]
    constructor
    · have h := sq_nonneg (64*w^2-31*P^2)
      dsimp [G]
      nlinarith only [h,pow_nonneg Ppos.le 4]
    · dsimp [G]
      linarith only [w4,cross]
  have small : |H|+|G|<(p:ℤ)^12 := by
    have p5' : (5:ℤ)≤p := by exact_mod_cast p5
    have p4 : (5:ℤ)^4≤(p:ℤ)^4 := by gcongr
    have P4 : (543:ℤ)<(p:ℤ)^4 := by norm_num at p4; omega
    have B := mul_lt_mul_of_pos_right P4 (show 0<P^4 by positivity)
    have E : (p:ℤ)^4*P^4=(p:ℤ)^12 := by dsimp [P]; ring
    linarith only [B,E,HH,GG]
  have gfree : ¬ (p:ℤ)∣2*G := by
    apply free_of_leading hp p5 free (n:=4) (k:=11)
      (z:= -1984*w^2*(p:ℤ)^3+223*(p:ℤ)^7)
    dsimp [G,P]
    ring
  have diff : H^2-G^2=(p:ℤ)^12*(-16256*w^2-577*P^2) := by
    rw [H2]
    dsimp [G,P]
    ring
  have E := square_eq_of_prime_power hp gfree ⟨_,diff⟩ small
  have pp : (0:ℤ)<p := by exact_mod_cast hp.pos
  have negative : -16256*w^2-577*P^2<0 := by
    nlinarith only [sq_nonneg w,show 0<P^2 by positivity]
  have dn := mul_neg_of_pos_of_neg (pow_pos pp 12) negative
  linarith only [E,diff,dn]

#print axioms square_eq_of_prime_power
#print axioms cff_like_poly_not_square
#print axioms eff_like_poly_not_square
end ThreePrimeResidual.MagicNumbers

