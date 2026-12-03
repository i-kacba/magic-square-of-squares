import MagicSquareResearch.ThreePrimeMagicNumbersPrimeDenom
import MagicSquareResearch.ThreePrimeMagicNumbersQuotients

/-! Prime-square denominator exclusions for the two crossed discriminants. -/
namespace ThreePrimeResidual.MagicNumbers

private theorem monomial_bounds {w P : ℤ} (Pn : 0≤P) (wB : |w|≤P)
    (c : ℤ) (i j : ℕ) :
    -( |c| * P^(i+j)) ≤ c*w^i*P^j ∧ c*w^i*P^j ≤ |c| * P^(i+j) := by
  apply abs_le.mp
  rw [abs_mul,abs_mul,abs_pow,abs_pow,abs_of_nonneg Pn,pow_add,←mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg w) wB i) (abs_nonneg c))
    (pow_nonneg Pn j)

private theorem square_gap {n l x : ℤ} (ln : 0≤l) (lo : l^2<n) (hi : n<(l+1)^2)
    (sq : x^2=n) : False := by
  have E : |x|≤l ∨ l+1≤|x| := by omega
  rcases E with H|H
  · have B := mul_self_le_mul_self (abs_nonneg x) H
    nlinarith only [B,sq,sq_abs x,lo]
  · have B := mul_self_le_mul_self (show 0≤l+1 by omega) H
    nlinarith only [B,sq,sq_abs x,hi]

private theorem no_large_square_divisor (c : ℕ) (which : c=320 ∨ c=624)
    {p : ℕ} (hp : 13≤p) : ¬p^2∣c := by
  rintro h
  have cpos : 0<c := by omega
  have small := Nat.le_of_dvd cpos h
  rcases which with rfl|rfl
  · have B : p≤17 := by nlinarith
    interval_cases p <;> norm_num at h
  · have B : p≤24 := by nlinarith
    interval_cases p <;> norm_num at h

private theorem coefficient_coprime {p : ℕ} (hp : p.Prime) {w : ℤ}
    (free : ¬ (p:ℤ)∣w) (d : ℕ) : IsCoprime ((p:ℤ)^2) (w^d) := by
  have H : ¬ p ∣ w.natAbs := by
    intro hd
    exact free (Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast] using hd))
  have L : IsCoprime (p:ℤ) w := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    simpa only [Int.natAbs_natCast] using hp.coprime_iff_not_dvd.mpr H
  exact L.pow_left.pow_right


theorem cross6_prime_not_square {p : ℕ} (hp : p.Prime)
    (range : 13≤p ∨ p=5) {w : ℤ} (bound : |w|≤(p:ℤ)^2) (free : ¬ (p:ℤ)∣w)
    (five : p=5 → w= -7 ∨ w=7) :
    ¬ ∃ h : ℚ, h^2=cross6 ((w:ℚ)/(p:ℚ)^2) := by
  rintro ⟨h,hh⟩
  let P : ℤ := (p:ℤ)^2
  have Ppos : 0<P := by
    have pp : (0:ℤ)<p := by exact_mod_cast hp.pos
    exact pow_pos pp 2
  have p0 : (p:ℚ)≠0 := by exact_mod_cast hp.ne_zero
  have R : (h*(P:ℚ)^3)^2 = ((64*w^6*P^0-192*w^5*P^1-112*w^4*P^2+336*w^3*P^3+8*w^2*P^4-144*w^1*P^5+41*w^0*P^6:ℤ):ℚ) := by
    push_cast [P]
    rw [mul_pow,hh,cross6]
    field_simp [p0] <;> ring
  obtain ⟨H,j⟩ := int_of_rat_square R
  rw [←j] at R
  have H2 : H^2=64*w^6*P^0-192*w^5*P^1-112*w^4*P^2+336*w^3*P^3+8*w^2*P^4-144*w^1*P^5+41*w^0*P^6 := by exact_mod_cast R
  rcases range with large|rfl
  · let G : ℤ := 8*w^3*P^0-12*w^2*P^1-16*w^1*P^2-3*w^0*P^3
    have p5 : 5≤p := by omega
    have HH : |H|≤30*P^3 := by
      apply abs_of_sq_bound (by positivity)
      have A1 := monomial_bounds Ppos.le bound (-144:ℤ) 1 5
      have A2 := monomial_bounds Ppos.le bound (8:ℤ) 2 4
      have A3 := monomial_bounds Ppos.le bound (336:ℤ) 3 3
      have A4 := monomial_bounds Ppos.le bound (-112:ℤ) 4 2
      have A5 := monomial_bounds Ppos.le bound (-192:ℤ) 5 1
      have A6 := monomial_bounds Ppos.le bound (64:ℤ) 6 0
      norm_num at A1 A2 A3 A4 A5 A6
      nlinarith only [H2,A1.2,A2.2,A3.2,A4.2,A5.2,A6.2,pow_nonneg Ppos.le 6]
    have GG : |G|≤39*P^3 := by
      apply abs_le.mpr
      have B1 := monomial_bounds Ppos.le bound (-16:ℤ) 1 2
      have B2 := monomial_bounds Ppos.le bound (-12:ℤ) 2 1
      have B3 := monomial_bounds Ppos.le bound (8:ℤ) 3 0
      norm_num at B1 B2 B3
      dsimp [G]
      constructor
      · nlinarith only [pow_nonneg Ppos.le 3,B1.1,B2.1,B3.1]
      · nlinarith only [pow_nonneg Ppos.le 3,B1.2,B2.2,B3.2]
    have small : |H|+|G|<(p:ℤ)^8 := by
      have pl : (13:ℤ)≤p := by exact_mod_cast large
      have Q : (69:ℤ)<P := by dsimp [P]; nlinarith only [mul_self_le_mul_self (show (0:ℤ)≤13 by decide) pl]
      have B := mul_lt_mul_of_pos_right Q (show 0<P^3 by positivity)
      have I : P*P^3=(p:ℤ)^8 := by dsimp [P]; ring
      linarith only [B,I,HH,GG]
    have gfree : ¬ (p:ℤ)∣2*G := by
      apply free_of_leading hp p5 free (n:=3) (k:=3)
        (z:= -12*w^2*(p:ℤ)^1-16*w^1*(p:ℤ)^3-3*w^0*(p:ℤ)^5)
      dsimp [G,P]
      ring
    have diff : H^2-G^2=(p:ℤ)^8*(-320*w^2*P^0-240*w^1*P^1+32*w^0*P^2) := by
      rw [H2]
      dsimp [G,P]
      ring
    have E := square_eq_of_prime_power hp gfree ⟨_,diff⟩ small
    have E' : -320*w^2*P^0-240*w^1*P^1+32*w^0*P^2=0 := by
      have Z : (p:ℤ)^8*(-320*w^2*P^0-240*w^1*P^1+32*w^0*P^2)=0 := by rw [←diff,E,sub_self]
      have nz : (p:ℤ)≠0 := by exact_mod_cast hp.ne_zero
      exact (mul_eq_zero.mp Z).resolve_left (pow_ne_zero _ nz)
    have D : (p:ℤ)^2∣(-320:ℤ)*w^2 := by
      use -(-240*w^1*P^0+32*w^0*P^1)
      change _ = P * _
      linear_combination E'
    have I := (coefficient_coprime hp free 2).dvd_of_dvd_mul_right D
    have N : p^2 ∣ 320 := by
      simpa [Int.natAbs_pow] using
        Int.natAbs_dvd_natAbs.mpr I
    exact no_large_square_divisor 320 (Or.inl rfl) large N
  · have f := five rfl
    rcases f with t|t
    · norm_num [t,P] at H2
      exact square_gap (l:=134632) (by decide) (by decide) (by decide) H2
    · norm_num [t,P] at H2
      exact square_gap (l:=43343) (by decide) (by decide) (by decide) H2

theorem cross8_prime_not_square {p : ℕ} (hp : p.Prime)
    (range : 13≤p ∨ p=5) {w : ℤ} (bound : |w|≤(p:ℤ)^2) (free : ¬ (p:ℤ)∣w)
    (five : p=5 → w= -7 ∨ w=7) :
    ¬ ∃ h : ℚ, h^2=cross8 ((w:ℚ)/(p:ℚ)^2) := by
  rintro ⟨h,hh⟩
  let P : ℤ := (p:ℤ)^2
  have Ppos : 0<P := by
    have pp : (0:ℤ)<p := by exact_mod_cast hp.pos
    exact pow_pos pp 2
  have p0 : (p:ℚ)≠0 := by exact_mod_cast hp.ne_zero
  have R : (h*(P:ℚ)^4)^2 = ((64*w^8*P^0+192*w^7*P^1-112*w^6*P^2-336*w^5*P^3+104*w^4*P^4+192*w^3*P^5-55*w^2*P^6-36*w^1*P^7+12*w^0*P^8:ℤ):ℚ) := by
    push_cast [P]
    rw [mul_pow,hh,cross8]
    field_simp [p0] <;> ring
  obtain ⟨H,j⟩ := int_of_rat_square R
  rw [←j] at R
  have H2 : H^2=64*w^8*P^0+192*w^7*P^1-112*w^6*P^2-336*w^5*P^3+104*w^4*P^4+192*w^3*P^5-55*w^2*P^6-36*w^1*P^7+12*w^0*P^8 := by exact_mod_cast R
  rcases range with large|rfl
  · let G : ℤ := 8*w^4*P^0+12*w^3*P^1-16*w^2*P^2+3*w^1*P^3-14*w^0*P^4
    have p5 : 5≤p := by omega
    have HH : |H|≤34*P^4 := by
      apply abs_of_sq_bound (by positivity)
      have A1 := monomial_bounds Ppos.le bound (-36:ℤ) 1 7
      have A2 := monomial_bounds Ppos.le bound (-55:ℤ) 2 6
      have A3 := monomial_bounds Ppos.le bound (192:ℤ) 3 5
      have A4 := monomial_bounds Ppos.le bound (104:ℤ) 4 4
      have A5 := monomial_bounds Ppos.le bound (-336:ℤ) 5 3
      have A6 := monomial_bounds Ppos.le bound (-112:ℤ) 6 2
      have A7 := monomial_bounds Ppos.le bound (192:ℤ) 7 1
      have A8 := monomial_bounds Ppos.le bound (64:ℤ) 8 0
      norm_num at A1 A2 A3 A4 A5 A6 A7 A8
      nlinarith only [H2,A1.2,A2.2,A3.2,A4.2,A5.2,A6.2,A7.2,A8.2,pow_nonneg Ppos.le 8]
    have GG : |G|≤53*P^4 := by
      apply abs_le.mpr
      have B1 := monomial_bounds Ppos.le bound (3:ℤ) 1 3
      have B2 := monomial_bounds Ppos.le bound (-16:ℤ) 2 2
      have B3 := monomial_bounds Ppos.le bound (12:ℤ) 3 1
      have B4 := monomial_bounds Ppos.le bound (8:ℤ) 4 0
      norm_num at B1 B2 B3 B4
      dsimp [G]
      constructor
      · nlinarith only [pow_nonneg Ppos.le 4,B1.1,B2.1,B3.1,B4.1]
      · nlinarith only [pow_nonneg Ppos.le 4,B1.2,B2.2,B3.2,B4.2]
    have small : |H|+|G|<(p:ℤ)^10 := by
      have pl : (13:ℤ)≤p := by exact_mod_cast large
      have Q : (87:ℤ)<P := by dsimp [P]; nlinarith only [mul_self_le_mul_self (show (0:ℤ)≤13 by decide) pl]
      have B := mul_lt_mul_of_pos_right Q (show 0<P^4 by positivity)
      have I : P*P^4=(p:ℤ)^10 := by dsimp [P]; ring
      linarith only [B,I,HH,GG]
    have gfree : ¬ (p:ℤ)∣2*G := by
      apply free_of_leading hp p5 free (n:=4) (k:=3)
        (z:= 12*w^3*(p:ℤ)^1-16*w^2*(p:ℤ)^3+3*w^1*(p:ℤ)^5-14*w^0*(p:ℤ)^7)
      dsimp [G,P]
      ring
    have diff : H^2-G^2=(p:ℤ)^10*(624*w^3*P^0-512*w^2*P^1+48*w^1*P^2-184*w^0*P^3) := by
      rw [H2]
      dsimp [G,P]
      ring
    have E := square_eq_of_prime_power hp gfree ⟨_,diff⟩ small
    have E' : 624*w^3*P^0-512*w^2*P^1+48*w^1*P^2-184*w^0*P^3=0 := by
      have Z : (p:ℤ)^10*(624*w^3*P^0-512*w^2*P^1+48*w^1*P^2-184*w^0*P^3)=0 := by rw [←diff,E,sub_self]
      have nz : (p:ℤ)≠0 := by exact_mod_cast hp.ne_zero
      exact (mul_eq_zero.mp Z).resolve_left (pow_ne_zero _ nz)
    have D : (p:ℤ)^2∣(624:ℤ)*w^3 := by
      use -(-512*w^2*P^0+48*w^1*P^1-184*w^0*P^2)
      change _ = P * _
      linear_combination E'
    have I := (coefficient_coprime hp free 3).dvd_of_dvd_mul_right D
    have N : p^2 ∣ 624 := by
      simpa [Int.natAbs_pow] using
        Int.natAbs_dvd_natAbs.mpr I
    exact no_large_square_divisor 624 (Or.inr rfl) large N
  · have f := five rfl
    rcases f with t|t
    · norm_num [t,P] at H2
      exact square_gap (l:=1497335) (by decide) (by decide) (by decide) H2
    · norm_num [t,P] at H2
      exact square_gap (l:=532470) (by decide) (by decide) (by decide) H2

#print axioms cross6_prime_not_square
#print axioms cross8_prime_not_square
end ThreePrimeResidual.MagicNumbers

