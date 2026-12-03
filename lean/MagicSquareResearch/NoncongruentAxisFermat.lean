import Mathlib

/-! Fermat's right-triangle theorem by descent on the integral hypotenuse. -/
namespace MagicSquareNoncongruentAxis

private def SquareArea (a b c : ℤ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ PythagoreanTriple a b c ∧ IsSquare ((a : ℚ) * b / 2)

private theorem positive_square_factor {a b : ℤ} (ha : 0 < a) (hc : IsCoprime a b)
    (hs : IsSquare (a*b)) : ∃ r : ℤ, 0 < r ∧ a = r^2 := by
  obtain ⟨s, hs⟩ := hs.exists_sq
  obtain ⟨r, hr | hr⟩ := Int.sq_of_isCoprime hc hs
  · have hn : r ≠ 0 := by
      intro hz
      simp [hz, ha.ne'] at hr
    exact ⟨|r|, abs_pos.mpr hn, by rwa [sq_abs]⟩
  · nlinarith only [ha, hr, sq_nonneg r]

private theorem smaller_of_primitive {a b c : ℤ} (h : SquareArea a b c)
    (hc : a.gcd b = 1) (haodd : a % 2 = 1) :
    ∃ a' b' c' : ℤ, c' < c ∧ SquareArea a' b' c' := by
  obtain ⟨ha, hb, hcz, ht, harea⟩ := h
  obtain ⟨m,n,ea,eb,ec,hmn,hpar,hm0⟩ := ht.coprime_classification' hc haodd hcz
  have hn : 0 < n := by
    by_contra! h
    linarith only [hb, eb, mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*m by omega) h]
  have hnm : n < m := by
    by_contra! h
    nlinarith only [ea, ha, mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ n+m by omega)]
  have hm : 0 < m := hn.trans hnm
  -- The primitive area is the product of four pairwise coprime positive integers.
  let p := m*n
  let q := (m+n)*(m-n)
  have hpq : IsCoprime p q := by
    have hc' := Int.isCoprime_iff_gcd_eq_one.mpr hc
    rw [ea, eb, mul_assoc] at hc'
    have hq : q = m^2-n^2 := by dsimp [q]; ring
    rw [hq]
    exact hc'.of_mul_right_right.symm
  have hplus : IsCoprime (m+n) (m-n) := by
    have hmn' := Int.isCoprime_iff_gcd_eq_one.mpr hmn
    have hpm : IsCoprime (m+n) m := by simpa [add_comm] using hmn'.symm.add_mul_left_left 1
    have hp2 : IsCoprime (m+n) 2 := by
      rw [Int.isCoprime_two_right, Int.odd_iff]
      omega
    have h2m : IsCoprime (m+n) (2*m) := hp2.mul_right hpm
    have hsub : IsCoprime (m+n) (2*m-(m+n)*1) :=
      IsCoprime.sub_mul_left_right_iff.mpr h2m
    rwa [show 2*m-(m+n)*1 = m-n by ring] at hsub
  have hprod : IsSquare (p*q) := by
    apply Rat.isSquare_intCast_iff.mp
    have eq : ((p*q : ℤ) : ℚ) = (a : ℚ)*b/2 := by
      rw [ea, eb]
      dsimp [p,q]
      push_cast
      ring
    rwa [eq]
  obtain ⟨i, _, ei⟩ := positive_square_factor (show 0 < p by dsimp [p]; positivity) hpq hprod
  obtain ⟨j, _, ej⟩ := positive_square_factor
    (show 0 < q by dsimp [q]; exact mul_pos (by omega) (by omega)) hpq.symm
    (by simpa only [mul_comm q p] using hprod)
  obtain ⟨u, hu, eu⟩ := positive_square_factor hm (Int.isCoprime_iff_gcd_eq_one.mpr hmn)
    ((isSquare_iff_exists_sq _).mpr ⟨i, ei⟩)
  obtain ⟨v, _, ev⟩ := positive_square_factor hn (Int.isCoprime_iff_gcd_eq_one.mpr hmn).symm
    ((isSquare_iff_exists_sq _).mpr ⟨i, by simpa only [mul_comm n m] using ei⟩)
  obtain ⟨r, hr, er⟩ := positive_square_factor (show 0 < m+n by omega) hplus
    ((isSquare_iff_exists_sq _).mpr ⟨j, ej⟩)
  obtain ⟨s, hs, es⟩ := positive_square_factor (show 0 < m-n by omega) hplus.symm
    ((isSquare_iff_exists_sq _).mpr ⟨j, by simpa only [mul_comm (m-n) (m+n)] using ej⟩)
  have hrs : s < r := by
    by_contra! h
    nlinarith only [er, es, hn, mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ s+r by omega)]
  have hum : u ≤ m := by nlinarith only [eu, mul_nonneg hu.le (show 0 ≤ u-1 by omega)]
  have hmc : 2*m ≤ m^2 := by nlinarith only [mul_nonneg hm.le (show 0 ≤ m-2 by omega)]
  refine ⟨r+s,r-s,2*u,?_,by omega,by omega,by omega,?_,?_⟩
  · nlinarith only [ec, hum, hmc, sq_pos_of_pos hn]
  · unfold PythagoreanTriple
    linear_combination 4*eu - 2*er - 2*es
  · apply (isSquare_iff_exists_sq _).mpr
    refine ⟨(v : ℚ), ?_⟩
    push_cast
    have er' : (m:ℚ)+n = (r:ℚ)^2 := by exact_mod_cast er
    have es' : (m:ℚ)-n = (s:ℚ)^2 := by exact_mod_cast es
    have ev' : (n:ℚ) = (v:ℚ)^2 := by exact_mod_cast ev
    linear_combination (-1/2 : ℚ)*er' + (1/2 : ℚ)*es' + ev'

private theorem smaller {a b c : ℤ} (h : SquareArea a b c) :
    ∃ a' b' c' : ℤ, c' < c ∧ SquareArea a' b' c' := by
  obtain ⟨ha, hb, hc, ht, harea⟩ := h
  have hgNat : 0 < a.gcd b := Nat.pos_of_ne_zero
    (fun h => ha.ne' (Int.gcd_eq_zero_iff.mp h).1)
  let g : ℤ := a.gcd b
  have hg : 0 < g := by
    change (0:ℤ) < (a.gcd b:ℤ)
    exact_mod_cast hgNat
  obtain ⟨a', b', hcop, ea, eb⟩ := Int.exists_gcd_one hgNat
  obtain ⟨c', ec⟩ := ht.gcd_dvd
  change a = a'*g at ea
  change b = b'*g at eb
  change c = g*c' at ec
  have ha' : 0 < a' := (mul_pos_iff_of_pos_right hg).mp (ea ▸ ha)
  have hb' : 0 < b' := (mul_pos_iff_of_pos_right hg).mp (eb ▸ hb)
  have hc' : 0 < c' := (mul_pos_iff_of_pos_left hg).mp (ec ▸ hc)
  have ht' : PythagoreanTriple a' b' c' := by
    apply (PythagoreanTriple.mul_iff g hg.ne').mp
    rw [mul_comm g a', mul_comm g b', ← ea, ← eb, ← ec]
    exact ht
  have harea' : IsSquare ((a':ℚ)*b'/2) := by
    have hg' : (g:ℚ) ≠ 0 := by exact_mod_cast hg.ne'
    have eq : (a':ℚ)*b'/2 = ((a:ℚ)*b/2)/(g:ℚ)^2 := by
      rw [ea,eb]
      push_cast
      field_simp [hg']
    rw [eq]
    exact harea.div ((isSquare_iff_exists_sq _).mpr ⟨(g:ℚ), rfl⟩)
  have le : c' ≤ c := by
    rw [ec]
    exact le_mul_of_one_le_left hc'.le (by omega)
  suffices ∃ u v w : ℤ, w < c' ∧ SquareArea u v w by
    obtain ⟨u,v,w,hlt,hw⟩ := this
    exact ⟨u,v,w,hlt.trans_le le,hw⟩
  rcases ht'.even_odd_of_coprime hcop with ⟨_,ho⟩ | ⟨ho,_⟩
  · rw [mul_comm] at harea'
    exact smaller_of_primitive ⟨hb', ha', hc', ht'.symm, harea'⟩
      (by rwa [Int.gcd_comm]) ho
  · exact smaller_of_primitive ⟨ha', hb', hc', ht', harea'⟩ hcop ho

private theorem no_square_area {a b c : ℤ} (h : SquareArea a b c) : False := by
  classical
  let P (n : ℕ) := ∃ a b c : ℤ, SquareArea a b c ∧ c.natAbs = n
  have hx : ∃ n, P n := ⟨c.natAbs,a,b,c,h,rfl⟩
  obtain ⟨a',b',c',hmin,eq⟩ := Nat.find_spec hx
  obtain ⟨u,v,w,hlt,hw⟩ := smaller hmin
  have lt : w.natAbs < c'.natAbs := by
    apply Int.ofNat_lt.mp
    rw [← Int.eq_natAbs_of_nonneg hw.2.2.1.le, ← Int.eq_natAbs_of_nonneg hmin.2.2.1.le]
    exact hlt
  exact (not_lt_of_ge (Nat.find_min' hx ⟨u,v,w,hw,rfl⟩)) (eq ▸ lt)

private theorem abs_num (x : ℚ) : ((|x.num| : ℤ) : ℚ) = |x| * x.den := by
  rw [Int.cast_abs, ← x.mul_den_eq_num, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (x.den:ℚ))]

/-- A rational right triangle cannot have area one. Signs on its sides are immaterial
when the product of the two legs is positive. -/
theorem one_not_congruent {a b c : ℚ} (h : a^2+b^2=c^2) (hab : a*b=2) : False := by
  have ha : a ≠ 0 := by rintro rfl; norm_num at hab
  have hb : b ≠ 0 := by rintro rfl; norm_num at hab
  have hc : c ≠ 0 := by
    rintro rfl
    nlinarith only [h, sq_nonneg b, sq_pos_of_ne_zero ha]
  let k : ℚ := (a.den:ℚ)*b.den*c.den
  let A : ℤ := |a.num| * b.den*c.den
  let B : ℤ := |b.num| * a.den*c.den
  let C : ℤ := |c.num| * a.den*b.den
  have kp : 0 < k := by dsimp [k]; positivity
  have ea : (A:ℚ) = k*|a| := by dsimp [A,k]; push_cast only [Int.cast_mul, Int.cast_natCast]; rw [abs_num]; ring
  have eb : (B:ℚ) = k*|b| := by dsimp [B,k]; push_cast only [Int.cast_mul, Int.cast_natCast]; rw [abs_num]; ring
  have ec : (C:ℚ) = k*|c| := by dsimp [C,k]; push_cast only [Int.cast_mul, Int.cast_natCast]; rw [abs_num]; ring
  have p (z : ℤ) {x : ℚ} (e : (z:ℚ) = k*|x|) (hx : x ≠ 0) : 0 < z := by
    have hz : (0:ℚ) < (z:ℚ) := by rw [e]; exact mul_pos kp (abs_pos.mpr hx)
    exact_mod_cast hz
  apply no_square_area (a := A) (b := B) (c := C)
  refine ⟨p A ea ha,p B eb hb,p C ec hc,?_,?_⟩
  · have eq : (A:ℚ)^2+(B:ℚ)^2=(C:ℚ)^2 := by
      rw [ea, eb, ec]
      simp only [mul_pow, sq_abs]
      linear_combination k^2*h
    unfold PythagoreanTriple
    exact_mod_cast (by simpa only [pow_two] using eq : (A:ℚ)*(A:ℚ)+(B:ℚ)*(B:ℚ)=(C:ℚ)*(C:ℚ))
  · apply (isSquare_iff_exists_sq _).mpr
    have absab : |a| * |b| = 2 := by rw [← abs_mul, hab]; norm_num
    exact ⟨k, by rw [ea,eb,show (k*|a|)*(k*|b|) = k^2*(|a| * |b|) by ring,absab]; ring⟩

/-- Three rational squares cannot have a nonzero square as their common difference. -/
theorem no_square_progression {m d : ℚ} (hd : d ≠ 0)
    (hm : IsSquare m) (hs : IsSquare (m-d^2)) (ht : IsSquare (m+d^2)) : False := by
  obtain ⟨r,hr⟩ := hm.exists_sq
  obtain ⟨s,hs⟩ := hs.exists_sq
  obtain ⟨t,ht⟩ := ht.exists_sq
  apply one_not_congruent (a := (t+s)/d) (b := (t-s)/d) (c := 2*r/d)
  · have eq : (t+s)^2+(t-s)^2=(2*r)^2 := by linear_combination 4*hr-2*hs-2*ht
    rw [div_pow, div_pow, div_pow, ← add_div, eq]
  · have eq : (t+s)*(t-s)=2*d^2 := by linear_combination hs-ht
    rw [div_mul_div_comm, ← pow_two, eq, mul_div_cancel_right₀ _ (pow_ne_zero _ hd)]

/-- The fourth-power difference used in the corner-curve torsion argument. -/
theorem fourth_power_difference_not_square {a b : ℚ} (ha : a ≠ 0) (hlt : a^4 < b^4) :
    ¬ IsSquare (b^4-a^4) := by
  intro h
  obtain ⟨r, hr⟩ := h.exists_sq
  have hb : b ≠ 0 := by
    rintro rfl
    simp at hlt
    nlinarith only [hlt, sq_nonneg (a^2)]
  have hnr : r ≠ 0 := by
    rintro rfl
    simp at hr
    linarith
  let d := a*b*r
  have hd : d ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) hnr
  apply one_not_congruent (a := (b^4-a^4)/d) (b := 2*a^2*b^2/d) (c := (b^4+a^4)/d)
  · rw [div_pow, div_pow, div_pow, ← add_div]
    congr 1
    ring
  · rw [div_mul_div_comm, ← pow_two]
    apply (div_eq_iff (pow_ne_zero _ hd)).mpr
    calc
      (b^4-a^4)*(2*a^2*b^2) = r^2*(2*a^2*b^2) := by rw [hr]
      _ = 2*d^2 := by dsimp [d]; ring

#print axioms one_not_congruent
#print axioms no_square_progression
#print axioms fourth_power_difference_not_square

end MagicSquareNoncongruentAxis
