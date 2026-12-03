import MagicSquareResearch.Circle289TwistBase

/-! Primitive homogeneous coordinates for the three square classes of an upper point. -/
namespace MagicSquareCircle289Twist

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

def IntegralRow (D : ℤ) (k j l : ℕ) : Prop :=
  ∃ m n Q R S T : ℤ, IsCoprime m n ∧ n=Q^2 ∧ m=k*R^2 ∧
    m-64*D*n=j*S^2 ∧ m-289*D*n=l*T^2

private theorem coord {a b : ℤ} {x y : ℚ} (xp : 0<x)
    (h : y^2=x^3+a*x^2+b*x) :
    ∃ k : ℕ, Squarefree k ∧ k ∣ b.natAbs ∧ ∃ t : ℚ, x=k*t^2 := by
  obtain ⟨c,cs,cd,_,t,e⟩ := MagicSquareDescent195.quartic_of_point xp.ne' h
  have cp : 0 < (c:ℚ) := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg t))) (e ▸ xp)
  have hc : 0 ≤ c := le_of_lt (by exact_mod_cast cp)
  refine ⟨c.natAbs,Int.squarefree_natAbs.mpr cs,Int.natAbs_dvd_natAbs.mpr cd,t,?_⟩
  have eq := Int.natAbs_of_nonneg hc
  exact e.trans (by rw [←Int.cast_natCast,eq])

private theorem clear {k : ℕ} {m n Q e : ℤ} {x t : ℚ} (ks : Squarefree k)
    (hn : (n:ℚ)≠0) (hnQ : n=Q^2) (hx : x=(m:ℚ)/n) (ht : x-e=k*t^2) :
    ∃ R : ℤ, m-e*n=k*R^2 := by
  have eq : (k:ℚ)*((Q:ℚ)*t)^2=((m-e*n:ℤ):ℚ) := by
    push_cast
    rw [mul_pow,← Int.cast_pow,← hnQ]
    rw [hx] at ht
    field_simp [hn] at ht
    linear_combination -ht
  obtain ⟨R,H⟩ := int_of_squarefree_mul_square (d:=(k:ℤ)) (m:=m-e*n)
    (by simpa using ks) (t:=(Q:ℚ)*t) (by exact_mod_cast eq)
  have res : ((m-e*n:ℤ):ℚ)=(k:ℚ)*(R:ℚ)^2 := by rw [H]; exact eq.symm
  exact ⟨R,by exact_mod_cast res⟩

theorem upper_coordinates {D : ℤ} {x y : ℚ} (up : Upper (D:ℚ) x) (h : Curve D x y) :
    ∃ k j l : ℕ, Squarefree k ∧ Squarefree j ∧ Squarefree l ∧
      k ∣ (18496*D^2).natAbs ∧ j ∣ (-14400*D^2).natAbs ∧ l ∣ (65025*D^2).natAbs ∧
      IsSquare (k*j*l) ∧ IntegralRow D k j l ∧
      ∃ p q r : ℚ, x=k*p^2 ∧ x-64*D=j*q^2 ∧ x-289*D=l*r^2 := by
  unfold Curve at h
  have c0 : y^2=x^3+((-353*D:ℤ):ℚ)*x^2+((18496*D^2:ℤ):ℚ)*x := by push_cast; linear_combination h
  obtain ⟨k,ks,kd,p,hp⟩ := coord up.1 c0
  obtain ⟨j,js,jd,q,hq⟩ := coord (a:= -161*D) (b:= -14400*D^2) up.2.1 (y:=y)
    (by push_cast; linear_combination h)
  obtain ⟨l,ls,ld,r,hr⟩ := coord (a:=514*D) (b:=65025*D^2) up.2.2 (y:=y)
    (by push_cast; linear_combination h)
  have pn : p≠0 := by intro H; exact up.1.ne' (by simp [hp,H])
  have qn : q≠0 := by intro H; exact up.2.1.ne' (by simp [hq,H])
  have rn : r≠0 := by intro H; exact up.2.2.ne' (by simp [hr,H])
  have sprod : IsSquare (k*j*l) := by
    apply Rat.isSquare_natCast_iff.mp
    refine (isSquare_iff_exists_sq _).mpr ⟨y/(p*q*r),?_⟩
    rw [div_pow,eq_div_iff (pow_ne_zero _ (mul_ne_zero (mul_ne_zero pn qn) rn)),h,hq,hr,hp]
    push_cast; ring
  obtain ⟨Q,HQ⟩ := cubic_den_square c0
  let m := x.num
  let n : ℤ := x.den
  have n0 : (n:ℚ)≠0 := by dsimp [n]; exact_mod_cast x.den_ne_zero
  have nq : n=(Q:ℤ)^2 := by dsimp [n]; exact_mod_cast HQ
  have mx : x=(m:ℚ)/n := by simpa [m,n] using x.num_div_den.symm
  obtain ⟨R,RH⟩ := clear ks n0 nq mx (e:=0) (by simpa using hp)
  obtain ⟨S,SH⟩ := clear js n0 nq mx (e:=64*D) (by simpa using hq)
  obtain ⟨T,TH⟩ := clear ls n0 nq mx (e:=289*D) (by simpa using hr)
  exact ⟨k,j,l,ks,js,ls,kd,jd,ld,sprod,⟨m,n,Q,R,S,T,Int.isCoprime_iff_nat_coprime.mpr
    (by simpa [m,n] using x.reduced),nq,by simpa using RH,SH,TH⟩,p,q,r,hp,hq,hr⟩

end MagicSquareCircle289Twist
