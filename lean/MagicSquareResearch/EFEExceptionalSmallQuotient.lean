import MagicSquareResearch.ThreePrimeResidualSplit

/-! Small congruence certificates for the level-eight skew quotient. -/
namespace ThreePrimeResidual.EFEExceptional

private theorem odd_square_eight (n : ℕ) (odd : n%2=1) : (n:ZMod 8)^2=1 := by
  have H : n=2*(n/2)+1 := by omega
  have F : ∀ t : ZMod 8, (2*t+1)^2=1 := by decide +kernel
  rw [H]
  push_cast
  exact F ((n/2:ℕ):ZMod 8)

private theorem exclude_quotients_nine :
    ∀ x z : ZMod 9, z^2≠0 → x^2≠z^2*17 ∧ x^2≠z^2*33 := by decide +kernel

private theorem skew_nonzero_five :
    ∀ x y z : ZMod 5, z≠0 → x^2+y^2=z^2 → x^2+9*y^2≠0 := by decide +kernel

private theorem cast_pow_ne_zero {d n m : ℕ} (hm : m.Prime) (hn : n.Prime) (h : n≠m)
    (div : m∣d) : (n:ZMod d)^n.succ ≠ 0 := by
  intro eq
  have hD : d ∣ n^n.succ := (ZMod.natCast_eq_zero_iff ..).mp (by simpa only [Nat.cast_pow] using eq)
  have hM := hm.dvd_of_dvd_pow (div.trans hD)
  exact h ((Nat.dvd_prime hn).mp hM |>.resolve_left hm.ne_one).symm

/-- All positive quotients up to 36 are eliminated except 1 and 9. The
variables may be swapped to cover either placement of the coefficient 9. -/
theorem small_skew_quotient {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (po : p%2=1) (ro : r%2=1) (p5 : p≠5) (r3 : r≠3)
    {x y k : ℤ} (hN : x^2+y^2=(p:ℤ)^8) (eq : x^2+9*y^2=(r:ℤ)^2*k)
    (kpos : 0<k) (kcap : k≤36) : k=1 ∨ k=9 := by
  have N8 := congrArg (fun n : ℤ => (n:ZMod 8)) hN
  have E8 := congrArg (fun n : ℤ => (n:ZMod 8)) eq
  push_cast at N8 E8
  have p8 : (p:ZMod 8)^8=1 := by
    rw [show 8=2*4 by decide,pow_mul,odd_square_eight p po,one_pow]
  rw [p8] at N8
  rw [show (9:ZMod 8)=1 by decide,one_mul,odd_square_eight r ro,one_mul,N8] at E8
  have K8 : k%8=1 := by
    have H := (ZMod.intCast_eq_intCast_iff' k 1 8).mp (by simpa using E8.symm)
    omega
  have options : k=1 ∨ k=9 ∨ k=17 ∨ k=25 ∨ k=33 := by omega
  have rz : (r:ZMod 9)^2≠0 := by
    intro eq
    have hD : 9 ∣ r^2 := (ZMod.natCast_eq_zero_iff ..).mp (by simpa only [Nat.cast_pow] using eq)
    have hM := Nat.prime_three.dvd_of_dvd_pow ((by decide : 3∣9).trans hD)
    exact r3 ((Nat.dvd_prime hr).mp hM |>.resolve_left Nat.prime_three.ne_one).symm
  have E9 := congrArg (fun n : ℤ => (n:ZMod 9)) eq
  push_cast at E9
  rw [show (9:ZMod 9)=0 by decide,zero_mul,add_zero] at E9
  rcases options with K|K|K|K|K
  · exact Or.inl K
  · exact Or.inr K
  · exfalso
    exact (exclude_quotients_nine (x:ZMod 9) (r:ZMod 9) rz).1 (by simpa [K] using E9)
  · exfalso
    have pz : (p:ZMod 5)^4≠0 := by
      intro eq
      have hD : 5 ∣ p^4 := (ZMod.natCast_eq_zero_iff ..).mp (by simpa only [Nat.cast_pow] using eq)
      have hM := Nat.prime_five.dvd_of_dvd_pow hD
      exact p5 ((Nat.dvd_prime hp).mp hM |>.resolve_left Nat.prime_five.ne_one).symm
    have N5 := congrArg (fun n : ℤ => (n:ZMod 5)) hN
    have E5 := congrArg (fun n : ℤ => (n:ZMod 5)) eq
    push_cast at N5 E5
    rw [show 8=4*2 by decide,pow_mul] at N5
    apply skew_nonzero_five (x:ZMod 5) (y:ZMod 5) _ pz N5
    simpa [K,show (25:ZMod 5)=0 by decide] using E5
  · exfalso
    exact (exclude_quotients_nine (x:ZMod 9) (r:ZMod 9) rz).2 (by simpa [K] using E9)

/-- The only Gaussian integers of norm 1 or 9 lie on the axes. -/
theorem small_norm_axis {x y : ℤ} (h : x^2+y^2=1 ∨ x^2+y^2=9) : x=0 ∨ y=0 := by
  have xSq : x^2≤(3:ℤ)^2 := by rcases h with E|E <;> nlinarith only [E,sq_nonneg y]
  have ySq : y^2≤(3:ℤ)^2 := by rcases h with E|E <;> nlinarith only [E,sq_nonneg x]
  obtain ⟨xl,xh⟩ := abs_le_of_sq_le_sq' xSq (by norm_num)
  obtain ⟨yl,yh⟩ := abs_le_of_sq_le_sq' ySq (by norm_num)
  interval_cases x <;> interval_cases y <;> norm_num at h <;> norm_num

#print axioms small_skew_quotient
#print axioms small_norm_axis
end ThreePrimeResidual.EFEExceptional

