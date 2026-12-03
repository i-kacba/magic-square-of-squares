import MagicSquareResearch.CenterPhaseRelationsValuations

/-! Local Gaussian content and the two coordinates of a stripped column word. -/
namespace MagicSquareCenter.OffsetDenominator

open ThreePrimeResidual ThreePrimeResidual.Physical PhaseRelations

private theorem strip_ordered {p a b : ℕ} {x y w : G} (px : Prime x)
    (cop : IsCoprime x y) (split : (p:G) = x*y) (nz : w ≠ 0)
    (left : multiplicity x w = a) (right : multiplicity y w = b) (le : a ≤ b) :
    ∃ u : G, w = (p:G)^a*u ∧ (a < b → y ∣ u ∧ ¬x ∣ u) := by
  have dx : x^a ∣ w := pow_dvd_of_le_multiplicity left.ge
  have dy : y^b ∣ w := pow_dvd_of_le_multiplicity right.ge
  obtain ⟨z,hz⟩ := cop.pow.mul_dvd dx dy
  let u := y^(b-a)*z
  have eq : w = (p:G)^a*u := by
    calc
      w = x^a * (y^a*y^(b-a))*z := by rw [←pow_add,Nat.add_sub_of_le le,hz]
      _ = (p:G)^a*u := by rw [split,mul_pow]; dsimp [u]; ring
  refine ⟨u,eq,fun lt => ⟨(dvd_pow_self y (by omega : b-a≠0)).trans (dvd_mul_right ..),?_⟩⟩
  rintro ⟨q,hq⟩
  have extra : x^(a+1) ∣ w := by
    refine ⟨y^a*q,?_⟩
    rw [eq,split,mul_pow,hq,pow_succ]
    ring
  have bad := (FiniteMultiplicity.of_prime_left px nz).le_multiplicity_of_pow_dvd extra
  omega

/-- After removal of the smaller exponent as rational content, an unbalanced
allocation leaves exactly one of the conjugate primes dividing the quotient. -/
theorem stripped_word {p t k : ℕ} {π w : G} (hp : p.Prime) (odd : p%2=1)
    (N : normZ π=p) (nz : w≠0) (B : t≤2*k)
    (L : multiplicity π w=t) (R : multiplicity (star π) w=2*k-t) :
    ∃ u : G, w=(p:G)^(min t (2*k-t))*u ∧
      (t≠k → (π ∣ u ∧ ¬star π ∣ u) ∨ (star π ∣ u ∧ ¬π ∣ u)) := by
  have prim : EFEComposite.Primitive π := by
    simpa using FullPrime.primitive_gaussian_power hp odd N 1
  have cop := Binary.cop_conj prim (N ▸ StageTwo.odd_prime odd : Odd (normZ π))
  have split := TwoPrimeCenter.norm_factor N
  by_cases le : t≤2*k-t
  · obtain ⟨u,E,U⟩ := strip_ordered (gaussian_prime_of_norm hp N) cop split nz L R le
    exact ⟨u,by rwa [min_eq_left le],fun ne => Or.inr (U (by omega))⟩
  · have le' : 2*k-t≤t := by omega
    obtain ⟨u,E,U⟩ := strip_ordered (gaussian_prime_of_norm hp ((normZ_star π).trans N))
      cop.symm (split.trans (mul_comm ..)) nz R L le'
    exact ⟨u,by rwa [min_eq_right le'],fun _ => Or.inl (U (by omega))⟩

/-- Both coordinates survive reduction modulo an odd split prime when the
quotient has only one Gaussian factor above it. Hence so does its offset. -/
theorem coordinates_of_one_side {p : ℕ} {x y u : G} (hp : p.Prime) (odd : p%2=1)
    (split : (p:G)=x*y) (N : normZ y=p) (hy : y ∣ u) (hx : ¬x ∣ u) :
    ¬(p:ℤ) ∣ u.re ∧ ¬(p:ℤ) ∣ u.im ∧ ¬(p:ℤ) ∣ offset u := by
  have prime := Nat.prime_iff_prime_int.mp hp
  have divN : (p:ℤ) ∣ u.re^2+u.im^2 := by
    change (p:ℤ) ∣ normZ u
    obtain ⟨z,hz⟩ := hy
    rw [hz,normZ_mul,N]
    exact dvd_mul_right ..
  have both (dr : (p:ℤ) ∣ u.re) (di : (p:ℤ) ∣ u.im) : False := by
    obtain ⟨a,ha⟩ := dr
    obtain ⟨b,hb⟩ := di
    apply hx
    apply (show x ∣ (p:G) by rw [split]; exact dvd_mul_right ..).trans
    refine ⟨⟨a,b⟩,?_⟩
    rw [←Int.cast_natCast]
    ext
    · simp [ha]
    · simp [hb]
  have dr : ¬(p:ℤ) ∣ u.re := by
    intro h
    apply both h
    apply prime.dvd_of_dvd_pow (n:=2)
    simpa using dvd_sub divN (h.trans (dvd_pow_self _ (by decide : 2≠0)))
  have di : ¬(p:ℤ) ∣ u.im := by
    intro h
    apply dr
    apply prime.dvd_of_dvd_pow (n:=2)
    simpa using dvd_sub divN (h.trans (dvd_pow_self _ (by decide : 2≠0)))
  have two : ¬(p:ℤ) ∣ 2 := by
    intro h
    have d : p ∣ 2 := by exact_mod_cast h
    have := (Nat.dvd_prime Nat.prime_two).mp d |>.resolve_left hp.ne_one
    omega
  refine ⟨dr,di,?_⟩
  rw [show offset u = 2*u.re*u.im by simp [offset,pow_two,Zsqrtd.im_mul]; ring]
  exact fun h => ((prime.dvd_mul.mp ((prime.dvd_mul.mp h).resolve_right di)).elim two dr)

theorem scale_offset (n : ℤ) (u : G) : offset ((n:G)*u)=n^2*offset u := by
  simp only [offset,mul_pow,←Int.cast_pow,Zsqrtd.im_mul,Zsqrtd.re_intCast,
    Zsqrtd.im_intCast,zero_mul,add_zero]

/-- Absolute fitting preserves the rational prime content of the displacement. -/
theorem offset_content {p t k : ℕ} {π w : G} {d : ℤ} (hp : p.Prime) (odd : p%2=1)
    (N : normZ π=p) (nz : w≠0) (B : t≤2*k)
    (L : multiplicity π w=t) (R : multiplicity (star π) w=2*k-t)
    (fit : |offset w|=|d|) :
    ∃ n : ℕ, d.natAbs=p^(2*min t (2*k-t))*n ∧ (t≠k → ¬p ∣ n) := by
  let m := min t (2*k-t)
  obtain ⟨u,E,U⟩ := stripped_word hp odd N nz B L R
  have mag : d.natAbs=(offset w).natAbs := by
    exact_mod_cast (show (d.natAbs:ℤ)=((offset w).natAbs:ℤ) by simpa using fit.symm)
  have scalar : (p:G)^m = (((p:ℤ)^m:ℤ):G) := by simp
  have scale : offset w=(p:ℤ)^(2*m)*offset u := by
    rw [E,scalar,scale_offset,←pow_mul,Nat.mul_comm m 2]
  refine ⟨(offset u).natAbs,?_,?_⟩
  · rw [mag,scale,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
  · intro ne h
    have D := Int.natCast_dvd.mpr h
    have split := TwoPrimeCenter.norm_factor N
    rcases U ne with ⟨pos,neg⟩ | ⟨pos,neg⟩
    · exact (coordinates_of_one_side hp odd (split.trans (mul_comm ..)) N pos neg).2.2 D
    · exact (coordinates_of_one_side hp odd split ((normZ_star π).trans N) pos neg).2.2 D

#print axioms offset_content
#print axioms stripped_word
#print axioms coordinates_of_one_side
end MagicSquareCenter.OffsetDenominator
