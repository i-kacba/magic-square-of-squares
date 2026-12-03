import MagicSquareResearch.EFEScaledPhase
import MagicSquareResearch.EFECoordinateAlgebra

/-! Primitive Gaussian vectors at composite odd norms. -/
namespace ThreePrimeResidual.EFEComposite
open EFECoordinateAlgebra (ModG)
open EFEPhaseFibers

abbrev Primitive (a : G) : Prop := a.re.natAbs.Coprime a.im.natAbs

private theorem not_dvd_coords {s : ℕ} (hs : s.Prime) {a : G} (ha : Primitive a)
    (hre : (s:ℤ) ∣ a.re) (him : (s:ℤ) ∣ a.im) : False := by
  have D : s∣1 := by
    rw [←ha.gcd_eq_one]
    exact Nat.dvd_gcd (Int.natCast_dvd.mp hre) (Int.natCast_dvd.mp him)
  exact hs.ne_one (Nat.dvd_one.mp D)

private theorem square_trace_mod {s : ℤ} {a : G} (h : s ∣ normZ a) :
    ModG s (a^2) (((2*a.re:ℤ):G)*a) := by
  have E : a^2 = (((2*a.re:ℤ):G)*a) - ((normZ a:ℤ):G) := by
    ext <;> simp [normZ,pow_two,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring
  have Z : ModG s ((normZ a:ℤ):G) 0 := by
    constructor
    · exact Int.modEq_zero_iff_dvd.mpr h
    · exact Int.ModEq.rfl
  have M := (ModG.refl s (((2*a.re:ℤ):G)*a)).sub Z
  simpa only [←E,sub_zero] using M

private theorem trace_power_mod {s : ℤ} {a : G} (h : s ∣ normZ a) (n : ℕ) :
    ModG s (a^(n+1)) ((((2*a.re)^n:ℤ):G)*a) := by
  induction n with
  | zero => simpa using ModG.refl s a
  | succ n ih =>
    have H := ih.mul (ModG.refl s a)
    have J := (ModG.refl s ((((2*a.re)^n:ℤ):G))).mul (square_trace_mod h)
    have E : ((((2*a.re)^n:ℤ):G)*a)*a = (((2*a.re)^n:ℤ):G)*(a^2) := by ring
    have F : (((2*a.re)^n:ℤ):G)*((((2*a.re:ℤ):G))*a) =
        (((2*a.re)^(n+1):ℤ):G)*a := by
      rw [pow_succ]
      push_cast
      ring
    rw [E,←pow_succ] at H
    rw [F] at J
    exact ⟨H.1.trans J.1,H.2.trans J.2⟩

/-- All powers of a primitive Gaussian integer of odd norm have primitive
integer coordinates. The trace recurrence handles every possible prime
divisor of the norm at once. -/
theorem primitive_pow {a : G} (ha : Primitive a) (odd : Odd (normZ a)) (n : ℕ) :
    Primitive (a^n) := by
  cases n with
  | zero => simp [Primitive]
  | succ n =>
    apply Nat.coprime_of_dvd'
    intro s hs hx hy
    exfalso
    have re : (s:ℤ) ∣ (a^(n+1)).re := Int.natCast_dvd.mpr hx
    have im : (s:ℤ) ∣ (a^(n+1)).im := Int.natCast_dvd.mpr hy
    have D := dvd_add (re.trans (dvd_pow_self _ (by decide : 2≠0)))
      (im.trans (dvd_pow_self _ (by decide : 2≠0)))
    change (s:ℤ) ∣ normZ (a^(n+1)) at D
    rw [normZ_pow] at D
    have prime := Nat.prime_iff_prime_int.mp hs
    have normD : (s:ℤ) ∣ normZ a := prime.dvd_of_dvd_pow D
    have xND : ¬(s:ℤ) ∣ a.re := by
      intro hx'
      have yy : (s:ℤ) ∣ a.im^2 := by
        have E : normZ a-a.re^2=a.im^2 := by unfold normZ; ring
        rw [←E]
        exact dvd_sub normD (hx'.trans (dvd_pow_self _ (by decide : 2≠0)))
      exact not_dvd_coords hs ha hx' (prime.dvd_of_dvd_pow yy)
    have twoND : ¬(s:ℤ) ∣ 2 := by
      intro hh
      have hh' : s∣2 := by exact_mod_cast hh
      have sTwo : s=2 := (Nat.dvd_prime Nat.prime_two).mp hh' |>.resolve_left hs.ne_one
      subst s
      obtain ⟨u,hu⟩ := odd
      obtain ⟨v,hv⟩ := normD
      omega
    have Z := (trace_power_mod normD n).1.symm.trans (Int.modEq_zero_iff_dvd.mpr re)
    have W : (s:ℤ) ∣ (2*a.re)^n*a.re := by
      apply Int.modEq_zero_iff_dvd.mp
      simpa only [Zsqrtd.re_mul,Zsqrtd.re_intCast,Zsqrtd.im_intCast,zero_mul,mul_zero,add_zero] using Z
    rcases prime.dvd_mul.mp W with H|H
    · rcases prime.dvd_mul.mp (prime.dvd_of_dvd_pow H) with H|H
      · exact twoND H
      · exact xND H
    · exact xND H

private theorem norm_as_product (a : G) : ((normZ a:ℤ):G)=a*star a := by
  rw [normZ_eq,Zsqrtd.norm_eq_mul_conj]

private theorem cancel_product_mod {a b : G} {s : ℕ} (hs : s.Prime)
    (ha : Primitive a) (hb : ¬(s:ℤ) ∣ normZ b) (h : ModG (s:ℤ) (a*b) 0) : False := by
  have H := h.mul (ModG.refl (s:ℤ) (star b))
  rw [mul_assoc,←norm_as_product,zero_mul] at H
  have h1 : (s:ℤ) ∣ a.re*normZ b := by
    apply Int.modEq_zero_iff_dvd.mp
    simpa [Zsqrtd.re_mul] using H.1
  have h2 : (s:ℤ) ∣ a.im*normZ b := by
    apply Int.modEq_zero_iff_dvd.mp
    simpa [Zsqrtd.im_mul] using H.2
  have pr := Nat.prime_iff_prime_int.mp hs
  exact not_dvd_coords hs ha ((pr.dvd_mul.mp h1).resolve_right hb) ((pr.dvd_mul.mp h2).resolve_right hb)

/-- Primitive Gaussian integers with coprime rational norms have a
primitive product. -/
theorem primitive_mul {a b : G} (ha : Primitive a) (hb : Primitive b)
    (nrm : (normZ a).natAbs.Coprime (normZ b).natAbs) : Primitive (a*b) := by
  apply Nat.coprime_of_dvd'
  intro s hs hx hy
  exfalso
  have H : ModG (s:ℤ) (a*b) 0 :=
    ⟨Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd.mpr hx),
      Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd.mpr hy)⟩
  by_cases B : (s:ℤ) ∣ normZ b
  · have A : ¬ (s:ℤ) ∣ normZ a := by
      intro E
      have F : s∣1 := by
        rw [←nrm.gcd_eq_one]
        exact Nat.dvd_gcd (Int.natCast_dvd.mp E) (Int.natCast_dvd.mp B)
      exact hs.ne_one (Nat.dvd_one.mp F)
    exact cancel_product_mod hs hb A (by simpa only [mul_comm] using H)
  · exact cancel_product_mod hs ha B H

private theorem natAbs_one_sq {x : ℤ} (h : x.natAbs=1) : x^2=1 := by
  have H := congrArg (fun n : ℕ => (n:ℤ)^2) h
  simpa only [Int.natCast_natAbs,sq_abs,Nat.cast_one,one_pow] using H

theorem primitive_off_axes {a : G} (ha : Primitive a) (gt : 1<normZ a) :
    a.re≠0 ∧ a.im≠0 := by
  have eq : Int.gcd a.re a.im=1 := ha
  change 1<a.re^2+a.im^2 at gt
  constructor
  · intro h
    have D : a.im.natAbs=1 := by simpa [h] using eq
    simp [h,natAbs_one_sq D] at gt
  · intro h
    have D : a.re.natAbs=1 := by simpa [h] using eq
    simp [h,natAbs_one_sq D] at gt

theorem pow_off_axes {a : G} (ha : Primitive a) (odd : Odd (normZ a)) (gt : 1<normZ a)
    {n : ℕ} (hn : 0<n) : (a^n).re≠0 ∧ (a^n).im≠0 := by
  apply primitive_off_axes (primitive_pow ha odd n)
  rw [normZ_pow]
  exact one_lt_pow₀ gt (Nat.ne_of_gt hn)

theorem nonzero_of_norm_gt {a : G} (gt : 1<normZ a) : a≠0 := by
  rintro rfl
  simp [normZ] at gt

theorem phase_ne_zero {a : G} (gt : 1<normZ a) : phase a≠0 := by
  have A := nonzero_of_norm_gt gt
  exact div_ne_zero (emb_ne (pow_ne_zero _ A)) (emb_ne (pow_ne_zero _ (by simpa using A)))

theorem phase_off_axes {a : G} (ha : Primitive a) (odd : Odd (normZ a)) (gt : 1<normZ a) :
    phase a≠1 ∧ phase a≠ -1 := by
  obtain ⟨re,im⟩ := pow_off_axes ha odd gt (by decide : 0<2)
  have A := nonzero_of_norm_gt gt
  have D : emb ((star a)^2)≠0 := emb_ne (pow_ne_zero _ (by simpa using A))
  constructor
  · intro eq
    have E := (div_eq_iff D).mp eq
    have Q : a^2=star (a^2) := (IsFractionRing.injective G K) (by simpa only [one_mul,star_pow] using E)
    have I := congrArg (fun w : G => w.im) Q
    change (a^2).im = -(a^2).im at I
    omega
  · intro eq
    have E := (div_eq_iff D).mp eq
    have Q : a^2= -star (a^2) := (IsFractionRing.injective G K)
      (by simpa only [neg_one_mul,map_neg,star_pow] using E)
    have R := congrArg (fun w : G => w.re) Q
    change (a^2).re = -(a^2).re at R
    omega

/-- The diagonal axial factors of the EFE torus cannot vanish for
primitive blocks with coprime odd norms greater than one. -/
theorem phase_product_off_axes {a c : G} (ha : Primitive a) (hc : Primitive c)
    (ao : Odd (normZ a)) (co : Odd (normZ c)) (ag : 1<normZ a) (cg : 1<normZ c)
    (nrm : (normZ a).natAbs.Coprime (normZ c).natAbs) :
    phase a*phase c≠1 ∧ phase a*phase c≠ -1 := by
  have P : Primitive (a*c) := primitive_mul ha hc nrm
  have O : Odd (normZ (a*c)) := by rw [normZ_mul]; exact ao.mul co
  have Gt : 1<normZ (a*c) := by
    rw [normZ_mul]
    nlinarith only [ag,cg,mul_pos (sub_pos.mpr ag) (sub_pos.mpr cg)]
  have eq : phase a*phase c=phase (a*c) := by
    simp [phase,star_mul,mul_pow,map_pow,map_mul,div_mul_div_comm,mul_comm]
  rw [eq]
  exact phase_off_axes P O Gt

theorem direction_of_equal_phase {a c : G} (ha : Primitive a) (hc : Primitive c)
    (ao : Odd (normZ a)) (co : Odd (normZ c)) (ag : 1<normZ a) (cg : 1<normZ c)
    (eq : phase a=phase c) : PM (a^2) (c^2) :=
  EFEScaled.primitive_direction_of_equal_phase (nonzero_of_norm_gt ag) (nonzero_of_norm_gt cg)
    (primitive_pow ha ao 2) (primitive_pow hc co 2) eq

theorem norm_of_equal_phase {a c : G} (ha : Primitive a) (hc : Primitive c)
    (ao : Odd (normZ a)) (co : Odd (normZ c)) (ag : 1<normZ a) (cg : 1<normZ c)
    (eq : phase a=phase c) : normZ a=normZ c := by
  have E : normZ (a^2)=normZ (c^2) := by
    rcases direction_of_equal_phase ha hc ao co ag cg eq with H|H
    · rw [H]
    · rw [H]
      change (-(c^2):G).re^2+(-(c^2):G).im^2=(c^2).re^2+(c^2).im^2
      simp
  rw [normZ_pow,normZ_pow] at E
  have T : (normZ a-normZ c)*(normZ a+normZ c)=0 := by linear_combination E
  rcases mul_eq_zero.mp T with H|H <;> omega

#print axioms primitive_pow
#print axioms primitive_mul
#print axioms pow_off_axes
#print axioms phase_product_off_axes
#print axioms norm_of_equal_phase
end ThreePrimeResidual.EFEComposite

