import MagicSquareResearch.EdgeCoupledQuartics

/-! Primitive integer blocks and exact numerator content of the coupled edge quartics. -/

namespace MagicSquares.Witness.EdgeSieve

private theorem cast_zero {p n : ℕ} (h : p ∣ n) : (n : ZMod p) = 0 :=
  (ZMod.natCast_eq_zero_iff n p).mpr h

private theorem cast_ne_zero {p n : ℕ} (h : ¬ p ∣ n) : (n : ZMod p) ≠ 0 :=
  fun hz => h ((ZMod.natCast_eq_zero_iff n p).mp hz)

private theorem quartic_cast {p u k v x y z : ℕ} (e : u*x^4+k*z^4 = v*y^4) :
    (u : ZMod p)*(x : ZMod p)^4+(k : ZMod p)*(z : ZMod p)^4 =
      (v : ZMod p)*(y : ZMod p)^4 := by
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using
    congrArg (fun n : ℕ => (n : ZMod p)) e

private theorem not_common {p a d : ℕ} (hp : p.Prime) (h : a.Coprime d)
    (hd : p ∣ d) : ¬p ∣ a :=
  fun ha => hp.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd ha hd)

private theorem coprime_of_no_common {a b : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ∣ a → p ∣ b → False) : a.Coprime b := by
  apply Nat.coprime_iff_gcd_eq_one.mpr
  by_contra hn
  obtain ⟨p,hp,hg⟩ := Nat.exists_prime_and_dvd hn
  exact h p hp (hg.trans (Nat.gcd_dvd_left _ _)) (hg.trans (Nat.gcd_dvd_right _ _))

private theorem quartic_difference {A B C D : ℕ}
    (h₁ : 77*A^4+3*D^4 = 5*B^4) (h₂ : 17*A^4+63*D^4 = 5*C^4) :
    17*B^4+960*D^4 = 77*C^4 := by
  omega

private theorem fourth16 (n : ℕ) : (n : ZMod 16)^4 = ((n % 2 : ℕ) : ZMod 16) := by
  let i : Fin 16 := ⟨n % 16, by omega⟩
  have t : ∀ j : Fin 16, (j.val : ZMod 16)^4 = ((j.val % 2 : ℕ) : ZMod 16) := by
    decide +kernel
  simpa only [i, ZMod.natCast_mod, Nat.mod_mod_of_dvd n (by decide : 2 ∣ 16)] using t i

/-- The numerators of the two outer blocks have exactly one factor of two. -/
theorem edge_pole_integer_parity {A B C D : ℕ} (hD : Odd D)
    (h₁ : 77*A^4+3*D^4 = 5*B^4) (h₂ : 17*A^4+63*D^4 = 5*C^4) :
    Odd A ∧ 2 ∣ B ∧ 2 ∣ C ∧ Odd (B/2) ∧ Odd (C/2) := by
  let a : Fin 2 := ⟨A % 2, by omega⟩
  let b : Fin 2 := ⟨B % 2, by omega⟩
  let c : Fin 2 := ⟨C % 2, by omega⟩
  have first : ∀ i j k : Fin 2,
      (77 : ZMod 16)*i.val+3 = 5*j.val → (17 : ZMod 16)*i.val+63 = 5*k.val →
      i.val=1 ∧ j.val=0 ∧ k.val=0 := by decide +kernel
  have e₁ := quartic_cast (p := 16) h₁
  have e₂ := quartic_cast (p := 16) h₂
  rw [fourth16, fourth16, fourth16, Nat.odd_iff.mp hD] at e₁ e₂
  obtain ⟨ha,hb,hc⟩ := first a b c (by simpa [a,b] using e₁) (by simpa [a,c] using e₂)
  change A % 2 = 1 at ha
  change B % 2 = 0 at hb
  change C % 2 = 0 at hc
  have b2 : 2*(B/2) = B := by omega
  have c2 : 2*(C/2) = C := by omega
  have diff := quartic_difference h₁ h₂
  rw [← b2, ← c2, mul_pow, mul_pow] at diff
  have half : 17*(B/2)^4+60*D^4 = 77*(C/2)^4 := by omega
  have eh := quartic_cast (p := 16) half
  rw [fourth16, fourth16, fourth16, Nat.odd_iff.mp hD] at eh
  have second : ∀ i j : Fin 2, (17 : ZMod 16)*i.val+60 = 77*j.val →
      i.val=1 ∧ j.val=1 := by decide +kernel
  obtain ⟨hbo,hco⟩ := second ⟨B/2 % 2, by omega⟩ ⟨C/2 % 2, by omega⟩ (by simpa using eh)
  exact ⟨Nat.odd_iff.mpr ha, by omega, by omega, Nat.odd_iff.mpr hbo, Nat.odd_iff.mpr hco⟩

private theorem coeff_dvd {p u v x y z k : ℕ} (hp : p.Prime)
    (hx : p ∣ x) (hy : p ∣ y) (hz : ¬ p ∣ z) (e : u*x^4+k*z^4 = v*y^4) :
    p^4 ∣ k := by
  have dx : p^4 ∣ u*x^4 := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hx _) _
  have dy : p^4 ∣ v*y^4 := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hy _) _
  have dz : p^4 ∣ k*z^4 := (Nat.dvd_add_iff_right dx).mpr (e.symm ▸ dy)
  exact (((hp.coprime_iff_not_dvd.mpr hz).pow_left 4).pow_right 4).dvd_of_dvd_mul_right dz

private theorem coprime_AB {A B D : ℕ} (hAD : A.Coprime D)
    (h₁ : 77*A^4+3*D^4 = 5*B^4) : A.Coprime B := by
  apply coprime_of_no_common
  intro p hp ha hb
  have d := coeff_dvd hp ha hb (not_common hp hAD.symm ha) h₁
  have le := Nat.le_of_dvd (by decide : 0 < 3) d
  have big : 2^4 ≤ p^4 := Nat.pow_le_pow_left hp.two_le _
  norm_num at big
  omega

private theorem coprime_AC {A C D : ℕ} (hAD : A.Coprime D)
    (h₂ : 17*A^4+63*D^4 = 5*C^4) : A.Coprime C := by
  apply coprime_of_no_common
  intro p hp ha hc
  have d := coeff_dvd hp ha hc (not_common hp hAD.symm ha) h₂
  have le := Nat.le_of_dvd (by decide : 0 < 63) d
  by_cases e : p = 2
  · subst p
    exact (by decide : ¬ 2^4 ∣ (63 : ℕ)) d
  · have big : 3^4 ≤ p^4 := Nat.pow_le_pow_left (by have := hp.two_le; omega) _
    norm_num at big
    omega

private theorem coprime_half_BC {A B C D : ℕ} (hBD : B.Coprime D) (hB : 2 ∣ B)
    (hC : 2 ∣ C) (hBo : Odd (B/2))
    (h₁ : 77*A^4+3*D^4 = 5*B^4) (h₂ : 17*A^4+63*D^4 = 5*C^4) :
    (B/2).Coprime (C/2) := by
  have bd : B/2 ∣ B := ⟨2, by omega⟩
  have cd : C/2 ∣ C := ⟨2, by omega⟩
  apply coprime_of_no_common
  intro p hp hb hc
  have hb' := hb.trans bd
  have d := coeff_dvd hp hb' (hc.trans cd) (not_common hp hBD.symm hb')
    (quartic_difference h₁ h₂)
  have le := Nat.le_of_dvd (by decide : 0 < 960) d
  have lt : p < 6 := by
    by_contra! h
    have big : 6^4 ≤ p^4 := Nat.pow_le_pow_left h _
    norm_num at big
    omega
  have ne2 : p ≠ 2 := by
    intro eq
    subst p
    have := Nat.odd_iff.mp hBo
    omega
  have tab : ∀ q : Fin 6, q.val.Prime → q.val ≠ 2 → ¬ q.val^4 ∣ 960 := by decide +kernel
  exact tab ⟨p,lt⟩ hp ne2 d

/-- The common denominator and the three numerators, with the forced twos removed, are pairwise coprime. -/
theorem edge_pole_integer_blocks {A B C D : ℕ}
    (hD : Odd D) (hAD : A.Coprime D) (hBD : B.Coprime D) (hCD : C.Coprime D)
    (h₁ : 77*A^4+3*D^4 = 5*B^4) (h₂ : 17*A^4+63*D^4 = 5*C^4) :
    2 ∣ B ∧ 2 ∣ C ∧
      Pairwise (fun i j : Fin 4 => (![D,A,B/2,C/2] i).Coprime (![D,A,B/2,C/2] j)) := by
  obtain ⟨_,hB,hC,hBo,_⟩ := edge_pole_integer_parity hD h₁ h₂
  have bd : B/2 ∣ B := ⟨2, by omega⟩
  have cd : C/2 ∣ C := ⟨2, by omega⟩
  have hAb := (Nat.Coprime.coprime_dvd_left bd (coprime_AB hAD h₁).symm).symm
  have hAc := (Nat.Coprime.coprime_dvd_left cd (coprime_AC hAD h₂).symm).symm
  have hbD := Nat.Coprime.coprime_dvd_left bd hBD
  have hcD := Nat.Coprime.coprime_dvd_left cd hCD
  have hbc := coprime_half_BC hBD hB hC hBo h₁ h₂
  refine ⟨hB,hC,?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (hij rfl).elim
    | exact hAD
    | exact hAD.symm
    | exact hbD
    | exact hbD.symm
    | exact hcD
    | exact hcD.symm
    | exact hAb
    | exact hAb.symm
    | exact hAc
    | exact hAc.symm
    | exact hbc
    | exact hbc.symm

private theorem denominator_coefficients {A B C D p : ℕ} (hp : p.Prime) (hd : p ∣ D)
    (hAD : A.Coprime D) (hBD : B.Coprime D) (hCD : C.Coprime D)
    (h₁ : 77*A^4+3*D^4 = 5*B^4) (h₂ : 17*A^4+63*D^4 = 5*C^4) :
    ¬ p ∣ 6545 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have ha := pow_ne_zero 4 (cast_ne_zero (not_common hp hAD hd))
  have hb := pow_ne_zero 4 (cast_ne_zero (not_common hp hBD hd))
  have hc := pow_ne_zero 4 (cast_ne_zero (not_common hp hCD hd))
  have e₁ : (77 : ZMod p)*(A : ZMod p)^4 = 5*(B : ZMod p)^4 := by
    simpa [cast_zero hd] using quartic_cast (p := p) h₁
  have e₂ : (17 : ZMod p)*(A : ZMod p)^4 = 5*(C : ZMod p)^4 := by
    simpa [cast_zero hd] using quartic_cast (p := p) h₂
  have five : (5 : ZMod p) ≠ 0 := by
    intro f
    have z : (77 : ZMod p)*(A : ZMod p)^4 = 0 := by simpa [f] using e₁
    have g := (mul_eq_zero.mp z).resolve_right ha
    exact hp.not_dvd_one ((by decide : Nat.gcd 5 77 = 1) ▸ Nat.dvd_gcd
      ((ZMod.natCast_eq_zero_iff 5 p).mp f) ((ZMod.natCast_eq_zero_iff 77 p).mp g))
  have f77 : ¬ p ∣ 77 := by
    intro h
    have z : (77 : ZMod p) = 0 := cast_zero h
    exact mul_ne_zero five hb (by simpa [z] using e₁.symm)
  have f17 : ¬ p ∣ 17 := by
    intro h
    have z : (17 : ZMod p) = 0 := cast_zero h
    exact mul_ne_zero five hc (by simpa [z] using e₂.symm)
  intro h
  change p ∣ 5*(77*17) at h
  rcases hp.dvd_mul.mp h with h | h
  · exact five (cast_zero h)
  · exact (hp.dvd_mul.mp h).elim f77 f17

private theorem prime_dvd_fourth_term {p k n : ℕ} (hp : p.Prime) (hk : ¬p ∣ k) :
    p ∣ k*n^4 ↔ p ∣ n :=
  ⟨fun h => hp.dvd_of_dvd_pow ((hp.dvd_mul.mp h).resolve_left hk),
    fun h => dvd_mul_of_dvd_right (h.trans (dvd_pow_self _ (by decide))) _⟩

private theorem no_three_A {A B D : ℕ} (hAB : A.Coprime B)
    (h₁ : 77*A^4+3*D^4 = 5*B^4) : ¬3 ∣ A := by
  have hp : Nat.Prime 3 := by decide
  intro ha
  have hd : 3 ∣ 3*D^4 := dvd_mul_right _ _
  have hb := (prime_dvd_fourth_term hp (by decide : ¬(3 : ℕ) ∣ 5)).mp
    (h₁ ▸ dvd_add ((prime_dvd_fourth_term hp (by decide : ¬(3 : ℕ) ∣ 77)).mpr ha) hd)
  exact not_common hp hAB hb ha

private theorem no_five {A B C D : ℕ} (hD : ¬5 ∣ D)
    (h₁ : 77*A^4+3*D^4 = 5*B^4) (h₂ : 17*A^4+63*D^4 = 5*C^4) :
    (¬5 ∣ A) ∧ (¬5 ∣ B) ∧ (¬5 ∣ C) := by
  have hp : Nat.Prime 5 := by decide
  have ha : ¬5 ∣ A := by
    intro h
    have a := (prime_dvd_fourth_term hp (by decide : ¬(5 : ℕ) ∣ 77)).mpr h
    have d := (Nat.dvd_add_iff_right a).mpr (h₁.symm ▸ dvd_mul_right 5 (B^4))
    exact hD ((prime_dvd_fourth_term hp (by decide : ¬(5 : ℕ) ∣ 3)).mp d)
  have e := quartic_difference h₁ h₂
  have d : 5 ∣ 960*D^4 := dvd_mul_of_dvd_left (by decide : (5 : ℕ) ∣ 960) _
  have b := prime_dvd_fourth_term (n := B) hp (by decide : ¬(5 : ℕ) ∣ 17)
  have c := prime_dvd_fourth_term (n := C) hp (by decide : ¬(5 : ℕ) ∣ 77)
  have both : (5 ∣ B) ↔ (5 ∣ C) := by rw [← b, ← c, Nat.dvd_add_iff_left d, e]
  have hb : ¬5 ∣ B := fun h =>
    (by decide : ¬(5 : ℕ)^4 ∣ 960) (coeff_dvd hp h (both.mp h) hD e)
  exact ⟨ha,hb,fun h => hb (both.mpr h)⟩

private theorem no_seven {A B C D : ℕ} (hD : ¬7 ∣ D) (hAC : A.Coprime C)
    (h₁ : 77*A^4+3*D^4 = 5*B^4) (h₂ : 17*A^4+63*D^4 = 5*C^4) :
    (¬7 ∣ A) ∧ (¬7 ∣ B) ∧ (¬7 ∣ C) := by
  have hp : Nat.Prime 7 := by decide
  have a := prime_dvd_fourth_term (n := A) hp (by decide : ¬(7 : ℕ) ∣ 17)
  have c := prime_dvd_fourth_term (n := C) hp (by decide : ¬(7 : ℕ) ∣ 5)
  have d : 7 ∣ 63*D^4 := dvd_mul_of_dvd_left (by decide : (7 : ℕ) ∣ 63) _
  have both : (7 ∣ A) ↔ (7 ∣ C) := by rw [← a, ← c, Nat.dvd_add_iff_left d, h₂]
  have ha : ¬7 ∣ A := fun h => not_common hp hAC (both.mp h) h
  have hb : ¬7 ∣ B := by
    intro h
    have g : 7 ∣ 77*A^4 := dvd_mul_of_dvd_left (by decide : (7 : ℕ) ∣ 77) _
    have j := (Nat.dvd_add_iff_right g).mpr
      (h₁.symm ▸ (prime_dvd_fourth_term hp (by decide : ¬(7 : ℕ) ∣ 5)).mpr h)
    exact hD ((prime_dvd_fourth_term hp (by decide : ¬(7 : ℕ) ∣ 3)).mp j)
  exact ⟨ha,hb,fun h => ha (both.mpr h)⟩

private theorem eighth32 (n : ℕ) (h : Odd n) : (n : ZMod 32)^8 = 1 := by
  let i : Fin 32 := ⟨n % 32, by omega⟩
  have t : ∀ j : Fin 32, j.val % 2 = 1 → (j.val : ZMod 32)^8 = 1 := by decide +kernel
  simpa only [i,ZMod.natCast_mod] using t i
    (by simpa only [i,Nat.mod_mod_of_dvd n (by decide : 2 ∣ 32)] using Nat.odd_iff.mp h)

private theorem eighth5 (n : ℕ) (h : ¬5 ∣ n) : (n : ZMod 5)^8 = 1 := by
  let i : Fin 5 := ⟨n % 5, by omega⟩
  have t : ∀ j : Fin 5, j.val ≠ 0 → (j.val : ZMod 5)^8 = 1 := by decide +kernel
  simpa only [i,ZMod.natCast_mod] using t i (by change n % 5 ≠ 0; omega)

private theorem numerator_dvd_iff {p A D : ℕ} :
    p ∣ (1309*(A : ℤ)^8 - 189*(D : ℤ)^8).natAbs ↔
      (1309 : ZMod p)*(A : ZMod p)^8 - 189*(D : ZMod p)^8 = 0 := by
  rw [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rfl

private theorem common_prime_small {A B C D p : ℕ} (hp : p.Prime) (hd : ¬p ∣ D)
    (h₁ : 77*A^4+3*D^4 = 5*B^4) (h₂ : 17*A^4+63*D^4 = 5*C^4)
    (hn : p ∣ (1309*(A : ℤ)^8 - 189*(D : ℤ)^8).natAbs)
    (hm : p ∣ A ∨ p ∣ B ∨ p ∣ C) : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have dn : (D : ZMod p)^8 ≠ 0 := pow_ne_zero _ (cast_ne_zero hd)
  have en := numerator_dvd_iff.mp hn
  have dismiss {k : ℕ} (z : (k : ZMod p)*(D : ZMod p)^8 = 0) : p ∣ k :=
    (ZMod.natCast_eq_zero_iff k p).mp ((mul_eq_zero.mp z).resolve_right dn)
  have pp : p ∣ (210 : ℕ)^6 := by
    rcases hm with ha | hb | hc
    · have h : p ∣ 189 := dismiss (by
        have z : (A : ZMod p) = 0 := cast_zero ha
        simpa [z] using en)
      exact h.trans (by decide)
    · have e : (77 : ZMod p)*(A : ZMod p)^4+3*(D : ZMod p)^4 = 0 := by
        simpa [cast_zero hb] using quartic_cast (p := p) h₁
      have h : p ∣ 14400 := dismiss (by
        linear_combination 17*(77*(A : ZMod p)^4-3*(D : ZMod p)^4)*e - 77*en)
      exact h.trans (by decide)
    · have e : (17 : ZMod p)*(A : ZMod p)^4+63*(D : ZMod p)^4 = 0 := by
        simpa [cast_zero hc] using quartic_cast (p := p) h₂
      have h : p ∣ 302400 := dismiss (by
        linear_combination 17*en - 77*(17*(A : ZMod p)^4-63*(D : ZMod p)^4)*e)
      exact h.trans (by decide)
  have h := hp.dvd_of_dvd_pow pp
  change p ∣ 2*(3*(5*7)) at h
  simpa only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)] using h

/-- Exact cancellation in the center denominator supplied by the two integral quartics. -/
theorem edge_pole_integer_content {A B C D : ℕ}
    (hD : Odd D) (hAD : A.Coprime D) (hBD : B.Coprime D) (hCD : C.Coprime D)
    (h₁ : 77*A^4+3*D^4 = 5*B^4) (h₂ : 17*A^4+63*D^4 = 5*C^4) :
    Nat.gcd (1309*(A : ℤ)^8 - 189*(D : ℤ)^8).natAbs (10*(D*A*B*C)^2) = 160 := by
  let N := (1309*(A : ℤ)^8 - 189*(D : ℤ)^8).natAbs
  let M := D*A*(B/2)*(C/2)
  have den {p} (hp : p.Prime) (hd : p ∣ D) := denominator_coefficients hp hd hAD hBD hCD h₁ h₂
  have d5 : ¬ 5 ∣ D := fun h => den (by decide : Nat.Prime 5) h (by decide)
  have d7 : ¬ 7 ∣ D := fun h => den (by decide : Nat.Prime 7) h (by decide)
  obtain ⟨a5,b5,c5⟩ := no_five d5 h₁ h₂
  obtain ⟨a7,b7,c7⟩ := no_seven d7 (coprime_AC hAD h₂) h₁ h₂
  obtain ⟨aodd,hB,hC,bodd,codd⟩ := edge_pole_integer_parity hD h₁ h₂
  have bd : B/2 ∣ B := ⟨2, by omega⟩
  have cd : C/2 ∣ C := ⟨2, by omega⟩
  have mn : M.Coprime N := by
    apply coprime_of_no_common
    intro p hp hm hn
    by_cases dh : p ∣ D
    · let _ : Fact p.Prime := ⟨hp⟩
      have en := numerator_dvd_iff.mp hn
      have e : (1309 : ZMod p)*(A : ZMod p)^8 = 0 := by simpa [cast_zero dh] using en
      have z := (mul_eq_zero.mp e).resolve_right
        (pow_ne_zero _ (cast_ne_zero (not_common hp hAD dh)))
      exact den hp dh (((ZMod.natCast_eq_zero_iff 1309 p).mp z).trans (by decide))
    · have factors : p ∣ A ∨ p ∣ B ∨ p ∣ C := by
        dsimp only [M] at hm
        rcases hp.dvd_mul.mp hm with hab | hc
        · rcases hp.dvd_mul.mp hab with ha | hb
          · exact Or.inl ((hp.dvd_mul.mp ha).resolve_left dh)
          · exact Or.inr (Or.inl (hb.trans bd))
        · exact Or.inr (Or.inr (hc.trans cd))
      rcases common_prime_small hp dh h₁ h₂ hn factors with rfl | rfl | rfl | rfl
      · have ho : Odd M := ((hD.mul aodd).mul bodd).mul codd
        have := Nat.odd_iff.mp ho
        omega
      · have a3 := no_three_A (coprime_AB hAD h₁) h₁
        have a3z : (A : ZMod 3)^8 ≠ 0 := pow_ne_zero _ (cast_ne_zero a3)
        have en := numerator_dvd_iff.mp hn
        rw [show (1309 : ZMod 3) = 1 by decide, show (189 : ZMod 3) = 0 by decide,
          one_mul, zero_mul, sub_zero] at en
        exact a3z en
      · exact factors.elim a5 (fun f => f.elim b5 c5)
      · exact factors.elim a7 (fun f => f.elim b7 c7)
  have n32 : 32 ∣ N := numerator_dvd_iff.mpr (by rw [eighth32 _ aodd,eighth32 _ hD]; decide)
  have n5 : 5 ∣ N := numerator_dvd_iff.mpr (by rw [eighth5 _ a5,eighth5 _ d5]; decide)
  have n160 : 160 ∣ N :=
    (show Nat.Coprime 32 5 by decide).mul_dvd_of_dvd_of_dvd n32 n5
  have b2 : 2*(B/2) = B := by omega
  have c2 : 2*(C/2) = C := by omega
  have scale : 10*(D*A*B*C)^2 = 160*M^2 := by
    rw [← b2, ← c2]
    dsimp [M]
    ring
  change N.gcd (10*(D*A*B*C)^2) = 160
  rw [scale, Nat.gcd_comm N, (mn.pow_left 2).gcd_mul_right_cancel,
    Nat.gcd_eq_left_iff_dvd.mpr n160]

private theorem coupled_natural_quartics {R S U : ℚ} (h : CoupledQuartics R S U) :
    S.num.natAbs.Coprime R.den ∧ U.num.natAbs.Coprime R.den ∧
      77*R.num.natAbs^4+3*R.den^4 = 5*S.num.natAbs^4 ∧
      17*R.num.natAbs^4+63*R.den^4 = 5*U.num.natAbs^4 := by
  obtain ⟨hs,hu⟩ := coupled_common_denominator h
  obtain ⟨e₁,e₂⟩ := coupled_integral_equations h
  refine ⟨hs.symm ▸ S.reduced,hu.symm ▸ U.reduced,?_,?_⟩
  · have eq := congrArg Int.natAbs e₁
    rw [Int.natAbs_add_of_nonneg (show 0 ≤ (77 : ℤ)*R.num^4 by positivity)
      (show 0 ≤ 3*(R.den : ℤ)^4 by positivity)] at eq
    simpa [Int.natAbs_mul,Int.natAbs_pow] using eq
  · have eq := congrArg Int.natAbs e₂
    rw [Int.natAbs_add_of_nonneg (show 0 ≤ (17 : ℤ)*R.num^4 by positivity)
      (show 0 ≤ 63*(R.den : ℤ)^4 by positivity)] at eq
    simpa [Int.natAbs_mul,Int.natAbs_pow] using eq

theorem coupled_integer_content {R S U : ℚ} (h : CoupledQuartics R S U) (hD : Odd R.den) :
    Nat.gcd (1309*(R.num.natAbs : ℤ)^8 - 189*(R.den : ℤ)^8).natAbs
      (10*(R.den*R.num.natAbs*S.num.natAbs*U.num.natAbs)^2) = 160 := by
  obtain ⟨hs,hu,e₁,e₂⟩ := coupled_natural_quartics h
  exact edge_pole_integer_content hD R.reduced hs hu e₁ e₂

theorem coupled_integer_blocks {R S U : ℚ} (h : CoupledQuartics R S U) (hD : Odd R.den) :
    2 ∣ S.num.natAbs ∧ 2 ∣ U.num.natAbs ∧
      Pairwise (fun i j : Fin 4 =>
        (![R.den,R.num.natAbs,S.num.natAbs/2,U.num.natAbs/2] i).Coprime
          (![R.den,R.num.natAbs,S.num.natAbs/2,U.num.natAbs/2] j)) := by
  obtain ⟨hs,hu,e₁,e₂⟩ := coupled_natural_quartics h
  exact edge_pole_integer_blocks hD R.reduced hs hu e₁ e₂

#print axioms edge_pole_integer_parity
#print axioms edge_pole_integer_blocks
#print axioms edge_pole_integer_content
#print axioms coupled_integer_content
#print axioms coupled_integer_blocks

end MagicSquares.Witness.EdgeSieve
