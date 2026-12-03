import MagicSquareResearch.EdgeSingleCover

/-! Common denominators for the two coupled diagonal quartics. -/

namespace MagicSquares.Witness.EdgeSieve

def CoupledQuartics (R S U : ℚ) : Prop :=
  77*R^4+3 = 5*S^4 ∧ 17*R^4+63 = 5*U^4

section Valuation

variable {p : ℕ} [Fact p.Prime]
local notation "ord" => padicValRat p

private theorem pole_transfer {a c : ℕ} (ha : Squarefree a) (hc : Squarefree c)
    {x y b : ℚ} (hb : 0 ≤ ord b) (e : (a : ℚ)*x^4+b = (c : ℚ)*y^4)
    (hx : ord x < 0) : ord x = ord y ∧ ord (a : ℚ) = ord (c : ℚ) := by
  have ha0 : (a : ℚ) ≠ 0 := by
    exact_mod_cast (show a ≠ 0 from fun e => not_squarefree_zero (e ▸ ha))
  have hc0 : (c : ℚ) ≠ 0 := by
    exact_mod_cast (show c ≠ 0 from fun e => not_squarefree_zero (e ▸ hc))
  have hx0 : x ≠ 0 := by intro e; simp [e] at hx
  have va := singleValNatSquarefree (p := p) ha
  have vc := singleValNatSquarefree (p := p) hc
  have hl : ord ((a : ℚ)*x^4) = ord (a : ℚ) + 4*ord x := by
    rw [padicValRat.mul ha0 (pow_ne_zero _ hx0),padicValRat.pow]
    norm_num
  have hs : (a : ℚ)*x^4+b ≠ 0 ∧ ord ((a : ℚ)*x^4+b) = ord (a : ℚ)+4*ord x := by
    by_cases hz : b = 0
    · simpa only [hz,add_zero] using And.intro (mul_ne_zero ha0 (pow_ne_zero _ hx0)) hl
    · obtain ⟨hn,hs⟩ := singleValAdd (p := p) (mul_ne_zero ha0 (pow_ne_zero _ hx0)) hz
        (by rw [hl]; omega)
      exact ⟨hn,hs.trans hl⟩
  have hy : y ≠ 0 := by
    intro hy
    exact hs.1 (by simp [e,hy])
  have ev := hs.2
  rw [e,padicValRat.mul hc0 (pow_ne_zero _ hy),padicValRat.pow] at ev
  norm_num only [Nat.cast_ofNat] at ev
  omega

private theorem shifted_fourths_den {a c : ℕ} (ha : Squarefree a) (hc : Squarefree c)
    {x y b : ℚ} (hb : 0 ≤ ord b) (e : (a : ℚ)*x^4+b = (c : ℚ)*y^4) :
    (-ord x).toNat = (-ord y).toNat := by
  by_cases hx : ord x < 0
  · rw [(pole_transfer ha hc hb e hx).1]
  · have hy : ¬ ord y < 0 := by
      intro hy
      have e' : (c : ℚ)*y^4+(-b) = (a : ℚ)*x^4 := by linear_combination -e
      have h := (pole_transfer hc ha (by simpa only [padicValRat.neg] using hb) e' hy).1
      omega
    omega

theorem coupled_den_of_valuation (x : ℚ) : padicValNat p x.den = (-ord x).toNat := by
  have eq : ord x = (padicValNat p x.num.natAbs : ℤ)-(padicValNat p x.den : ℤ) := rfl
  by_cases hd : p ∣ x.den
  · have hn : ¬ p ∣ x.num.natAbs :=
      fun h => (Fact.out : p.Prime).not_dvd_one
        (x.reduced.gcd_eq_one ▸ Nat.dvd_gcd h hd)
    rw [padicValNat.eq_zero_of_not_dvd hn] at eq
    omega
  · rw [padicValNat.eq_zero_of_not_dvd hd] at eq ⊢
    omega

end Valuation

private theorem affine_den_eq {a b c : ℕ} (ha : Squarefree a) (hc : Squarefree c)
    {x y : ℚ} (e : (a : ℚ)*x^4+(b : ℚ) = (c : ℚ)*y^4) : x.den = y.den := by
  apply Nat.eq_of_factorization_eq x.den_ne_zero y.den_ne_zero
  intro p
  by_cases hp : p.Prime
  · let : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_def _ hp,Nat.factorization_def _ hp,coupled_den_of_valuation,coupled_den_of_valuation]
    exact shifted_fourths_den ha hc (by rw [singleValNat]; positivity) e
  · simp only [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem coupled_common_denominator {R S U : ℚ} (h : CoupledQuartics R S U) :
    R.den = S.den ∧ R.den = U.den := by
  exact ⟨affine_den_eq (by decide +kernel : Squarefree (77 : ℕ)) (by decide +kernel : Squarefree (5 : ℕ)) h.1,
    affine_den_eq (by decide +kernel : Squarefree (17 : ℕ)) (by decide +kernel : Squarefree (5 : ℕ)) h.2⟩

theorem coupled_integral_equations {R S U : ℚ} (h : CoupledQuartics R S U) :
    let D : ℤ := R.den
    77*R.num^4+3*D^4 = 5*S.num^4 ∧ 17*R.num^4+63*D^4 = 5*U.num^4 := by
  obtain ⟨dS,dU⟩ := coupled_common_denominator h
  have eR := R.num_div_den.symm
  have eS := S.num_div_den.symm
  have eU := U.num_div_den.symm
  rw [← dS] at eS
  rw [← dU] at eU
  have d0 : (R.den : ℚ) ≠ 0 := by exact_mod_cast R.den_ne_zero
  have h₁ := h.1
  have h₂ := h.2
  rw [eR,eS] at h₁
  rw [eR,eU] at h₂
  constructor
  · field_simp [d0] at h₁
    have e : (77 : ℚ)*(R.num : ℚ)^4 + 3*(R.den : ℚ)^4 = 5*(S.num : ℚ)^4 := by
      linear_combination h₁
    exact_mod_cast e
  · field_simp [d0] at h₂
    have e : (17 : ℚ)*(R.num : ℚ)^4 + 63*(R.den : ℚ)^4 = 5*(U.num : ℚ)^4 := by
      linear_combination h₂
    exact_mod_cast e

/-- The diagonal equations rule out the ramified coefficient primes in
every primitive denominator. -/
theorem coupled_denominator_prime {R S U : ℚ} (h : CoupledQuartics R S U)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ R.den) : ¬ p ∣ 6545 := by
  let : Fact p.Prime := ⟨hp⟩
  have hpos : 0 < padicValNat p R.den := Nat.pos_of_ne_zero
    ((dvd_iff_padicValNat_ne_zero R.den_ne_zero).mp hd)
  rw [coupled_den_of_valuation] at hpos
  have hx : padicValRat p R < 0 := by omega
  have h₁ := (pole_transfer (by decide +kernel : Squarefree (77 : ℕ))
    (by decide +kernel : Squarefree (5 : ℕ))
    (show 0 ≤ padicValRat p ((3 : ℕ) : ℚ) by rw [singleValNat]; positivity) h.1 hx).2
  have h₂ := (pole_transfer (by decide +kernel : Squarefree (17 : ℕ))
    (by decide +kernel : Squarefree (5 : ℕ))
    (show 0 ≤ padicValRat p ((63 : ℕ) : ℚ) by rw [singleValNat]; positivity) h.2 hx).2
  have h5 : ¬ p ∣ 5 := by
    intro hp5
    have e := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp hp5
    subst p
    have he : padicValRat 5 77 ≠ padicValRat 5 5 := by decide +kernel
    exact he h₁
  have v5 := singleValNatUnit (p := p) h5
  have v77 : padicValRat p ((77 : ℕ) : ℚ) = 0 := h₁.trans v5
  have v17 : padicValRat p ((17 : ℕ) : ℚ) = 0 := h₂.trans v5
  rw [singleValNat] at v77 v17
  have h77 : ¬ p ∣ 77 := fun hp77 =>
    (dvd_iff_padicValNat_ne_zero (by decide : (77 : ℕ) ≠ 0)).mp hp77 (by exact_mod_cast v77)
  have h17 : ¬ p ∣ 17 := fun hp17 =>
    (dvd_iff_padicValNat_ne_zero (by decide : (17 : ℕ) ≠ 0)).mp hp17 (by exact_mod_cast v17)
  change ¬p ∣ 5*(77*17)
  intro hd'
  rcases hp.dvd_mul.mp hd' with h | h
  · exact h5 h
  · rcases hp.dvd_mul.mp h with h | h
    · exact h77 h
    · exact h17 h

/-- At every denominator prime, both prescribed ratios are nonzero fourth
powers in the residue field. -/
theorem coupled_denominator_fourth_residues {R S U : ℚ} (h : CoupledQuartics R S U)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ R.den) :
    ∃ B C : ZMod p, B ≠ 0 ∧ C ≠ 0 ∧ (77 : ZMod p) = 5*B^4 ∧ (17 : ZMod p) = 5*C^4 := by
  let : Fact p.Prime := ⟨hp⟩
  have hbad := coupled_denominator_prime h hp hd
  have hn {a : ℕ} (h : a ∣ 6545) : (a : ZMod p) ≠ 0 := by
    intro hz
    exact hbad ((ZMod.natCast_eq_zero_iff a p).mp hz |>.trans h)
  have d0 : (R.den : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have a0 : (R.num : ZMod p) ≠ 0 := by
    intro hz
    have hx := (ZMod.intCast_zmod_eq_zero_iff_dvd R.num p).mp hz
    have hx' : p ∣ R.num.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hx
    exact hp.not_dvd_one (R.reduced.gcd_eq_one ▸ Nat.dvd_gcd hx' hd)
  obtain ⟨e1,e2⟩ := coupled_integral_equations h
  have v₁ : (77 : ZMod p)*(R.num : ZMod p)^4 = 5*(S.num : ZMod p)^4 := by
    simpa [d0] using congrArg (fun z : ℤ => (z : ZMod p)) e1
  have v₂ : (17 : ZMod p)*(R.num : ZMod p)^4 = 5*(U.num : ZMod p)^4 := by
    simpa [d0] using congrArg (fun z : ℤ => (z : ZMod p)) e2
  have b0 : (S.num : ZMod p) ≠ 0 := by
    intro s0
    have h77 : (77 : ZMod p) ≠ 0 := hn (by decide : (77 : ℕ) ∣ 6545)
    exact (mul_ne_zero h77 (pow_ne_zero _ a0)) (by rwa [s0, zero_pow (by decide : (4 : ℕ) ≠ 0), mul_zero] at v₁)
  have c0 : (U.num : ZMod p) ≠ 0 := by
    intro s0
    have h17 : (17 : ZMod p) ≠ 0 := hn (by decide : (17 : ℕ) ∣ 6545)
    exact (mul_ne_zero h17 (pow_ne_zero _ a0)) (by rwa [s0, zero_pow (by decide : (4 : ℕ) ≠ 0), mul_zero] at v₂)
  refine ⟨(S.num : ZMod p)/(R.num : ZMod p), (U.num : ZMod p)/(R.num : ZMod p),
    div_ne_zero b0 a0, div_ne_zero c0 a0,?_,?_⟩
  · rw [div_pow]
    field_simp [a0]
    exact v₁
  · rw [div_pow]
    field_simp [a0]
    exact v₂

theorem coupled_collision_signs {R S U : ℚ} (h : CoupledQuartics R S U) :
    R^4=1 ↔ (R=1 ∨ R= -1) ∧ (S=2 ∨ S= -2) ∧ (U=2 ∨ U= -2) := by
  have roots {a b : ℚ} (e : a^4=b^4) : a=b ∨ a= -b := by
    have hprod : (a^2-b^2)*(a^2+b^2)=0 := by linear_combination e
    have hs : a^2=b^2 := by
      rcases mul_eq_zero.mp hprod with hp | hp
      · exact sub_eq_zero.mp hp
      · nlinarith [sq_nonneg a,sq_nonneg b]
    have eq : (a-b)*(a+b)=0 := by linear_combination hs
    rcases mul_eq_zero.mp eq with hp | hp
    · exact Or.inl (sub_eq_zero.mp hp)
    · exact Or.inr (by linarith)
  constructor
  · intro hR
    have hS : S^4 = 2^4 := by unfold CoupledQuartics at h; nlinarith only [h.1,hR]
    have hU : U^4 = 2^4 := by unfold CoupledQuartics at h; nlinarith only [h.2,hR]
    exact ⟨roots (by simpa using hR : R^4=(1:ℚ)^4),roots hS,roots hU⟩
  · rintro ⟨hR | hR,_,_⟩ <;> norm_num [hR]

private theorem fourth_at_five {a x y : ℚ} (ha : a ≠ 0) (hv : padicValRat 5 a = 0)
    (e : a*x^4 = 5*y^4) : x = 0 ∧ y = 0 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have x0 : x = 0 := by
    by_contra hx
    have hy : y ≠ 0 := by
      intro hz
      exact (mul_ne_zero ha (pow_ne_zero 4 hx))
        (by simpa only [hz, zero_pow (by decide : (4 : ℕ) ≠ 0), mul_zero] using e)
    have h := congrArg (padicValRat 5) e
    rw [padicValRat.mul ha (pow_ne_zero _ hx),
      padicValRat.mul (by norm_num : (5 : ℚ) ≠ 0) (pow_ne_zero _ hy),
      padicValRat.pow,padicValRat.pow,hv] at h
    have v5 : padicValRat 5 5 = 1 := by decide +kernel
    rw [v5] at h
    omega
  refine ⟨x0, ?_⟩
  by_contra hy
  exact (mul_ne_zero (by norm_num : (5 : ℚ) ≠ 0) (pow_ne_zero 4 hy))
    (by simpa only [x0, zero_pow (by decide : (4 : ℕ) ≠ 0), mul_zero] using e.symm)

/-- The projective fiber over the affine line has no rational point at infinity. -/
theorem coupled_infinity {A B C : ℚ}
    (h₁ : 77*A^4 = 5*B^4) (h₂ : 17*A^4 = 5*C^4) : A=0 ∧ B=0 ∧ C=0 := by
  have h := fourth_at_five (by norm_num) (by decide +kernel) h₁
  exact ⟨h.1,h.2,(fourth_at_five (by norm_num) (by decide +kernel) h₂).2⟩

theorem coupled_nonzero_r {R S U : ℚ} (h : CoupledQuartics R S U) : R ≠ 0 := by
  intro hR
  have h₁ := h.1
  have e : (3 : ℚ)*1^4 = 5*S^4 := by simpa [hR] using h₁
  have h0 := (fourth_at_five (by norm_num) (by decide +kernel) e).1
  norm_num at h0

theorem coupled_seed {R S U : ℚ}
    (hR : R=1 ∨ R= -1) (hS : S=2 ∨ S= -2) (hU : U=2 ∨ U= -2) :
    CoupledQuartics R S U := by
  rcases hR with hR|hR <;> rcases hS with hS|hS <;> rcases hU with hU|hU <;>
    norm_num [CoupledQuartics,hR,hS,hU]

#print axioms coupled_infinity
#print axioms coupled_seed

#print axioms coupled_common_denominator
#print axioms coupled_denominator_fourth_residues
#print axioms coupled_collision_signs

end MagicSquares.Witness.EdgeSieve
