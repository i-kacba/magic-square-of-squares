import MagicSquareResearch.WitnessSmoothEdge

namespace MagicSquares.Witness.SmoothEdge

def branch (i : Fin 4) : ℤ := ![5049, -2499, -99, 49] i

def badPrimes : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 37}

def integralFactor (m : ℤ) (n : ℕ) (i : Fin 4) : ℕ :=
  (m-branch i*(n : ℤ)).natAbs

def parityMask (m : ℤ) (n p : ℕ) (i : Fin 4) : Bool :=
  decide ((integralFactor m n i).factorization p % 2 = 1)

def Feasible (p : ℕ) (mask : Fin 4 → Bool) : Prop :=
  (∑ i, if mask i then (1 : ℕ) else 0) % 2 = 0 ∧
  ∀ i j, mask i = true → mask j = true → p ∣ (branch i-branch j).natAbs

instance feasibleDecidable (p : ℕ) (mask : Fin 4 → Bool) : Decidable (Feasible p mask) := by
  unfold Feasible
  infer_instance

def masks (p : ℕ) : Finset (Fin 4 → Bool) := Finset.univ.filter (Feasible p)

theorem mask_counts : (masks 2).card=8 ∧ (masks 3).card=4 ∧ (masks 5).card=3 ∧
    (masks 7).card=2 ∧ (masks 11).card=2 ∧ (masks 13).card=3 ∧
    (masks 17).card=2 ∧ (masks 37).card=3 := by decide +kernel

private theorem differences_supported :
    ∀ i j : Fin 4, i ≠ j → (branch i-branch j).natAbs ∣ (2*3*5*7*11*13*17*37 : ℕ)^6 := by
  decide +kernel

private theorem prime_of_bit {m : ℤ} {n p : ℕ} {i : Fin 4}
    (hi : parityMask m n p i = true) : p.Prime ∧ p ∣ integralFactor m n i := by
  simp only [parityMask, decide_eq_true_eq] at hi
  have hn : (integralFactor m n i).factorization p ≠ 0 := by omega
  have h := mt (Nat.factorization_eq_zero_iff _ _).mpr hn
  exact ⟨by tauto, by tauto⟩

private theorem same_residue {m : ℤ} {n p : ℕ} {i j : Fin 4}
    (hc : m.natAbs.Coprime n) (hp : p.Prime)
    (hi : p ∣ integralFactor m n i) (hj : p ∣ integralFactor m n j) :
    p ∣ (branch i-branch j).natAbs := by
  let _ : Fact p.Prime := ⟨hp⟩
  have reduction (k : Fin 4) (hk : p ∣ integralFactor m n k) :
      (m : ZMod p) = (branch k : ZMod p)*(n : ZMod p) := by
    apply sub_eq_zero.mp
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd (m-branch k*(n : ℤ)) p).mpr (Int.natCast_dvd.mpr hk)
  have hi' := reduction i hi
  have hj' := reduction j hj
  have hn : (n : ZMod p) ≠ 0 := by
    intro hz
    have hm : (m : ZMod p) = 0 := by rw [hi', hz, mul_zero]
    have hd₀ := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp hm)
    have hd₁ := (ZMod.natCast_eq_zero_iff n p).mp hz
    exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hd₀ hd₁)
  have he := mul_right_cancel₀ hn (hi'.symm.trans hj')
  apply Int.natCast_dvd.mp
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  rw [Int.cast_sub, he, sub_self]

private theorem bitVal (m : ℤ) (n p : ℕ) (i : Fin 4) :
    (if parityMask m n p i then (1 : ℕ) else 0) = (integralFactor m n i).factorization p % 2 := by
  simp only [parityMask, decide_eq_true_eq]
  split <;> omega

theorem integral_profile {m : ℤ} {n : ℕ} (hc : m.natAbs.Coprime n)
    (hn : ∀ i, integralFactor m n i ≠ 0) (hs : IsSquare (∏ i, integralFactor m n i)) :
    (∀ p, parityMask m n p ∈ masks p) ∧
    (∀ p i, parityMask m n p i = true → p ∈ badPrimes) := by
  have feasible (p : ℕ) : Feasible p (parityMask m n p) := by
    constructor
    · have hsum : (∑ i, (integralFactor m n i).factorization p) % 2 = 0 := by
        obtain ⟨r, hr⟩ := hs
        have hrn : r ≠ 0 := by
          intro hz
          have hpn : (∏ i, integralFactor m n i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hn i)
          exact hpn (by rw [hr, hz, mul_zero])
        rw [← Nat.factorization_prod_apply (fun i _ => hn i), hr, Nat.factorization_mul hrn hrn, Finsupp.add_apply]
        omega
      simp_rw [bitVal]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hsum ⊢
      omega
    · intro i j hi hj
      obtain ⟨hp, hd⟩ := prime_of_bit hi
      exact same_residue hc hp hd (prime_of_bit hj).2
  constructor
  · intro p
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, feasible p⟩
  · intro p i hi
    obtain ⟨hp, hd⟩ := prime_of_bit hi
    have hj : ∃ j, j ≠ i ∧ parityMask m n p j = true := by
      by_contra! h
      have hsum : (∑ j, if parityMask m n p j then (1 : ℕ) else 0) = 1 := by
        rw [Finset.sum_eq_single i]
        · simp [hi]
        · intro j _ hj; simp [h j hj]
        · simp
      have he := (feasible p).1
      rw [hsum] at he
      omega
    obtain ⟨j, hji, hj⟩ := hj
    have hd := hp.dvd_of_dvd_pow ((feasible p).2 i j hi hj |>.trans (differences_supported i j hji.symm))
    simp only [hp.dvd_mul] at hd
    simpa only [badPrimes, Finset.mem_insert, Finset.mem_singleton,
      Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13),
      Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17),
      Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 37), or_assoc] using hd

theorem clear_denominator {t : ℚ} (hl : 49<t) (hu : t<5049) (hs : IsSquare (quartic t)) :
    (∀ i, integralFactor t.num t.den i ≠ 0) ∧ IsSquare (∏ i, integralFactor t.num t.den i) := by
  have hd : 0 < (t.den : ℚ) := by exact_mod_cast t.den_pos
  have hnum : (t.num : ℚ) = (t.den : ℚ)*t := by
    rw [mul_comm]
    exact (div_eq_iff (ne_of_gt hd)).mp (Rat.num_div_den t)
  have hcast (i : Fin 4) :
      (integralFactor t.num t.den i : ℚ) = (t.den : ℚ)*|t-(branch i : ℚ)| := by
    unfold integralFactor
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_natCast, hnum]
    rw [show (t.den : ℚ)*t-(branch i : ℚ)*(t.den : ℚ) = (t.den : ℚ)*(t-(branch i : ℚ)) by ring,
      abs_mul, abs_of_pos hd]
  have e₀ : |t-(branch 0 : ℚ)|=5049-t := by
    change |t-5049|=5049-t
    rw [abs_of_neg (sub_neg.mpr hu)]; ring
  have e₁ : |t-(branch 1 : ℚ)|=t+2499 := by
    change |t-(-2499)|=t+2499
    rw [abs_of_pos (by linarith : 0<t-(-2499))]; ring
  have e₂ : |t-(branch 2 : ℚ)|=t+99 := by
    change |t-(-99)|=t+99
    rw [abs_of_pos (by linarith : 0<t-(-99))]; ring
  have e₃ : |t-(branch 3 : ℚ)|=t-49 := by
    change |t-49|=t-49
    exact abs_of_pos (sub_pos.mpr hl)
  have hprod : ((∏ i, integralFactor t.num t.den i : ℕ) : ℚ) = (t.den : ℚ)^4*quartic t := by
    rw [Nat.cast_prod]
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, hcast, quartic]
    change ((t.den : ℚ)*|t-(branch 0 : ℚ)|)*(((t.den : ℚ)*|t-(branch 1 : ℚ)|)*
      (((t.den : ℚ)*|t-(branch 2 : ℚ)|)*((t.den : ℚ)*|t-(branch 3 : ℚ)|))) = _
    rw [e₀, e₁, e₂, e₃]
    ring
  constructor
  · intro i he
    rw [Finset.prod_eq_zero (Finset.mem_univ i) he, Nat.cast_zero] at hprod
    have hp : 0 < (t.den : ℚ)^4*quartic t := by
      unfold quartic
      have h₀ : 0 < 5049-t := sub_pos.mpr hu
      have h₃ : 0 < t-49 := sub_pos.mpr hl
      have h₁ : 0 < t := by linarith
      positivity
    linarith
  · apply Rat.isSquare_natCast_iff.mp
    obtain ⟨s, hsq⟩ := hs
    exact ⟨(t.den : ℚ)^2*s, by rw [hprod, hsq]; ring⟩

private theorem split_square_part (n : ℕ) (hn : n ≠ 0) :
    ∃ d k : ℕ, n=d*k^2 ∧ ∀ p, d.factorization p = n.factorization p % 2 := by
  let f := n.factorization.mapRange (fun z => z%2) (by decide)
  let g := n.factorization.mapRange (fun z => z/2) (by decide)
  have he : f+g+g = n.factorization := by
    ext p
    simp only [f, g, Finsupp.add_apply, Finsupp.mapRange_apply]
    omega
  have hf : f ≤ n.factorization := by
    intro p
    simpa [f] using Nat.mod_le (n.factorization p) 2
  refine ⟨f.prod (· ^ ·), g.prod (· ^ ·), ?_, ?_⟩
  · calc
      n = (f+g+g).prod (· ^ ·) := by rw [he, Nat.prod_factorization_pow_eq_self hn]
      _ = _ := by
        rw [Finsupp.prod_add_index' (by simp) Nat.pow_add, Finsupp.prod_add_index' (by simp) Nat.pow_add]
        simp only [pow_two, mul_assoc]
  · intro p
    rw [Nat.factorization_prod_pow_eq_self_of_le_factorization hf]; simp [f]

theorem lift_to_squareclass_covers {v : ℚ} (hl : -25<v) (hu : v<25)
    (hv : v ≠ 0) (hs : SixSquares v) :
    ∃ t y : ℚ, ∃ d k : Fin 4 → ℕ, 49<t ∧ t<5049 ∧
      y^2=t*(t+51)*(t+4851) ∧ quartic t=(2*y*v)^2 ∧
      (∀ i, integralFactor t.num t.den i=d i*(k i)^2) ∧
      (∀ p, parityMask t.num t.den p ∈ masks p) ∧
      (∀ p i, (d i).factorization p = if parityMask t.num t.den p i then 1 else 0) ∧
      (∀ p i, parityMask t.num t.den p i = true → p ∈ badPrimes) := by
  obtain ⟨t, y, htl, htu, hy, hv'⟩ := nonzero_lift_to_split_cover hl hu hv hs
  obtain ⟨hn, hf⟩ := clear_denominator htl htu ⟨2*y*v, by simpa [pow_two] using hv'⟩
  obtain ⟨hm, hp⟩ := integral_profile t.reduced hn hf
  choose d k hd hpar using fun i => split_square_part (integralFactor t.num t.den i) (hn i)
  exact ⟨t, y, d, k, htl, htu, hy, hv', hd, hm, fun p i => (hpar i p).trans (bitVal _ _ _ _).symm, hp⟩

#print axioms mask_counts
#print axioms integral_profile
#print axioms clear_denominator
#print axioms lift_to_squareclass_covers

end MagicSquares.Witness.SmoothEdge
