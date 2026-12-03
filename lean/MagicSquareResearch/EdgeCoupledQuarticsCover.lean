import MagicSquareResearch.EdgeCoupledQuartics
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! The exact edge factors reinforce the quartic conditions at denominator primes. -/

namespace MagicSquares.Witness.EdgeSieve

open SmoothEdge

local notation "ord₂" => padicValRat 2

private theorem pole_square_factors {v t y R : ℚ}
    (h : AffineCover upperCover (1309,85,385) v t y) (e : t=1309*R^4)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ R.den) :
    IsSquare (-(1309*935 : ZMod p)) ∧
      IsSquare (1309*238 : ZMod p) ∧ IsSquare (1309*35 : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  let D : ℤ := R.den
  let m : ℤ := 1309*R.num^4
  have d0 : (R.den : ℚ) ≠ 0 := by exact_mod_cast R.den_ne_zero
  have he : t*(D : ℚ)^4 = (m : ℚ) := by
    rw [e, ← R.num_div_den]
    push_cast [D,m]
    field_simp [d0]
  have dz : (D : ZMod p) = 0 := by
    dsimp [D]
    rw [Int.cast_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have az : (R.num : ZMod p) ≠ 0 := by
    intro hz
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd R.num p).mp hz
    have hh' : p ∣ R.num.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hh
    exact hp.not_dvd_one (R.reduced.gcd_eq_one ▸ Nat.dvd_gcd hh' hd)
  have cast_square {a : ℤ} (ha : IsSquare a) : IsSquare (a : ZMod p) :=
    ha.map (Int.castRingHom (ZMod p))
  have lift_square {f c : ℤ} {q : ℚ} (hq : (f : ℚ) = (c : ℚ)*q^2*(D : ℚ)^4) :
      IsSquare (c*f) := by
    apply Rat.isSquare_intCast_iff.mp
    apply (isSquare_iff_exists_sq _).mpr
    refine ⟨(c : ℚ)*q*(D : ℚ)^2, ?_⟩
    push_cast
    rw [hq]
    ring
  obtain ⟨_,_,_,_,hf,_⟩ := h
  obtain ⟨q0,h0⟩ := hf 0
  obtain ⟨q1,h1⟩ := hf 1
  obtain ⟨q3,h3⟩ := hf 3
  change 5049*1-t = ((935 : ℕ) : ℚ)*q0^2 at h0
  change t+2499*1 = ((238 : ℕ) : ℚ)*q1^2 at h1
  change t-49*1 = ((35 : ℕ) : ℚ)*q3^2 at h3
  norm_num only [mul_one,Nat.cast_ofNat] at h0 h1 h3
  have s0 : IsSquare (935*(5049*D^4-m)) := lift_square (q := q0) (by
    push_cast
    linear_combination (D : ℚ)^4*h0+he)
  have s1 : IsSquare (238*(m+2499*D^4)) := lift_square (q := q1) (by
    push_cast
    linear_combination (D : ℚ)^4*h1-he)
  have s3 : IsSquare (35*(m-49*D^4)) := lift_square (q := q3) (by
    push_cast
    linear_combination (D : ℚ)^4*h3-he)
  have sm0 := cast_square s0
  have sm1 := cast_square s1
  have sm3 := cast_square s3
  have hscale {x : ZMod p} (hs : IsSquare (x*(R.num : ZMod p)^4)) : IsSquare x := by
    have h4 : IsSquare ((R.num : ZMod p)^4) :=
      (isSquare_iff_exists_sq _).mpr ⟨(R.num : ZMod p)^2, by ring⟩
    have hq := hs.div h4
    rwa [mul_div_cancel_right₀ _ (pow_ne_zero _ az)] at hq
  refine ⟨hscale ?_, hscale ?_, hscale ?_⟩
  · have eq : ((935*(5049*D^4-m) : ℤ) : ZMod p) = -(1309*935)*(R.num : ZMod p)^4 := by
      push_cast [m]
      rw [dz]
      ring
    rwa [← eq]
  · have eq : ((238*(m+2499*D^4) : ℤ) : ZMod p) = (1309*238)*(R.num : ZMod p)^4 := by
      push_cast [m]
      rw [dz]
      ring
    rwa [← eq]
  · have eq : ((35*(m-49*D^4) : ℤ) : ZMod p) = (1309*35)*(R.num : ZMod p)^4 := by
      push_cast [m]
      rw [dz]
      ring
    rwa [← eq]

private theorem pole_not_two {v t y R : ℚ}
    (h : AffineCover upperCover (1309,85,385) v t y) (e : t=1309*R^4)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ R.den) : p ≠ 2 := by
  intro ep
  subst p
  let : Fact (Nat.Prime 2) := ⟨hp⟩
  have hpv : 0 < padicValNat 2 R.den := Nat.pos_of_ne_zero
    ((dvd_iff_padicValNat_ne_zero R.den_ne_zero).mp hd)
  rw [coupled_den_of_valuation] at hpv
  have hR : ord₂ R < 0 := by omega
  have hR0 : R ≠ 0 := by intro hz; simp [hz] at hR
  have vt : ord₂ t = 4*ord₂ R := by
    rw [e,padicValRat.mul (by norm_num) (pow_ne_zero _ hR0),padicValRat.pow]
    have h : ord₂ 1309 = 0 := by decide +kernel
    rw [h,zero_add]
    norm_num
  have ht0 : t ≠ 0 := by
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hR0)
  have hx : ord₂ (t+99) = ord₂ t := (singleValAdd (p := 2) ht0 (by norm_num)
    (by have h : ord₂ 99 = 0 := by decide +kernel
        rw [h,vt]
        omega)).2
  obtain ⟨q,hq⟩ := h.2.2.2.2.1 2
  change t+99*1 = ((22 : ℕ) : ℚ)*q^2 at hq
  norm_num only [mul_one,Nat.cast_ofNat] at hq
  have q0 : q ≠ 0 := by
    intro hz
    have hl := h.1
    simp [hz] at hq
    linarith
  have hqv := congrArg (padicValRat 2) hq
  rw [padicValRat.mul (by norm_num) (pow_ne_zero _ q0),padicValRat.pow,hx,vt] at hqv
  have h22 : ord₂ 22 = 1 := by decide +kernel
  rw [h22] at hqv
  omega

/-- At each denominator prime of an exact edge lift, the two nonzero
quartic residues occur at a prime congruent to 1 modulo 8. -/
theorem exact_edge_denominator_prime {v t y R S U : ℚ}
    (h : AffineCover upperCover (1309,85,385) v t y) (e : t=1309*R^4)
    (q : CoupledQuartics R S U) {p : ℕ} (hp : p.Prime) (hd : p ∣ R.den) :
    p%8=1 ∧ ∃ B C : ZMod p, B ≠ 0 ∧ C ≠ 0 ∧
      (77 : ZMod p) = 5*B^4 ∧ (17 : ZMod p) = 5*C^4 := by
  let : Fact p.Prime := ⟨hp⟩
  have hbad := coupled_denominator_prime q hp hd
  have hn {a : ℕ} (h : a ∣ 6545) : (a : ZMod p) ≠ 0 := by
    intro hz
    exact hbad ((ZMod.natCast_eq_zero_iff a p).mp hz |>.trans h)
  let F := ZMod p
  have sqfactor {a b : F} (hb : b ≠ 0) (hs : IsSquare b) (h : IsSquare (a*b)) :
      IsSquare a := by
    have hq := h.div hs
    rwa [mul_div_cancel_right₀ _ hb] at hq
  have sqpow (a : F) : IsSquare (a^2) := (isSquare_iff_exists_sq _).mpr ⟨a,rfl⟩
  obtain ⟨B,C,hB,hC,eB,eC⟩ := coupled_denominator_fourth_residues q hp hd
  obtain ⟨f0, f1, f3⟩ := pole_square_factors h e hp hd
  have s77 : IsSquare (5*77 : F) := by
    rw [eB]
    exact (isSquare_iff_exists_sq _).mpr ⟨5*B^2,by ring⟩
  have s17 : IsSquare (5*17 : F) := by
    rw [eC]
    exact (isSquare_iff_exists_sq _).mpr ⟨5*C^2,by ring⟩
  have h7 : (7 : F) ≠ 0 := by exact hn (by decide : (7 : ℕ) ∣ 6545)
  have h17 : (17 : F) ≠ 0 := by exact hn (by decide : (17 : ℕ) ∣ 6545)
  have h5 : (5 : F) ≠ 0 := by exact hn (by decide : (5 : ℕ) ∣ 6545)
  have h11 : (11 : F) ≠ 0 := by exact hn (by decide : (11 : ℕ) ∣ 6545)
  have s11 : IsSquare (11 : F) := by
    apply sqfactor (mul_ne_zero (pow_ne_zero _ h7) (mul_ne_zero h5 h17)) ((sqpow 7).mul s17)
    convert f3 using 1
    norm_num
  have s2 : IsSquare (2 : F) := by
    apply sqfactor (mul_ne_zero (pow_ne_zero _ (mul_ne_zero h7 h17)) h11)
      ((sqpow (7*17)).mul s11)
    convert f1 using 1
    norm_num
  have s35 : IsSquare (5*7 : F) := by
    apply sqfactor h11 s11
    convert s77 using 1
    norm_num
  have sn1 : IsSquare (-1 : F) := by
    apply sqfactor (mul_ne_zero (pow_ne_zero _ (mul_ne_zero h11 h17)) (mul_ne_zero h5 h7))
      ((sqpow (11*17)).mul s35)
    convert f0 using 1
    norm_num
  have hm4 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp sn1
  have hm8 := (ZMod.exists_sq_eq_two_iff (pole_not_two h e hp hd)).mp s2
  exact ⟨by omega,B,C,hB,hC,eB,eC⟩

/-- Every coupled quartic point from the noncolliding edge has a nontrivial
denominator, with the restrictions of `exact_edge_denominator_prime`. -/
theorem noncollision_on_quartics {v t y R : ℚ}
    (h : AffineCover upperCover (1309,85,385) v t y) (e : t=1309*R^4)
    (hne : v^2 ≠ 576) : 1 < R.den := by
  by_contra! hu
  have hd : R.den = 1 := by have := R.den_pos; omega
  have hR : R = (R.num : ℚ) := by simpa [hd] using R.num_div_den.symm
  have ht : 49 < t := h.1
  have ht' : t < 5049 := h.2.1
  have rp : 0 < R^4 := by linarith
  have ru : R^4 < (2:ℚ)^4 := by norm_num; linarith
  have hi {x : ℚ} (hx : x^4 = R^4) : x < 2 := by
    by_contra! hx2
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 2) hx2 4
    linarith
  have lr := hi (x := -R) (by ring)
  have ur := hi (x := R) rfl
  have lower : -2 < R.num := by exact_mod_cast (show (-2 : ℚ) < (R.num : ℚ) by rw [← hR]; linarith)
  have upper : R.num < 2 := by exact_mod_cast (show (R.num : ℚ) < 2 by rwa [← hR])
  have he : R.num = -1 ∨ R.num = 0 ∨ R.num = 1 := by omega
  apply hne
  apply (upper_collision_abscissa h).mpr
  rcases he with hz | hz | hz
  · rw [e,hR,hz]; norm_num
  · rw [hR,hz] at rp
    norm_num at rp
  · rw [e,hR,hz]; norm_num

/-- Every noncolliding six-square lift yields a coupled quartic point with
a common denominator greater than one and the two fourth residues at
all its prime divisors. -/
theorem noncollision_quartic_denominator {v : ℚ} (hl : -25 < v) (hu : v < 25)
    (hs : SixSquares v) (hne : v^2 ≠ 576) :
    ∃ R S U : ℚ, CoupledQuartics R S U ∧ R^4 ≠ 1 ∧
      R.den = S.den ∧ R.den = U.den ∧ 1 < R.den ∧
      ∀ p : ℕ, p.Prime → p ∣ R.den → p%8=1 ∧
        ∃ B C : ZMod p, B ≠ 0 ∧ C ≠ 0 ∧ (77 : ZMod p)=5*B^4 ∧ (17 : ZMod p)=5*C^4 := by
  obtain ⟨R,S,U,t,y,h,et,e₁,e₂,ec⟩ := edge_coupled_quartics hl hu hs
  have q : CoupledQuartics R S U := ⟨e₁,e₂⟩
  have hd := coupled_common_denominator q
  exact ⟨R,S,U,q,fun h => hne (ec.mp h),hd.1,hd.2,noncollision_on_quartics h et hne,
    fun _ hp hd => exact_edge_denominator_prime h et q hp hd⟩

/-- The denominator restrictions have a nonempty residue class of
primes, even with the four additional square tests. -/
theorem denominator_residue_control :
    Nat.Prime 1409 ∧ 1409 % 8 = 1 ∧
    (77 : ZMod 1409) = 5*55^4 ∧ (17 : ZMod 1409) = 5*43^4 ∧
    (5 : ZMod 1409) = 249^2 ∧ (7 : ZMod 1409) = 362^2 ∧
    (11 : ZMod 1409) = 84^2 ∧ (17 : ZMod 1409) = 342^2 := by decide +kernel

#print axioms denominator_residue_control
#print axioms noncollision_quartic_denominator
#print axioms exact_edge_denominator_prime
#print axioms noncollision_on_quartics

end MagicSquares.Witness.EdgeSieve
