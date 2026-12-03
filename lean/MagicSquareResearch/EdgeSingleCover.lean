import MagicSquareResearch.EdgeSingleCoverQuartic

/-! The residual edge cover is supported on one fourth-power class for each cubic factor. -/

namespace MagicSquares.Witness.EdgeSieve

open SmoothEdge

private theorem nat_square_of_even_val {n : ℕ} (hn : n ≠ 0)
    (h : ∀ p : ℕ, p.Prime → padicValNat p n % 2 = 0) : IsSquare n := by
  obtain ⟨d,r,e,hd⟩ := Nat.sq_mul_squarefree n
  have d1 : d = 1 := by
    by_contra hne
    let p := d.minFac
    have hp : p.Prime := Nat.minFac_prime hne
    let : Fact p.Prime := ⟨hp⟩
    have hn' : ¬ padicValNat p d = 0 :=
      (dvd_iff_padicValNat_ne_zero (show d ≠ 0 from fun e₀ => not_squarefree_zero (e₀ ▸ hd))).mp
        (Nat.minFac_dvd d)
    have hdf := singleValNatSquarefree (p := p) hd
    rw [singleValNat] at hdf
    have hodd : padicValNat p d = 1 := by omega
    have nr : r ≠ 0 := by
      intro hr
      apply hn
      simp [← e, hr]
    have nd : d ≠ 0 := by
      intro hzero
      apply hn
      simp [← e,hzero]
    have hsum : padicValNat p n = 2*padicValNat p r+1 := by
      rw [← e, padicValNat.mul (pow_ne_zero _ nr) nd, padicValNat.pow, hodd]
    have hh := h p hp
    omega
  exact (isSquare_iff_exists_sq n).mpr ⟨r, by simpa [d1] using e.symm⟩

private theorem abs_square_of_even_val {x : ℚ} (hx : x ≠ 0)
    (h : ∀ p : ℕ, p.Prime → padicValRat p x % 2 = 0) : IsSquare |x| := by
  have num_ne : x.num.natAbs ≠ 0 := by
    have := Rat.num_ne_zero.mpr hx
    omega
  have even_vals (p : ℕ) (hp : p.Prime) :
      padicValNat p x.num.natAbs % 2 = 0 ∧ padicValNat p x.den % 2 = 0 := by
    let : Fact p.Prime := ⟨hp⟩
    have hv := h p hp
    change ((padicValNat p x.num.natAbs : ℤ)-(padicValNat p x.den : ℤ))%2=0 at hv
    by_cases hnum : p ∣ x.num.natAbs
    · have hden : ¬ p ∣ x.den := fun e => hp.not_dvd_one
        (x.reduced.gcd_eq_one ▸ Nat.dvd_gcd hnum e)
      rw [padicValNat.eq_zero_of_not_dvd hden] at hv ⊢
      omega
    · rw [padicValNat.eq_zero_of_not_dvd hnum] at hv ⊢
      omega
  obtain ⟨u,eu⟩ := (isSquare_iff_exists_sq _).mp
    (nat_square_of_even_val num_ne (fun p hp => (even_vals p hp).1))
  obtain ⟨w,ew⟩ := (isSquare_iff_exists_sq _).mp
    (nat_square_of_even_val x.den_ne_zero (fun p hp => (even_vals p hp).2))
  have eqn : (x.num.natAbs : ℚ) = (u : ℚ)^2 := by exact_mod_cast eu
  have eqd : (x.den : ℚ) = (w : ℚ)^2 := by exact_mod_cast ew
  have q : |x| = (x.num.natAbs : ℚ)/(x.den : ℚ) := by
    calc
      _ = |(x.num : ℚ)/(x.den : ℚ)| := congrArg abs (Rat.num_div_den x).symm
      _ = _ := by
        rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ (x.den : ℚ)),
          ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact (isSquare_iff_exists_sq _).mpr ⟨(u : ℚ)/w, by rw [q,eqn,eqd,div_pow]⟩

private theorem fourth_of_val {d x r : ℚ} (hd : d ≠ 0) (hx : x ≠ 0) (e : x = d*r^2)
    (h : ∀ p : ℕ, p.Prime → (padicValRat p x-padicValRat p d)%4=0) :
    ∃ z : ℚ, x = d*z^4 := by
  have rn : r ≠ 0 := by
    intro hz
    exact hx (by simp [e,hz])
  have v (p : ℕ) (hp : p.Prime) : padicValRat p r%2=0 := by
    let : Fact p.Prime := ⟨hp⟩
    have hv := h p hp
    rw [e, padicValRat.mul hd (pow_ne_zero _ rn), padicValRat.pow] at hv
    omega
  obtain ⟨z,hz⟩ := (isSquare_iff_exists_sq _).mp (abs_square_of_even_val rn v)
  refine ⟨z, ?_⟩
  calc
    _ = d*|r|^2 := by rw [sq_abs, ← e]
    _ = _ := by rw [hz]; ring

/-- On the single cover it suffices to retain the first recovered square
test to force the three split-cubic fourth-power classes. -/
theorem single_cover_fourth_powers {v t y : ℚ}
    (h : AffineCover upperCover (1309,85,385) v t y)
    (hs : IsSquare (50+2*(recovered t y).1)) :
    ∃ R S U : ℚ, t = 1309*R^4 ∧ t+51 = 85*S^4 ∧ t+4851 = 385*U^4 := by
  obtain ⟨hl,_,he,_,hf,r₀,r₁,r₂,e₀,e₁,e₂⟩ := h
  have ht : 0 < t := by linarith
  obtain ⟨q,hq⟩ := hf 2
  change t+99*1 = ((22 : ℕ) : ℚ)*q^2 at hq
  norm_num only [mul_one, Nat.cast_ofNat] at hq
  change t = 1309*r₀^2 at e₀
  change t+51 = 85*r₁^2 at e₁
  change t+4851 = 385*r₂^2 at e₂
  have hp (p : ℕ) (hp : p.Prime) := fourth_power_valuations ht he e₀ e₁ e₂ hq hs hp
  obtain ⟨R,hR⟩ := fourth_of_val (by norm_num) ht.ne' e₀ (fun p pp => (hp p pp).1)
  obtain ⟨S,hS⟩ := fourth_of_val (by norm_num) (by positivity) e₁ (fun p pp => (hp p pp).2.1)
  obtain ⟨U,hU⟩ := fourth_of_val (by norm_num) (by positivity) e₂ (fun p pp => (hp p pp).2.2)
  exact ⟨R,S,U,hR,hS,hU⟩

/-- Every six-square lift on the open edge interval gives a point of the
coupled diagonal quartics. The repeated-cell lift has R⁴ = 1. -/
theorem edge_coupled_quartics {v : ℚ} (hl : -25 < v) (hu : v < 25) (hs : SixSquares v) :
    ∃ R S U t y : ℚ, AffineCover upperCover (1309,85,385) v t y ∧
      t = 1309*R^4 ∧ 77*R^4+3 = 5*S^4 ∧ 17*R^4+63 = 5*U^4 ∧
      (R^4 = 1 ↔ v^2 = 576) := by
  obtain ⟨t,y,h,htest⟩ := (six_iff_single_cover hl hu).mp hs
  obtain ⟨R,S,U,eR,eS,eU⟩ := single_cover_fourth_powers h htest.1
  refine ⟨R,S,U,t,y,h,eR,?_,?_,?_⟩
  · linear_combination (eS-eR)/17
  · linear_combination (eU-eR)/77
  · rw [upper_collision_abscissa h, eR]
    constructor <;> intro he
    · rw [he]; ring
    · linarith

#print axioms single_cover_fourth_powers
#print axioms edge_coupled_quartics

end MagicSquares.Witness.EdgeSieve
