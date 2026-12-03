import MagicSquareResearch.EdgeGenusTwoReduction
import MagicSquareResearch.EdgeCoupledQuarticsCover

/-! The exact edge conditions confine the (R,1) quotient to two disks at 19. -/

namespace MagicSquares.Witness.EdgeSieve.EdgeGenusTwo

private theorem residue_disk_test :
    ∀ r s u : ZMod 19,
      77*r^4+3=5*s^4 → 17*r^4+63=5*u^4 →
      squareResidue (935*(5049-1309*r^4)) = true → r^2=1 := by
  decide +kernel

/-- On the quotient with X=R² all admissible edge lifts reduce to X=1
at the good prime 19. The ordinate therefore reduces to ±80. -/
theorem exact_edge_r_disk {v t y R S U : ℚ}
    (h : AffineCover upperCover (1309,85,385) v t y) (ht : t=1309*R^4)
    (q : CoupledQuartics R S U) :
    ¬19 ∣ R.den ∧ (R.num : ZMod 19)^2 = (R.den : ZMod 19)^2 := by
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  have hn : ¬19 ∣ R.den := by
    intro hd
    exact (by decide : ¬19%8=1) (exact_edge_denominator_prime h ht q (by decide) hd).1
  refine ⟨hn, ?_⟩
  let d : ZMod 19 := R.den
  have hd : d ≠ 0 := fun h => hn ((ZMod.natCast_eq_zero_iff R.den 19).mp h)
  let r : ZMod 19 := (R.num : ZMod 19)/d
  let s : ZMod 19 := (S.num : ZMod 19)/d
  let u : ZMod 19 := (U.num : ZMod 19)/d
  obtain ⟨e₁,e₂⟩ := coupled_integral_equations q
  have h₁ : 77*r^4+3=5*s^4 := by
    have e : (77 : ZMod 19)*(R.num : ZMod 19)^4+3*d^4=5*(S.num : ZMod 19)^4 := by
      simpa [d] using congrArg (fun z : ℤ => (z : ZMod 19)) e₁
    dsimp [r,s]
    field_simp [hd]
    linear_combination e
  have h₂ : 17*r^4+63=5*u^4 := by
    have e : (17 : ZMod 19)*(R.num : ZMod 19)^4+63*d^4=5*(U.num : ZMod 19)^4 := by
      simpa [d] using congrArg (fun z : ℤ => (z : ZMod 19)) e₂
    dsimp [r,u]
    field_simp [hd]
    linear_combination e
  obtain ⟨k,hk⟩ := h.2.2.2.2.1 0
  change 5049*1-t = ((935 : ℕ) : ℚ)*k^2 at hk
  norm_num only [mul_one,Nat.cast_ofNat] at hk
  let D : ℤ := R.den
  let m : ℤ := 1309*R.num^4
  have he : t*(D : ℚ)^4 = (m : ℚ) := by
    rw [ht, ←R.num_div_den]
    push_cast [D,m]
    field_simp [show (R.den : ℚ) ≠ 0 by exact_mod_cast R.den_ne_zero]
  have hs : IsSquare (935*(5049*D^4-m)) := by
    apply Rat.isSquare_intCast_iff.mp
    apply (isSquare_iff_exists_sq _).mpr
    refine ⟨935*k*(D : ℚ)^2, ?_⟩
    push_cast
    linear_combination 935*(D : ℚ)^4*hk + 935*he
  have he' : ((935*(5049*D^4-m) : ℤ) : ZMod 19) =
      935*(5049*d^4-1309*(R.num : ZMod 19)^4) := by
    push_cast [D,m,d]
    ring
  have hres : IsSquare ((935*(5049*D^4-m) : ℤ) : ZMod 19) :=
    hs.map (Int.castRingHom (ZMod 19))
  rw [he'] at hres
  have hpow : IsSquare (d^4) := (isSquare_iff_exists_sq _).mpr ⟨d^2,by ring⟩
  have hx : IsSquare (935*(5049-1309*r^4)) := by
    have eq : 935*(5049*d^4-1309*(R.num : ZMod 19)^4)/d^4 = 935*(5049-1309*r^4) := by
      dsimp [r]
      field_simp [hd]
    rw [←eq]
    exact hres.div hpow
  have hh := residue_disk_test r s u h₁ h₂ ((square_masks.2.1 _).mpr hx)
  dsimp [r] at hh
  rw [div_pow] at hh
  simpa only [one_mul,d] using (div_eq_iff (pow_ne_zero _ hd)).mp hh

/-- An arithmetic statement of the remaining disk-uniqueness input.
It quantifies only over the two disks at the one good prime. -/
def NineteenDiskUniqueness : Prop :=
  ∀ R Y : ℚ, ¬19 ∣ R.den → (R.num : ZMod 19)^2 = (R.den : ZMod 19)^2 →
    Y^2 = quintic (models 2) (R^2) → R^2 = 1

theorem edge_collision_of_nineteen (b : NineteenDiskUniqueness)
    {v : ℚ} (hl : -25 < v) (hu : v < 25) (hs : SmoothEdge.SixSquares v) : v^2 = 576 := by
  obtain ⟨R,S,U,t,y,h,ht,e1,e2,hc⟩ := edge_coupled_quartics hl hu hs
  have hq : CoupledQuartics R S U := ⟨e1,e2⟩
  obtain ⟨hd,hx⟩ := exact_edge_r_disk h ht hq
  have he := (maps_to_genus_two hq 2).1
  let Y := quotientY (models 2) (roots R S U)
  have ex : quotientX (models 2) (roots R S U) = R^2 := by
    change (R / 1)^2=R^2
    rw [div_one]
  rw [ex] at he
  have hR := b R Y hd hx he
  exact hc.mp (by rw [show R^4=(R^2)^2 by ring,hR,one_pow])

/-- The integral monic model used for the Richelot rank premise. -/
theorem monic_model03 {X Y : ℚ} (h : Y^2 = quintic (models 2) X) :
    (1309^2*Y)^2 = (1309*X)*((1309*X)^2+66759)*((1309*X)^2+6349959) := by
  change Y^2 = ((1 : ℤ) : ℚ)*X*(((77 : ℤ) : ℚ)*X^2+((3 : ℤ) : ℚ))*
    (((17 : ℤ) : ℚ)*X^2+((63 : ℤ) : ℚ)) at h
  norm_num only [Int.cast_ofNat,Int.cast_one,one_mul] at h
  linear_combination 1309^4*h

theorem richelot_bad_prime_support {p : ℕ} (hp : p.Prime)
    (h : p ∣ 2*66759*6349959*(6349959-66759)) : p ∣ 39270 := by
  exact hp.dvd_of_dvd_pow (h.trans
    (by decide : (2*66759*6349959*(6349959-66759) : ℕ) ∣ 39270^7))

#print axioms monic_model03
#print axioms richelot_bad_prime_support
#print axioms exact_edge_r_disk
#print axioms edge_collision_of_nineteen

end MagicSquares.Witness.EdgeSieve.EdgeGenusTwo
