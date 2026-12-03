import MagicSquareResearch.SeedOrbitPrimePowers

/-! At an odd prime dividing a slope leg exactly once, a center residue of
zero cannot survive the two tests modulo the prime square. -/
namespace MagicSquareCoupledAbscissa.SeedOrbit

private def reduce (p : ℕ) : ZMod (p^2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide : 2≠0)) (ZMod p)

private theorem vanishing_square {p : ℕ} (hp : p.Prime) {w : ZMod (p^2)}
    (hs : IsSquare w) (hz : reduce p w=0) : w=0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨u,rfl⟩ := hs
  rw [map_mul,mul_self_eq_zero] at hz
  have H := congrArg (reduce p) (ZMod.natCast_zmod_val u)
  rw [map_natCast,hz] at H
  have dvd := (ZMod.natCast_eq_zero_iff u.val p).mp H
  have powdvd := pow_dvd_pow_of_dvd dvd 2
  have K := (ZMod.natCast_eq_zero_iff (u.val^2) (p^2)).mpr powdvd
  rw [Nat.cast_pow,ZMod.natCast_zmod_val] at K
  exact (pow_two u).symm.trans K

theorem regular_center_residue {p : ℕ} (hp : p.Prime) (odd : Odd p)
    {n j : ZMod (p^2)} (j2 : j^2=0) (jn : j≠0)
    (hc : IsSquare (2*(1+n^2))) (he : IsSquare (2*(1+n^2)+8*j*n^2)) :
    IsSquare (2*(1+(reduce p n)^2)) ∧ 2*(1+(reduce p n)^2)≠0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have image : reduce p (2*(1+n^2))=2*(1+(reduce p n)^2) := by simp only [map_mul,map_ofNat,map_add,map_one,map_pow]
  refine ⟨image ▸ hc.map (reduce p),?_⟩
  intro H
  have h0 := vanishing_square hp hc (image.trans H)
  have jr : reduce p j=0 := by
    have e := congrArg (reduce p) j2
    simpa only [map_pow,map_zero,pow_eq_zero_iff (by decide : 2≠0)] using e
  have h1 := vanishing_square hp he (by simp [image,H,jr])
  rw [h0,zero_add] at h1
  have an : (8:ZMod (p^2))*j=0 := by linear_combination 4*j*h0-h1
  have hu : IsUnit (2 : ZMod (p^2)) := by
    exact (ZMod.isUnit_iff_coprime 2 (p^2)).mpr ((Nat.coprime_two_left.mpr odd).pow_right 2)
  have hu8 : IsUnit (8 : ZMod (p^2)) := by convert hu.pow 3 using 1; norm_num
  exact jn (hu8.mul_left_cancel (by simpa using an))

private theorem square_of_regular_reduction {p : ℕ} (hp : p.Prime) (odd : Odd p)
    {w : ZMod (p^2)} (sq : IsSquare (reduce p w)) (nz : reduce p w ≠ 0) : IsSquare w := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp sq
  have rn : r ≠ 0 := by intro H; exact nz (by simp [hr,H])
  let s : ZMod (p^2) := r.val
  have sr : reduce p s = r := by simp [s]
  have rc : Nat.Coprime r.val p := by
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro D
    exact rn (by simpa using (ZMod.natCast_eq_zero_iff r.val p).mpr D)
  have su : IsUnit s := (ZMod.isUnit_iff_coprime r.val (p^2)).mpr (rc.pow_right 2)
  have two : IsUnit (2 : ZMod (p^2)) :=
    (ZMod.isUnit_iff_coprime 2 (p^2)).mpr ((Nat.coprime_two_left.mpr odd).pow_right 2)
  obtain ⟨U,hu⟩ := two.mul su
  let e := w-s^2
  have ez : reduce p e = 0 := by simp [e,sr,hr]
  have e2 : e^2=0 := vanishing_square hp (IsSquare.sq e) (by simp [ez])
  let v : ZMod (p^2) := ↑U⁻¹
  have inverse : (2*s)*v=1 := by rw [←hu]; exact U.mul_inv
  refine (isSquare_iff_exists_sq _).mpr ⟨s+e*v,?_⟩
  calc w = s^2+e := by simp [e]
       _ = (s+e*v)^2 := by linear_combination -e*inverse-v^2*e2

/-- At p exactly dividing the slope leg, the center residue alone decides all
three normalized square tests modulo p². -/
theorem leg_tests_iff {p : ℕ} (hp : p.Prime) (odd : Odd p)
    (n j : ZMod (p^2)) (j2 : j^2=0) (nz : j≠0) :
    (∀ k : ZMod (p^2), IsSquare (2*(1+n^2)+k*8*j*n^2)) ↔
      IsSquare (2*(1+(reduce p n)^2)) ∧ 2*(1+(reduce p n)^2)≠0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  constructor
  · intro test
    exact regular_center_residue hp odd j2 nz (by simpa using test 0) (by simpa using test 1)
  · rintro ⟨sq,hn⟩ k
    have jr : reduce p j=0 := by
      have h := congrArg (reduce p) j2
      simpa only [map_pow,map_zero,pow_eq_zero_iff (by decide : 2≠0)] using h
    apply square_of_regular_reduction hp odd
    · simpa [jr,map_ofNat] using sq
    · simpa [jr,map_ofNat] using hn

/-- Index classes with n²=1 pass every one of the normalized local forms. -/
theorem seed_residue_survives {m : ℕ} {n j : ZMod m}
    (hn : n^2=1) (hj : j^2=0) (k : ZMod m) :
    IsSquare (2*(1+n^2)+k*8*j*n^2) := by
  refine (isSquare_iff_exists_sq _).mpr ⟨2+2*k*j,?_⟩
  rw [hn]
  linear_combination -4*k^2*hj

#print axioms regular_center_residue
#print axioms leg_tests_iff
#print axioms seed_residue_survives
end MagicSquareCoupledAbscissa.SeedOrbit
