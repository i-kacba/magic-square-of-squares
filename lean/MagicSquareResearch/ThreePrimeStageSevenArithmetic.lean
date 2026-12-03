import MagicSquareResearch.ThreePrimeBinaryComparison
import MagicSquareResearch.EFEExceptionalBounds

/-! A short skew norm gap for the three stage-seven layouts. -/
namespace ThreePrimeResidual.StageSeven

private theorem odd_square_eight {n : ℤ} (h : Odd n) : n^2%8=1 := by
  obtain ⟨k,K⟩ := h
  have E : n^2=8*(k*(k+1)/2)+1 := by
    obtain ⟨x,hx⟩ := Int.even_mul_succ_self k
    rw [K]
    have q : k*(k+1)/2=x := by omega
    rw [q]
    nlinarith
  omega

private theorem mod_nine :
    ∀ b x t : ZMod 9, b * 3 ≠ 0 → b^2 * t = x^2 →
      t = 0 ∨ t = 1 ∨ t = 4 ∨ t = 7 := by decide +kernel

private theorem residues_nine {b x y t : ℤ} (b3 : ¬ (3:ℤ) ∣ b)
    (h : x^2+9*y^2=b^2*t) : t%9=0 ∨ t%9=1 ∨ t%9=4 ∨ t%9=7 := by
  have u : IsUnit (b : ZMod 9) := intUnit (s:=3) Nat.prime_three b3
  have nz : (b : ZMod 9) * 3 ≠ 0 := by
    intro hz
    exact (by decide : (3:ZMod 9)≠0) (u.mul_right_inj.mp (by simpa using hz))
  have H := congrArg (fun z : ℤ => (z:ZMod 9)) h
  push_cast at H
  have z9 : (9:ZMod 9)=0 := by decide
  rw [z9,zero_mul,add_zero] at H
  have res := mod_nine _ _ _ nz H.symm
  have transfer (n : ℤ) (e : (t:ZMod 9)=(n:ZMod 9)) : t%9=n%9 := by
    have H' : ((t-n:ℤ):ZMod 9)=0 := by rw [Int.cast_sub,e,sub_self]
    have D := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp H'
    omega
  rcases res with h0|h1|h4|h7
  · exact Or.inl (by simpa using transfer 0 (by simpa using h0))
  · exact Or.inr (Or.inl (by simpa using transfer 1 (by simpa using h1)))
  · exact Or.inr (Or.inr (Or.inl (by simpa using transfer 4 (by simpa using h4))))
  · exact Or.inr (Or.inr (Or.inr (by simpa using transfer 7 (by simpa using h7))))

/-- Under the geometric height cap, the skew-norm quotient must be one of
the squares 1, 9, 25, or 49. The simultaneous-square obstruction applies
only after exhibiting this square and proving both legs nonzero. -/
theorem no_small_skew_norm {b s x y : ℤ}
    (bp : 0<b) (bo : Odd b) (b3 : ¬ (3:ℤ) ∣ b) (so : Odd s)
    (xn : x≠0) (yn : y≠0) (circle : x^2+y^2=s^2)
    (divides : b^2 ∣ x^2+9*y^2) (height : s^2≤6*b^2) : False := by
  obtain ⟨t,ht⟩ := divides
  have b2 : 0<b^2 := sq_pos_of_pos bp
  have tp : 0<t := by
    by_contra! h
    have H := mul_nonpos_of_nonneg_of_nonpos b2.le h
    nlinarith only [H,ht,sq_pos_of_ne_zero xn,sq_nonneg y]
  have lt54 : t<54 := by
    by_contra! h
    have H := mul_le_mul_of_nonneg_left h b2.le
    nlinarith only [H,ht,height,circle,sq_pos_of_ne_zero xn]
  have r8 : t%8=1 := by
    have eq : x^2+9*y^2=s^2+8*y^2 := by linarith only [circle]
    have H := congrArg (·%8) (eq.symm.trans ht)
    simpa [Int.add_emod,Int.mul_emod,odd_square_eight bo,odd_square_eight so] using H.symm
  have r9 := residues_nine b3 ht
  have values : t=1 ∨ t=9 ∨ t=25 ∨ t=49 := by omega
  have square : ∃ k : ℤ, t=k^2 := by
    rcases values with h|h|h|h
    · exact ⟨1,by simpa using h⟩
    · exact ⟨3,by simpa using h⟩
    · exact ⟨5,by simpa using h⟩
    · exact ⟨7,by simpa using h⟩
  obtain ⟨k,hk⟩ := square
  apply Physical.Binary.simultaneous (x:=(x:ℚ)) (y:=(y:ℚ)) (a:=(s:ℚ)) (b:=((b*k:ℤ):ℚ))
  · exact_mod_cast xn
  · exact_mod_cast yn
  · exact_mod_cast circle
  · exact_mod_cast (show x^2+9*y^2=(b*k)^2 by rw [ht,hk,mul_pow])

theorem no_small_skew_component {p : ℕ} (hp : p.Prime) (p5 : 5≤p) (po : p%2=1)
    (f : G →+* ZMod (p^2)) {z : G} {s : ℤ} (so : Odd s)
    (zn : normZ z=s^2) (axes : z.re≠0 ∧ z.im≠0)
    (skew : PM (f (star z)) (2*f z)) (height : s^2≤6*(p:ℤ)^2) : False := by
  have bp : (0:ℤ)<p := by exact_mod_cast hp.pos
  have bo : Odd (p:ℤ) := by exact_mod_cast Nat.odd_iff.mpr po
  have b3 : ¬(3:ℤ)∣(p:ℤ) := by
    intro h
    have H : 3∣p := by exact_mod_cast h
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp H
    omega
  change z.re^2+z.im^2=s^2 at zn
  rcases skew with eq|eq
  · have zz : f (2*z-star z)=0 := by rw [map_sub,map_mul,map_ofNat,eq,sub_self]
    have div := EFEExceptional.norm_div f zz
    have N : normZ (2*z-star z)=z.re^2+9*z.im^2 := by
      simp [normZ,Zsqrtd.re_sub,Zsqrtd.im_sub,Zsqrtd.re_mul,Zsqrtd.im_mul]
      ring
    rw [N,Nat.cast_pow] at div
    exact no_small_skew_norm bp bo b3 so axes.1 axes.2 zn div height
  · have zz : f (2*z+star z)=0 := by rw [map_add,map_mul,map_ofNat,eq,add_neg_cancel]
    have div := EFEExceptional.norm_div f zz
    have N : normZ (2*z+star z)=z.im^2+9*z.re^2 := by
      simp [normZ,Zsqrtd.re_add,Zsqrtd.im_add,Zsqrtd.re_mul,Zsqrtd.im_mul]
      ring
    rw [N,Nat.cast_pow] at div
    exact no_small_skew_norm bp bo b3 so axes.2 axes.1 (by linarith only [zn]) div height

#print axioms no_small_skew_norm
#print axioms no_small_skew_component
end ThreePrimeResidual.StageSeven

