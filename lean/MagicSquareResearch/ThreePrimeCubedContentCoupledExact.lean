import MagicSquareResearch.ThreePrimeCubedContentCoupledSigns
import MagicSquareResearch.ThreePrimeCubedContentNormalize

/-! The two integral equations exclude a shared edge with cubed marker on
the other edge. The lower-prime squares alone lose the norm identity. -/
namespace ThreePrimeResidual.CubedContent.Coupled
open MagicSquareCenter StageTwo Physical FullPrime ContentCensus
open Physical.Binary.ThreeBlock

private theorem shared_edge_arithmetic {p : ℕ} (hp : p.Prime) (p5 : (5:ℤ)≤p)
    {n x y a b : ℤ} (no : Odd n) (pn : ¬(p:ℤ)∣n) (py : ¬(p:ℤ)∣y)
    (yn : y≠0) (X : x^2+y^2=(p:ℤ)^12) (A : a^2+b^2=n^2)
    (E : PM (n*y) (2*a*y) ∨ (PM (n*y) (2*b*x) ∧ (p:ℤ)^4∣2*a*y)) : False := by
  rcases E with h|⟨h,ad⟩
  · obtain ⟨k,hk⟩ := no
    apply yn
    rcases h with h|h
    · have eq : (n-2*a)*y=0 := by linear_combination h
      exact (mul_eq_zero.mp eq).resolve_left (by omega)
    · have eq : (n+2*a)*y=0 := by linear_combination h
      exact (mul_eq_zero.mp eq).resolve_left (by omega)
  · have pr : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
    have p2 : ¬(p:ℤ)∣2 := fun hd => by have := Int.le_of_dvd (by decide : (0:ℤ)<2) hd; omega
    have ha : (p:ℤ)∣a :=
      (pr.dvd_mul.mp ((pr.dvd_mul.mp ((dvd_pow_self _ (by decide : 4≠0)).trans ad)).resolve_right py)).resolve_left p2
    have hb : ¬(p:ℤ)∣b := by
      intro hd
      have nn : (p:ℤ)∣n^2 := by
        rw [←A]
        exact dvd_add (ha.trans (dvd_pow_self _ (by decide : 2≠0)))
          (hd.trans (dvd_pow_self _ (by decide : 2≠0)))
      exact pn (pr.dvd_of_dvd_pow nn)
    have zunit := intUnit hp (fun hd : (p:ℤ)∣b*y => (pr.dvd_mul.mp hd).elim hb py)
    have S : (n*y)^2=(2*b*x)^2 := by rcases h with h|h <;> rw [h] <;> ring
    obtain ⟨c,hc⟩ := ha
    have dv : (p:ℤ)^2 ∣ 5*(b*y)^2 := by
      refine ⟨4*b^2*(p:ℤ)^10-c^2*y^2,?_⟩
      linear_combination S + 4*b^2*X + y^2*A - y^2*(a+p*c)*hc
    have dz : ((5*(b*y)^2:ℤ):ZMod (p^2))=0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (by simpa only [Nat.cast_pow] using dv)
    have j : ((5:ℤ):ZMod (p^2))=0 := (zunit.pow 2).mul_left_inj.mp (by simpa using dz)
    have bad : (↑(p^2):ℤ)∣5 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp j
    rw [Nat.cast_pow] at bad
    nlinarith only [Int.le_of_dvd (by decide : (0:ℤ)<5) bad,p5,sq_nonneg ((p:ℤ)-5)]

/-- Use the sum to force the cubed-prime factor and the difference for the
shared simple-prime edge. The squared norm equations then force p² ∣ 5. -/
theorem excluded_shared_0020_0201_0221 (D : PrimeWords)
    (L : HasLayout D (profile 20 201 221)) : False := by
  let I := profile 20 201 221
  let U := D.a^6
  let B := D.b^2*D.c^2
  let n : ℤ := (D.q:ℤ)^2*D.r^2
  let x := (U^2).re
  let y := (U^2).im
  let a := (B^2).re
  let b := (B^2).im
  have E₀ : words D I 0 = star (B*U) := by
    change block D.a 6 0*block D.b 2 0*block D.c 2 0=_
    simp only [U,B,block,pow_zero,one_mul,Nat.sub_zero,star_mul,star_pow]
    ac_rfl
  have E₁ : words D I 1 = B*star U := by
    change block D.a 6 0*block D.b 2 2*block D.c 2 2=_
    simp only [U,B,block,pow_zero,one_mul,mul_one,Nat.sub_zero,Nat.sub_self,star_pow]
    ac_rfl
  have rational (z : G) (s : ℕ) (H : normZ z=s) : z*star z=(s:G) := by
    rw [←Int.cast_natCast,←H,normZ_eq,Zsqrtd.norm_eq_mul_conj]
  have E₃ : words D I 3 = ((D.q*D.r:ℕ):G)*star U := by
    change block D.a 6 0*block D.b 2 1*block D.c 2 1=_
    norm_num [U,block,star_pow,Nat.cast_mul]
    rw [rational D.b D.q D.nb,rational D.c D.r D.nc]
    ac_rfl
  have mark : (D.p:ℤ)^4 ∣ offset (words D I 2) := by
    have W : words D I 2=((D.p^2:ℕ):G)*(star D.a)^2*(star D.b)^2*D.c^2 := by
      change block D.a 6 2*block D.b 2 0*block D.c 2 2=_
      simp only [block,pow_zero,Nat.sub_zero,Nat.sub_self,one_mul,mul_one,Nat.cast_pow]
      rw [←rational D.a D.p D.na]
      ring
    have V : ((D.p^2:ℕ):G)∣words D I 2 := ⟨(star D.a)^2*(star D.b)^2*D.c^2,by rw [W]; ring⟩
    simpa only [Nat.cast_pow,←pow_mul] using rational_square_divides_offset V
  have O₀ : offset (words D I 0)=-(a*y+b*x) := by
    rw [E₀,offset,←star_pow,Zsqrtd.im_star,mul_pow,Zsqrtd.im_mul]
  have O₁ : offset (words D I 1)= -a*y+b*x := by
    rw [E₁,offset,mul_pow,←star_pow,Zsqrtd.im_mul,Zsqrtd.re_star,Zsqrtd.im_star]
    unfold a b x y
    ring
  have O₃ : offset (words D I 3)= -n*y := by
    rw [E₃,offset,mul_pow,←star_pow,←Nat.cast_pow,Zsqrtd.im_mul,Zsqrtd.im_star]
    rw [Zsqrtd.re_natCast,Zsqrtd.im_natCast,zero_mul,add_zero]
    push_cast
    dsimp [n,y]
    ring
  have X : x^2+y^2=(D.p:ℤ)^12 := by
    change normZ (U^2)=_
    simp [U,normZ_pow,D.na,←pow_mul]
  have A : a^2+b^2=n^2 := by
    change normZ (B^2)=_
    simp [B,n,normZ_mul,normZ_pow,D.nb,D.nc]
  have pu : EFEComposite.Primitive (U^2) := by
    simpa [U,←pow_mul] using primitive_gaussian_power D.hp D.po D.na 12
  have py : ¬(D.p:ℤ)∣y := by
    intro hy
    have pr := Nat.prime_iff_prime_int.mp D.hp
    have pX : (D.p:ℤ) ∣ x^2 := by
      rw [show x^2=(D.p:ℤ)^12-y^2 by linarith only [X]]
      exact dvd_sub (dvd_pow_self _ (by decide)) (hy.trans (dvd_pow_self _ (by decide)))
    have hx := pr.dvd_of_dvd_pow pX
    have bad : D.p∣1 := by
      rw [←pu.gcd_eq_one]
      exact Nat.dvd_gcd (Int.natCast_dvd.mp hx) (Int.natCast_dvd.mp hy)
    exact D.hp.ne_one (Nat.dvd_one.mp bad)
  have pn : ¬(D.p:ℤ)∣n := by
    intro hd
    dsimp [n] at hd
    have bad : D.p∣D.q^2*D.r^2 := by exact_mod_cast hd
    rcases D.hp.dvd_mul.mp bad with h|h
    · exact D.pq ((Nat.prime_dvd_prime_iff_eq D.hp D.hq).mp (D.hp.dvd_of_dvd_pow h))
    · exact D.pr ((Nat.prime_dvd_prime_iff_eq D.hp D.hr).mp (D.hp.dvd_of_dvd_pow h))
  have no : Odd n := (odd_prime D.qo).pow.mul (odd_prime D.ro).pow
  obtain ⟨σ,H⟩ := signed_layout L
  obtain ⟨H₂,H₃⟩ := H
  unfold signedOffsets at H₂ H₃
  rw [O₀,O₁] at H₂
  rw [O₀,O₁,O₃] at H₃
  have yn : y≠0 := fun hy => py (hy ▸ dvd_zero _)
  apply shared_edge_arithmetic D.hp D.floor_p no pn py yn X A
  cases s0 : σ 0 <;> cases s1 : σ 1 <;> cases s2 : σ 2 <;> cases s3 : σ 3 <;>
    simp [Physical.Binary.signI,s0,s1,s2,s3] at H₂ H₃ <;>
    first
    | left
      first | (left; linear_combination (norm := ring1) H₃) |
        (left; linear_combination (norm := ring1) -H₃) |
        (right; linear_combination (norm := ring1) H₃) |
        (right; linear_combination (norm := ring1) -H₃)
    | right
      constructor
      · first | (left; linear_combination (norm := ring1) H₃) |
          (left; linear_combination (norm := ring1) -H₃) |
          (right; linear_combination (norm := ring1) H₃) |
          (right; linear_combination (norm := ring1) -H₃)
      · first
        | rw [show 2*a*y=offset (words D I 2) by
               first | linear_combination (norm := ring1) H₂ | linear_combination (norm := ring1) -H₂]
          exact mark
        | rw [show 2*a*y= -offset (words D I 2) by
               first | linear_combination (norm := ring1) H₂ | linear_combination (norm := ring1) -H₂]
          exact dvd_neg.mpr mark

theorem square_excluded_shared_0020_0201_0221 (D : PrimeWords)
    {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} (lines : Lines g s) (distinct : g.Injective2)
    (fit : Fits (words D (profile 20 201 221)) (g 0 0 - g 1 1) (g 0 2 - g 1 1)) : False :=
  excluded_of_lines (fun L _ => excluded_shared_0020_0201_0221 D L) lines distinct fit

#print axioms square_excluded_shared_0020_0201_0221
end ThreePrimeResidual.CubedContent.Coupled
