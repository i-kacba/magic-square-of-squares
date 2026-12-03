import MagicSquareResearch.ThreePrimeBinaryComparison

/-! The fourth power belongs to a single quadratic factor because the
third block is supported at one Gaussian prime. -/
namespace ThreePrimeResidual.Physical.Binary.Last

private theorem norm_product (z : G) : (normZ z:G)=z*star z := by
  rw [normZ_eq,Zsqrtd.norm_eq_mul_conj]

private theorem norm_nonneg (z : G) : 0≤normZ z := by rw [normZ_eq]; exact GaussianInt.norm_nonneg z

private theorem norm_dvd {a b : G} (d : a∣b) : (normZ a).natAbs∣(normZ b).natAbs := by
  obtain ⟨x,rfl⟩ := d
  rw [normZ_mul,Int.natAbs_mul]
  exact dvd_mul_right _ _

private theorem norm_unit {a : G} : (normZ a).natAbs=1 ↔ IsUnit a := by
  rw [normZ_eq,Zsqrtd.norm_eq_one_iff]

private theorem rational_norm (p : ℕ) : (normZ (p:G)).natAbs=p^2 := by
  simp [normZ_eq,Zsqrtd.norm_natCast,pow_two,Int.natAbs_mul]

private theorem single_prime {w : G} (wp : EFEComposite.Primitive w) (wo : Odd (normZ w))
    (wb : 1<normZ w) {p n : ℕ} (hp : p.Prime) (N : normZ w=(p:ℤ)^n) :
    ∃ π : G, Prime π ∧ π∣w ∧ w∣π^n := by
  have wu : ¬IsUnit w := by
    intro W
    have H := norm_unit.mpr W
    have H' := Int.natCast_natAbs (normZ w)
    rw [abs_of_nonneg (norm_nonneg w)] at H'
    omega
  obtain ⟨π,ir,πw⟩ := WfDvdMonoid.exists_irreducible_factor wu (EFEComposite.nonzero_of_norm_gt wb)
  have pr : Prime π := ir.prime
  have wr : w∣(p:G)^n := by rw [←Int.cast_natCast,←Int.cast_pow,←N,norm_product]; exact dvd_mul_right .. 
  have πp := pr.dvd_of_dvd_pow (πw.trans wr)
  have πN : (normZ π).natAbs ∣ p^2 := rational_norm p ▸ norm_dvd πp
  obtain ⟨i,hi,as⟩ := (dvd_prime_pow hp.prime 2).mp πN
  have na := associated_iff_eq.mp as
  have cp := cop_conj wp wo
  have πnorm : normZ π=(p:ℤ) := by
    interval_cases i
    · simp at na
      exact (ir.not_isUnit (norm_unit.mp na)).elim
    · simpa [Int.natCast_natAbs,abs_of_nonneg (norm_nonneg π)] using congrArg (fun m : ℕ => (m:ℤ)) na
    · obtain ⟨d,D⟩ := πp
      have eq := congrArg (fun z : G => (normZ z).natAbs) D
      rw [rational_norm,normZ_mul,Int.natAbs_mul,na] at eq
      have dn : (normZ d).natAbs=1 :=
        Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) (by simpa only [mul_one] using eq.symm)
      obtain ⟨u,hu⟩ := norm_unit.mp dn
      have rev : (p:G)∣π := (show Associated π (p:G) from ⟨u,by simpa only [hu] using D.symm⟩).symm.dvd
      have pw := rev.trans πw
      have ps : (p:G)∣star w := by
        obtain ⟨v,V⟩ := pw
        exact ⟨star v,by simpa [star_mul,mul_comm] using congrArg star V⟩
      have bad := cp.isRelPrime pw ps
      have abs := norm_unit.mpr bad
      have e : p^2=1 := (rational_norm p).symm.trans abs
      nlinarith [hp.two_le]
  have pc : (p:G)=π*star π := by rw [←Int.cast_natCast,←πnorm,norm_product]
  have πs : star π∣star w := by
    obtain ⟨v,V⟩ := πw
    exact ⟨star v,by simpa [star_mul,mul_comm] using congrArg star V⟩
  have cv := (cp.of_isCoprime_of_dvd_right πs).pow_right (n:=n)
  rw [pc,mul_pow] at wr
  exact ⟨π,pr,πw,cv.dvd_of_dvd_mul_right wr⟩

private def I : G := ⟨0,1⟩

private theorem factor_bound (a c : G) {s : ℤ} (hc : normZ c = s ^ 2) (sp : 0 ≤ s) :
    normZ (a^2+c)≤(normZ a+s)^2 := by
  let z := a^2
  let dot := z.re*c.re+z.im*c.im
  have zn : z.re^2+z.im^2=(normZ a)^2 := normZ_pow a 2
  have cn : c.re^2+c.im^2=s^2 := hc
  have C : dot^2≤(normZ a*s)^2 := by
    dsimp [dot]
    have eq : (z.re*c.re+z.im*c.im)^2+(z.re*c.im-z.im*c.re)^2=(normZ a*s)^2 := by
      rw [mul_pow,←zn,←cn]; ring
    nlinarith only [eq,sq_nonneg (z.re*c.im-z.im*c.re)]
  have C' := le_of_sq_le_sq C (mul_nonneg (norm_nonneg a) sp)
  change (z+c).re^2+(z+c).im^2≤(normZ a+s)^2
  simp only [Zsqrtd.re_add,Zsqrtd.im_add]
  dsimp [dot] at C'
  nlinarith only [zn,cn,C']

/-- The nonzero common fourth power lands in a quadratic factor in both
sign cases. For the minus sign we factor as a difference of two squares. -/
theorem placement {a q z : G} (zp : EFEComposite.Primitive z) (zo : Odd (normZ z))
    (zb : 1<normZ z) {p n : ℕ} (hp : p.Prime) (N : normZ z=(p:ℤ)^n)
    (cop : (normZ z).natAbs.Coprime (normZ a).natAbs) (neq : normZ a≠normZ q)
    {b : ℤ} (sb : b=1 ∨ b= -1) (div : (star z)^4∣a^4+(b:G)*star (q^4)) :
    (normZ z)^4≤(normZ a+normZ q)^2 := by
  let w := star z
  have wn : normZ w=normZ z := normZ_star z
  have wp : EFEComposite.Primitive w := side_primitive zp false
  obtain ⟨π,P,pw,wpow⟩ := single_prime wp (wn.symm ▸ zo) (wn.symm ▸ zb) hp (wn.trans N)
  have wa : IsCoprime w a := cop_gauss (by rw [wn]; exact cop)
  have w2 : IsCoprime w (2:G) := by
    have C := (Int.isCoprime_two_right.mpr (wn.symm ▸ zo)).map (Int.castRingHom G)
    change IsCoprime (normZ w:G) (2:G) at C
    rw [norm_product] at C
    exact C.of_mul_left_left
  have sep : IsCoprime w (2*a^2) := w2.mul_right (wa.pow_right (n:=2))
  let t : G := if b=1 then I*star (q^2) else star (q^2)
  have tn : normZ t=(normZ q)^2 := by
    have i : normZ I=1 := by norm_num [I,normZ]
    rcases sb with rfl|rfl <;> simp [t,normZ_mul,normZ_star,normZ_pow,i]
  have eq : (a^2+t)*(a^2-t)=a^4+(b:G)*star (q^4) := by
    have I2 : I^2 = (-1:G) := by decide
    have t2 : t^2= -(b:G)*star (q^4) := by
      rcases sb with rfl|rfl
      · change (I*star (q^2))^2= -((1:ℤ):G)*star (q^4)
        rw [mul_pow,I2]
        simp only [star_pow,←pow_mul,Nat.reduceMul,Int.cast_one]
      · change (star (q^2))^2= -((-1:ℤ):G)*star (q^4)
        simp only [star_pow,←pow_mul,Nat.reduceMul,Int.cast_neg,Int.cast_one,neg_neg,one_mul]
    linear_combination -t2
  have dvd : w^4∣(a^2+t)*(a^2-t) := eq ▸ div
  have either : w^4∣a^2+t ∨ w^4∣a^2-t := by
    have power {f : G} (no : ¬π∣f) : IsCoprime (w^4) f := by
      have C := (P.irreducible.coprime_iff_not_dvd.mpr no).pow_left (m:=n)
      exact (C.of_isCoprime_of_dvd_left wpow).pow_left (m:=4)
    by_cases h : π∣a^2+t
    · have h' : ¬π∣a^2-t := by
        intro k
        have e : π∣2*a^2 := by convert dvd_add h k using 1 <;> ring
        exact P.irreducible.not_isUnit ((sep.of_isCoprime_of_dvd_left pw).isUnit_of_dvd e)
      exact Or.inl ((power h').dvd_of_dvd_mul_right dvd)
    · exact Or.inr ((power h).dvd_of_dvd_mul_left dvd)
  have fne (c : G) (hcast : normZ c=(normZ q)^2) (H : w^4∣a^2+c) :
      (normZ z)^4≤(normZ a+normZ q)^2 := by
    have non : normZ (a^2+c) ≠ 0 := by
      rw [normZ_eq]
      intro H
      have h := GaussianInt.norm_eq_zero.mp H
      have k : a^2= -c := eq_neg_iff_add_eq_zero.mpr h
      have j := congrArg normZ k
      rw [normZ_pow,normZ_eq (-c),Zsqrtd.norm_neg,←normZ_eq,hcast] at j
      exact neq (le_antisymm (le_of_sq_le_sq j.le (norm_nonneg q))
        (le_of_sq_le_sq j.ge (norm_nonneg a)))
    have L := Int.le_of_dvd (lt_of_le_of_ne (norm_nonneg _) (Ne.symm non)) (by
      obtain ⟨v,V⟩ := H
      exact ⟨normZ v,by rw [V,normZ_mul,normZ_pow,wn]⟩ : (normZ z)^4∣normZ (a^2+c))
    exact L.trans (factor_bound a c hcast (norm_nonneg q))
  rcases either with E|F
  · exact fne t tn E
  · have neg : normZ (-t)=normZ t := by simp [normZ_eq]
    exact fne (-t) (neg.trans tn) (by simpa [sub_eq_add_neg] using F)

#print axioms placement
end ThreePrimeResidual.Physical.Binary.Last


