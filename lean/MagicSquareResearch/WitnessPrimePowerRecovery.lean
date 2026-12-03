import MagicSquareResearch.ExtremePrimeFrame

/-! Primitive Gaussian directions at arbitrary exponent depth. -/

namespace ThreePrimeResidual.FullPrime

theorem primitive_gaussian_power {q : ℕ} (hq : q.Prime) (odd : q%2=1)
    {b : G} (hn : normZ b=q) (n : ℕ) :
    (b^n).re.natAbs.Coprime (b^n).im.natAbs := by
  apply Nat.coprime_of_dvd'
  intro p hp hx hy
  exfalso
  have X : (p:ℤ) ∣ (b^n).re := Int.natCast_dvd.mpr hx
  have Y : (p:ℤ) ∣ (b^n).im := Int.natCast_dvd.mpr hy
  have N : (b^n).re^2+(b^n).im^2=(q:ℤ)^n := (normZ_pow b n).trans (congrArg (·^n) hn)
  have H := dvd_add (X.trans (dvd_pow_self _ (by decide : 2≠0)))
    (Y.trans (dvd_pow_self _ (by decide : 2≠0)))
  rw [N] at H
  have H' : p ∣ q^n := by exact_mod_cast H
  have eq : p=q := (Nat.dvd_prime hq).mp (hp.dvd_of_dvd_pow H') |>.resolve_left hp.ne_one
  subst p
  obtain ⟨⟨f,_,unit⟩⟩ := component hq odd hn
  let _ : Fact (1 < q^2) := ⟨one_lt_pow₀ hq.one_lt (by decide)⟩
  obtain ⟨x,hx⟩ := X
  obtain ⟨y,hy⟩ := Y
  have fac : star (b^n) = (q:G)*⟨x,-y⟩ := by
    ext
    · change (b^n).re = _
      rw [Zsqrtd.re_mul,Zsqrtd.re_natCast,Zsqrtd.im_natCast]
      simpa using hx
    · change -(b^n).im = _
      rw [Zsqrtd.im_mul,Zsqrtd.re_natCast,Zsqrtd.im_natCast]
      simpa only [zero_mul,add_zero,mul_neg] using congrArg (fun z : ℤ => -z) hy
  have U : IsUnit (f (star (b^n))) := by simpa [star_pow] using unit.pow n
  have kill : (f (q:G))^2 = 0 := by
    rw [map_natCast, ←Nat.cast_pow, ZMod.natCast_self]
  have zero : (f (star (b^n)))^2 = 0 := by rw [fac,map_mul,mul_pow,kill,zero_mul]
  exact not_isUnit_zero (zero ▸ U.pow 2)

/-- A nonzero aligned vector has the same primitive norm as its primitive direction. -/
theorem primitive_norm_of_parallel {B S : G}
    (prim : B.re.natAbs.Coprime B.im.natAbs) (ne : S ≠ 0)
    (par : proj B S = 0) : primitiveNorm S = (normZ B).natAbs := by
  have bez := Int.gcd_eq_gcd_ab B.re B.im
  rw [show Int.gcd B.re B.im = 1 from prim] at bez
  change (1:ℤ)=_ at bez
  have cross : B.re*S.im-B.im*S.re=0 := by
    simpa [proj,Zsqrtd.im_mul,sub_eq_add_neg] using par
  let c := S.re*Int.gcdA B.re B.im + S.im*Int.gcdB B.re B.im
  have X : S.re=c*B.re := by dsimp [c]; linear_combination S.re*bez-Int.gcdB B.re B.im*cross
  have Y : S.im=c*B.im := by dsimp [c]; linear_combination S.im*bez+Int.gcdA B.re B.im*cross
  have cn : c≠0 := by intro h; apply ne; ext <;> simp [X,Y,h]
  have Gcd : Int.gcd S.re S.im=c.natAbs := by
    change Nat.gcd S.re.natAbs S.im.natAbs=_
    rw [X,Y,Int.natAbs_mul,Int.natAbs_mul,Nat.gcd_mul_left,prim.gcd_eq_one,mul_one]
  have norm : normZ S=c^2*normZ B := by unfold normZ; rw [X,Y]; ring
  rw [primitiveNorm,Gcd,norm,Int.natAbs_mul,Int.natAbs_pow]
  exact Nat.mul_div_cancel_left _ (pow_pos (Int.natAbs_pos.mpr cn) _)

theorem recover_prime_power {q k : ℕ} (hq : q.Prime) (odd : q%2=1)
    {b S : G} (hn : normZ b=q) (ne : S≠0) (par : proj (b^(4*k)) S=0) :
    primitiveNorm S=(q^k)^4 := by
  rw [primitive_norm_of_parallel (primitive_gaussian_power hq odd hn _) ne par,
    normZ_pow,hn,Int.natAbs_pow,Int.natAbs_natCast,←pow_mul]
  rw [Nat.mul_comm 4 k]

#print axioms primitive_gaussian_power
#print axioms recover_prime_power

end ThreePrimeResidual.FullPrime
