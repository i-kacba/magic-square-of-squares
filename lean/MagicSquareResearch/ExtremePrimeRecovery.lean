import MagicSquareResearch.ThreePrimeResidualWeights
import Mathlib.Data.Int.GCD

/-! Reconstruction of an extreme Gaussian prime from signed columns at the other primes. -/
namespace ThreePrimeResidual.FullPrime

def primitiveNorm (z : G) : ℕ := (normZ z).natAbs / (Int.gcd z.re z.im)^2

private theorem prime_not_dvd_re {q : ℕ} (hq : q.Prime) {b : G} (hn : normZ b=q) :
    ¬(q:ℤ) ∣ b.re := by
  intro hx
  have E : b.re^2+b.im^2=q := hn
  have hy2 : (q:ℤ) ∣ b.im^2 := by rw [←sub_eq_of_eq_add' E.symm]; exact dvd_sub (dvd_refl _) (hx.trans (dvd_pow_self _ (by decide : 2≠0)))
  have hy := (Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow hy2
  have sq := dvd_add (pow_dvd_pow_of_dvd hx 2) (pow_dvd_pow_of_dvd hy 2)
  rw [E] at sq
  have := Int.le_of_dvd (show (0:ℤ)<q by exact_mod_cast hq.pos) sq
  have big : (2:ℤ)≤q := by exact_mod_cast hq.two_le
  nlinarith

theorem primitive_fourth {q : ℕ} (hq : q.Prime) (odd : q%2=1) {b : G} (hn : normZ b=q) :
    (b^4).re.natAbs.Coprime (b^4).im.natAbs := by
  apply Nat.coprime_of_dvd'
  intro s hs hx hy
  exfalso
  have X : (s:ℤ) ∣ (b^4).re := Int.natCast_dvd.mpr hx
  have Y : (s:ℤ) ∣ (b^4).im := Int.natCast_dvd.mpr hy
  have N : (b^4).re^2+(b^4).im^2=(q:ℤ)^4 := (normZ_pow b 4).trans (congrArg (·^4) hn)
  have H := dvd_add (X.trans (dvd_pow_self _ (by decide : 2≠0))) (Y.trans (dvd_pow_self _ (by decide : 2≠0)))
  rw [N] at H
  have H' : s ∣ q^4 := by exact_mod_cast H
  obtain rfl : s=q := (Nat.dvd_prime hq).mp (hs.dvd_of_dvd_pow H') |>.resolve_left hs.ne_one
  have R : (b^4).re = 8*b.re^4-8*b.re^2*(s:ℤ)+(s:ℤ)^2 := by
    rw [←hn]
    simp only [normZ,show (4:ℕ)=2+2 by decide,pow_add,pow_two,Zsqrtd.re_mul,Zsqrtd.im_mul]
    ring
  have D : (s:ℤ) ∣ 8*b.re^4 := by
    rw [show 8*b.re^4 = (b^4).re-(s:ℤ)^2+8*b.re^2*s by rw [R]; ring]
    exact dvd_add (dvd_sub X (dvd_pow_self (s:ℤ) (by decide : 2≠0))) (dvd_mul_left _ _)
  have prime := Nat.prime_iff_prime_int.mp hs
  rcases prime.dvd_mul.mp D with eight|bx
  · have two : (s:ℤ) ∣ 2 := prime.dvd_of_dvd_pow (n:=3) (by norm_num; exact eight)
    have h := Nat.le_of_dvd (by decide : 0<2) (show s ∣ 2 by exact_mod_cast two)
    have := hs.two_le
    omega
  · exact prime_not_dvd_re hs hn (prime.dvd_of_dvd_pow bx)

private theorem multiple {B C : G} (prim : B.re.natAbs.Coprime B.im.natAbs)
    (parallel : (star B*C).im=0) :
    ∃ k : ℤ, C.re=k*B.re ∧ C.im=k*B.im := by
  have Gcd : Int.gcd B.re B.im=1 := prim
  have bez := Int.gcd_eq_gcd_ab B.re B.im
  rw [Gcd] at bez
  change (1:ℤ)=_ at bez
  have cross : B.re*C.im-B.im*C.re=0 := by simpa [Zsqrtd.im_mul,sub_eq_add_neg] using parallel
  let u := Int.gcdA B.re B.im
  let v := Int.gcdB B.re B.im
  change 1=B.re*u+B.im*v at bez
  refine ⟨C.re*u+C.im*v,?_,?_⟩
  · linear_combination C.re*bez-v*cross
  · linear_combination C.im*bez+u*cross

theorem recover_prime {q : ℕ} (hq : q.Prime) (odd : q%2=1) {b C : G}
    (hn : normZ b=q) (ne : C≠0) (parallel : (star (b^4)*C).im=0) :
    primitiveNorm C=q^4 := by
  have prim := primitive_fourth hq odd hn
  obtain ⟨k,X,Y⟩ := multiple prim parallel
  have kn : k≠0 := by rintro rfl; apply ne; ext <;> simp_all
  have N : (b^4).re^2+(b^4).im^2=(q:ℤ)^4 := (normZ_pow b 4).trans (congrArg (·^4) hn)
  have nrm : normZ C = k^2*(q:ℤ)^4 := by unfold normZ; rw [X,Y]; linear_combination k^2*N
  have Gcd : Int.gcd C.re C.im=k.natAbs := by
    change Nat.gcd C.re.natAbs C.im.natAbs=_
    rw [X,Y,Int.natAbs_mul,Int.natAbs_mul,Nat.gcd_mul_left,prim.gcd_eq_one,mul_one]
  rw [primitiveNorm,nrm,Gcd,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow,Int.natAbs_natCast]
  exact Nat.mul_div_cancel_left _ (pow_pos (Int.natAbs_pos.mpr kn) _)

#print axioms primitive_fourth
#print axioms recover_prime
end ThreePrimeResidual.FullPrime
