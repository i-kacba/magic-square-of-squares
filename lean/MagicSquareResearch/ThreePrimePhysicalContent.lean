import MagicSquareResearch.WitnessPrimePowerGrid

/-! A coherent triple whose p-weights are all nonzero has too much
one-sided Gaussian content for its real signed relation. -/
namespace ThreePrimeResidual.Physical

open FullPrime

/-- A one-sided Gaussian power dividing a rational integer forces the
full rational norm of that power to divide the integer. -/
theorem norm_power_dvd_real {p : ℕ} (hp : p.Prime) (odd : p%2=1)
    {z : G} (hn : normZ z=p) (n : ℕ) {h : ℤ} (d : z^n ∣ (h:G)) : (p:ℤ)^n ∣ h := by
  let W := z^n
  obtain ⟨v,V⟩ := d
  have E : (h:G)*star W = (((p:ℤ)^n:G))*v := by
    have N : ((normZ W:G))=W*star W := by rw [normZ_eq,Zsqrtd.norm_eq_mul_conj]
    have K : normZ W=(p:ℤ)^n := (normZ_pow z n).trans (congrArg (·^n) hn)
    rw [←Int.cast_pow,←K,N,V]
    change W*v*star W=W*star W*v
    ring
  have x := congrArg Zsqrtd.re E
  have y := congrArg Zsqrtd.im E
  simp only [←Int.cast_pow,Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.re_intCast,Zsqrtd.im_intCast,
    Zsqrtd.re_star,Zsqrtd.im_star,zero_mul,mul_zero,add_zero] at x y
  have co : Int.gcd W.re W.im=1 := primitive_gaussian_power hp odd hn n
  have bez := Int.gcd_eq_gcd_ab W.re W.im
  rw [co] at bez
  refine ⟨v.re * Int.gcdA W.re W.im - v.im * Int.gcdB W.re W.im,?_⟩
  linear_combination h * bez + Int.gcdA W.re W.im * x - Int.gcdB W.re W.im * y

def sum3 (twice : Bool) (X Y Z : G) := (if twice then X+X else X)+Y+Z

/-- The nonzero real sum and its triangle bound for either retained triple. -/
theorem sum_bounds {X Y Z : G} {E : ℤ} (positive : 0<E)
    (xn : normZ X=E^2) (yn : normZ Y=E^2) (zn : normZ Z=E^2)
    (xo : Odd X.re) (yo : Odd Y.re) (zo : Odd Z.re) (sep : |Y.im|≠|Z.im|)
    (twice : Bool) (real : (sum3 twice X Y Z).im=0) :
    (sum3 twice X Y Z).re ≠ 0 ∧ |(sum3 twice X Y Z).re| ≤ 4*E := by
  have coord {W : G} (n : normZ W=E^2) : -E ≤ W.re ∧ W.re ≤ E := by
    change W.re^2+W.im^2=E^2 at n
    constructor <;> nlinarith [sq_nonneg W.im]
  constructor
  · intro zero
    cases twice
    · obtain ⟨u,ux⟩ := xo
      obtain ⟨v,vy⟩ := yo
      obtain ⟨w,wz⟩ := zo
      simp [sum3,Zsqrtd.re_add] at zero
      omega
    · have h : X+X+Y+Z=0 := by
        ext
        · exact zero
        · exact real
      have eq := FullPrime.Exceptional.midpoint_collision (yn.trans xn.symm) (zn.trans xn.symm) h
      exact sep (eq ▸ rfl)
  · have := coord xn; have := coord yn; have := coord zn
    cases twice <;> simp [sum3,Zsqrtd.re_add,abs_le] <;> omega

theorem content_contradiction {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (po : p%2=1) (qo : q%2=1) (ro : r%2=1)
    {a b c H : G} (ha : normZ a=p) (hb : normZ b=q) (hc : normZ c=r)
    (ap : a^6 ∣ H) (bq : b^2 ∣ H) (cr : c^2 ∣ H)
    (real : H.im=0) (nz : H.re≠0) (upper : |H.re|≤4*((p:ℤ)^2*q*r)^2) : False := by
  have Hreal : (H.re:G)=H := by ext <;> simp [real]
  rw [←Hreal] at ap bq cr
  have cv {t : ℕ} (h : (t:ℤ) ∣ H.re) : t ∣ H.re.natAbs := Int.natCast_dvd.mp h
  have P := cv (t:=p^6) (by exact_mod_cast norm_power_dvd_real hp po ha 6 ap)
  have Q := cv (t:=q^2) (by exact_mod_cast norm_power_dvd_real hq qo hb 2 bq)
  have R := cv (t:=r^2) (by exact_mod_cast norm_power_dvd_real hr ro hc 2 cr)
  have cop {s t : ℕ} (S : s.Prime) (T : t.Prime) (ne : s≠t) : s.Coprime t :=
    (Nat.coprime_primes S T).mpr ne
  have QR := ((cop hq hr qr).pow_left 2 |>.pow_right 2).mul_dvd_of_dvd_of_dvd Q R
  have PR := ((cop hp hq pq).pow_right 2).mul_right ((cop hp hr pr).pow_right 2)
  have all := (PR.pow_left 6).mul_dvd_of_dvd_of_dvd P QR
  have size := Nat.le_of_dvd (Int.natAbs_pos.mpr nz) all
  have cap : H.re.natAbs ≤ 4*(p^2*q*r)^2 := by
    exact_mod_cast (show (H.re.natAbs:ℤ) ≤ ((4*(p^2*q*r)^2:ℕ):ℤ) by simpa [Int.natCast_natAbs] using upper)
  have low : 2<p := by have := hp.two_le; omega
  have gt : 4<p^2 := by nlinarith
  have mul := Nat.mul_lt_mul_of_pos_right gt (pow_pos (mul_pos (mul_pos (pow_pos hp.pos 2) hq.pos) hr.pos) 2)
  have eq : p^2*(p^2*q*r)^2=p^6*(q^2*r^2) := by ring
  omega

#print axioms norm_power_dvd_real
#print axioms sum_bounds
#print axioms content_contradiction
end ThreePrimeResidual.Physical
