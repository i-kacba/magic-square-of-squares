import MagicSquareResearch.ThreePrimeResidualEFCQuotient
import Mathlib.Data.Nat.Sqrt

/-! A common multiple for the cubic quotient norms and the residual fourth-power test. -/
namespace ThreePrimeResidual.EFC

/-- All factors above 13 used in the common multiple are simple primes. -/
private def large : List ℕ := [17,29,37,41,53,61,73,89,97,109,113,137,157,181,193,229,233,241,277,349,397,421,433,457,541,577,601,769,997,1213,1297,1381,4153,7621,11497,12409,12457,28933,30169,30529,36529,115249,200329]

private def multiple : ℕ := (2*3*5*7*13)^18 * large.prod

private theorem large_primes : ∀ k ∈ large, Nat.Prime k := by
  norm_num [large, List.forall_mem_cons]

private theorem large_ok :
    large.all (fun k => decide (multiple % k^2 ≠ 0)) = true := by
  decide +kernel

private theorem small_prime {r : ℕ} (hr : r.Prime) (sq : r^2 ∣ multiple) : r ≤ 13 := by
  have hd : r ∣ multiple := dvd_trans (dvd_pow_self r (by decide : 2≠0)) sq
  rcases hr.dvd_mul.mp hd with low|high
  · have h := hr.dvd_of_dvd_pow low
    change r ∣ 2730 at h
    have mem := (Nat.mem_primeFactorsList_iff_dvd (by decide : 2730≠0) hr).2 h
    rw [show (2730:ℕ).primeFactorsList = [2,3,5,7,13] by decide +kernel] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    omega
  · have find {fs : List ℕ} (hd : r ∣ fs.prod) : ∃ k ∈ fs, r ∣ k := by
      induction fs with
      | nil => simp_all [Nat.Prime.not_dvd_one hr]
      | cons a t ih =>
        rcases hr.dvd_mul.mp hd with h|h
        · exact ⟨a,by simp,h⟩
        · obtain ⟨k,m,d⟩ := ih h
          exact ⟨k,List.mem_cons_of_mem _ m,d⟩
    obtain ⟨k,m,d⟩ := find high
    have ok := of_decide_eq_true (List.all_eq_true.mp large_ok k m)
    have eq := (Nat.prime_dvd_prime_iff_eq hr (large_primes k m)).mp d
    subst k
    exact (ok (Nat.mod_eq_zero_of_dvd sq)).elim

private def cubeNorm (s : Bool) (x y : ℕ) : ℕ :=
  let X := (x:ℤ)^2
  let Y := (y:ℤ)^2
  let U := X*(X-3*Y)^2
  let V := Y*(3*X-Y)^2
  (if s then 81*U+49*V else 49*U+81*V).natAbs

private theorem cover :
    (List.range 10).all (fun x => (List.range 10).all (fun y =>
      decide (0 < x^2+y^2 ∧ x^2+y^2 ≤ 81 →
        cubeNorm false x y ∣ multiple ∧ cubeNorm true x y ∣ multiple))) = true := by
  decide +kernel

private theorem cube_eq (s : Bool) (l : G) :
    cubeNorm s l.re.natAbs l.im.natAbs = (normZ (skewTerm 8 s (l^3))).natAbs := by
  have re : (l^3).re=l.re*(l.re^2-3*l.im^2) := by
    simp [pow_succ,Zsqrtd.re_mul,Zsqrtd.im_mul]; ring
  have im : (l^3).im=l.im*(3*l.re^2-l.im^2) := by
    simp [pow_succ,Zsqrtd.re_mul,Zsqrtd.im_mul]; ring
  cases s <;> simp only [cubeNorm,skew_norm,re,im,Int.natCast_natAbs,sq_abs,
    Bool.false_eq_true,if_false,if_true] <;> congr 1 <;> norm_num <;> ring

theorem small_r {r : ℕ} (hr : r.Prime) {l : G} (pos : 0<normZ l) (cap : normZ l≤81)
    (s : Bool) (d : (↑(r^2):ℤ) ∣ normZ (skewTerm 8 s (l^3))) : r≤13 := by
  have eq : l.re.natAbs^2+l.im.natAbs^2 = (normZ l).toNat := by
    apply Int.ofNat_inj.mp
    push_cast
    rw [Int.toNat_of_nonneg pos.le]
    simp only [sq_abs,normZ]
  have z : 0<l.re.natAbs^2+l.im.natAbs^2 := by omega
  have b : l.re.natAbs^2+l.im.natAbs^2≤81 := by omega
  have X : l.re.natAbs<10 := by nlinarith only [b,Nat.zero_le (l.im.natAbs^2)]
  have Y : l.im.natAbs<10 := by nlinarith only [b,Nat.zero_le (l.re.natAbs^2)]
  have row := List.all_eq_true.mp cover _ (List.mem_range.mpr X)
  have both := of_decide_eq_true (List.all_eq_true.mp row _ (List.mem_range.mpr Y)) ⟨z,b⟩
  apply small_prime hr
  have dv : r^2 ∣ cubeNorm s l.re.natAbs l.im.natAbs := by
    rw [cube_eq]
    obtain ⟨k,e⟩ := d
    exact ⟨k.natAbs,by rw [e,Int.natAbs_mul,Int.natAbs_natCast]⟩
  exact dvd_trans dv (by cases s <;> first | exact both.1 | exact both.2)

def fourthSkewNorm (plus : Bool) (x y : ℕ) : ℕ :=
  let X := (x:ℤ)^2
  let Y := (y:ℤ)^2
  let U := (X^2-6*X*Y+Y^2)^2
  let V := 16*X*Y*(X-Y)^2
  (if plus then 9*U+V else U+9*V).natAbs

def avoidsSquare (n t : ℕ) : Bool := n%t != 0 || (n/t).sqrt^2*t != n

private def validPair (x y : ℕ) : Bool :=
  if (x^2+y^2)%4=1 ∧ (x^2+y^2).Prime ∧ x^2+y^2≤13 then
    (List.range 81).all fun k =>
      avoidsSquare (fourthSkewNorm false x y) (k+1) &&
      avoidsSquare (fourthSkewNorm true x y) (k+1)
  else true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table :
    (List.range 4).all (fun x => (List.range 4).all (validPair x))=true := by
  decide +kernel

theorem finite_endpoint {x y r p t : ℕ} (X : x≤3) (Y : y≤3) (nr : x^2+y^2=r)
    (hr : r.Prime) (r4 : r%4=1) (cap : r≤13) (ht : 0<t) (T : t≤81) (s : Bool) :
    fourthSkewNorm s x y ≠ p^2*t := by
  have row := List.all_eq_true.mp table x (List.mem_range.mpr (by omega))
  have hit := List.all_eq_true.mp row y (List.mem_range.mpr (by omega))
  simp only [validPair,nr,r4,hr,cap,and_self,if_true] at hit
  have ok := List.all_eq_true.mp hit (t-1) (List.mem_range.mpr (by omega))
  rw [show t-1+1=t by omega,Bool.and_eq_true] at ok
  have sound {n : ℕ} (h : avoidsSquare n t=true) (eq : n=p^2*t) : False := by
    simp [avoidsSquare,eq,Nat.mul_div_cancel _ ht,Nat.sqrt_eq'] at h
  cases s
  · exact fun E => sound ok.1 E
  · exact fun E => sound ok.2 E

#print axioms small_r
#print axioms finite_endpoint
end ThreePrimeResidual.EFC
