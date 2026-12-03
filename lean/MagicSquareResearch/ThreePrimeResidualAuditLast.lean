import MagicSquareResearch.ThreePrimeResidualAuditDescent
import MagicSquareResearch.ThreePrimeResidualAuditLastLocal

/-! The 118th entry of Schwarz's weighted arithmetic filter. -/
namespace ThreePrimeResidual.AuditLast
open MagicSquareCenter

def weights : Fin 3 → Fin 4 → ℤ :=
  ![![-2,-2,-1,-2], ![-1,1,0,-1], ![-1,1,1,0]]
def column (a b c : G) (j : Fin 4) :=
  factor a 2 (weights 0 j)*factor b 1 (weights 1 j)*factor c 1 (weights 2 j)

private theorem cols (a b c : G) : column a b c = ![w0 a b c,w1 a b c,w2 a b c,w3 a b c] := by
  funext j
  fin_cases j
  · change (a^0*(star a)^4)*(b^0*(star b)^2)*(c^0*(star c)^2) = w0 a b c
    simp [w0]
  · change (a^0*(star a)^4)*(b^2*(star b)^0)*(c^2*(star c)^0) = w1 a b c
    simp [w1]
  · change (a^1*(star a)^3)*(b^1*(star b)^1)*(c^2*(star c)^0) = w2 a b c
    simp [w2]
  · change (a^0*(star a)^4)*(b^0*(star b)^2)*(c^1*(star c)^1) = w3 a b c
    simp [w3]

private theorem prime_coords {p : ℕ} (hp : p.Prime) {a : G} (P : Component p a) (n : ℕ) :
    (a^(2*(n+1))).re≠0 ∧ (a^(2*(n+1))).im≠0 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  apply coords_nonzero P.f _ _ hp.one_lt
  · simp [map_pow,pow_mul,P.kill]
  · simpa only [star_pow,map_pow] using P.other.pow (2*(n+1))

private theorem not_dvd_base {s p : ℕ} (hs : s.Prime) (hp : p.Prime) (ne : s≠p) :
    ¬(s:ℤ) ∣ (p:ℤ) := by
  exact_mod_cast (fun h => ne ((Nat.prime_dvd_prime_iff_eq hs hp).mp h) : ¬s ∣ p)

private theorem no_common {s p : ℕ} (hs : s.Prime) (hp : p.Prime) (ne : s≠p)
    {A B : ℤ} (h : A^2+B^2=(p:ℤ)^4) : ¬((s:ℤ) ∣ A ∧ (s:ℤ) ∣ B) := by
  rintro ⟨a,b⟩
  apply not_dvd_base hs hp ne
  apply (Nat.prime_iff_prime_int.mp hs).dvd_of_dvd_pow (n:=4)
  rw [←h]
  exact dvd_add (a.trans (dvd_pow_self _ (by decide : 2≠0))) (b.trans (dvd_pow_self _ (by decide : 2≠0)))

private theorem line_integer {p s t : ℕ} (hp : p.Prime) (hs : s.Prime) (ht : t.Prime)
    (ps : p≠s) (pt : p≠t) (po : p%4=1) (so1 : s%4=1) (to1 : t%4=1)
    {a : G} (na : normZ a=(p:ℤ)) (P : Component p a)
    (si : (s:ℤ)^2 ∣ (a^8).im) (tr : (t:ℤ)^2 ∣ (a^8).re)
    (height : (p:ℤ)^4≤2*(s:ℤ)^2*(t:ℤ)^2) : False := by
  let u := (a^2).re
  let v := (a^2).im
  let A := u^2-v^2
  let B := 2*u*v
  have K : u^2+v^2=(p:ℤ)^2 := by change normZ (a^2)=_; rw [normZ_pow,na]
  have re4 : (a^4).re=A := by
    change (a^4).re=(a^2).re^2-(a^2).im^2
    rw [show 4=2*2 by decide,pow_mul]
    generalize a^2=z
    simp [sq,Zsqrtd.re_mul]; ring
  have im4 : (a^4).im=B := by
    change (a^4).im=2*(a^2).re*(a^2).im
    rw [show 4=2*2 by decide,pow_mul]
    generalize a^2=z
    simp [sq,Zsqrtd.im_mul]; ring
  have re8 : (a^8).re=(A-B)*(A+B) := by
    rw [←re4,←im4,show 8=4*2 by decide,pow_mul]
    generalize a^4=z
    simp [sq,Zsqrtd.re_mul]; ring
  have im8 : (a^8).im=2*A*B := by
    rw [←re4,←im4,show 8=4*2 by decide,pow_mul]
    generalize a^4=z
    simp [sq,Zsqrtd.im_mul]; ring
  have AB : A^2+B^2=(p:ℤ)^4 := by dsimp [A,B]; linear_combination (u^2+v^2+(p:ℤ)^2)*K
  have nz : A≠0 ∧ B≠0 := by
    rw [←re4,←im4]; exact prime_coords hp P 1
  have nz8 : (A-B)*(A+B)≠0 := re8 ▸ (prime_coords hp P 3).1
  have nzu := prime_coords hp P 0
  have two {x : ℕ} (hx : x.Prime) (h4 : x%4=1) : ¬(x:ℤ) ∣ 2 := by
    intro hd
    have := Int.le_of_dvd (by decide : (0:ℤ)<2) hd
    have := hx.two_le
    omega
  rw [im8,show 2*A*B=2*(A*B) by ring] at si
  rw [re8] at tr
  have sd : (s:ℤ)^2 ∣ A*B := by
    rcases AuditDescent.split hs (fun h => two hs so1 h.1) si with h|h
    · exact (two hs so1 ((dvd_pow_self _ (by decide : 2≠0)).trans h)).elim
    · exact h
  have im := AuditDescent.split hs (no_common hs hp ps.symm AB) sd
  have real := AuditDescent.split ht (a:=A-B) (b:=A+B) (by
    rintro ⟨m,n⟩
    have hA : (t:ℤ) ∣ 2*A := by rw [show 2*A = (A+B)+(A-B) by ring]; exact dvd_add n m
    have hB : (t:ℤ) ∣ 2*B := by rw [show 2*B = (A+B)-(A-B) by ring]; exact dvd_sub n m
    have rm {x : ℤ} (h : (t:ℤ) ∣ 2*x) := ((Nat.prime_iff_prime_int.mp ht).dvd_mul.mp h).resolve_left (two ht to1)
    exact no_common ht hp pt.symm AB ⟨rm hA,rm hB⟩) tr
  have uform : u=a.re^2-a.im^2 := by dsimp [u]; simp [sq,Zsqrtd.re_mul]; ring
  have vform : v=2*a.re*a.im := by dsimp [v]; simp [sq,Zsqrtd.im_mul]; ring
  have vnon : v≠0 := nzu.2
  have unon : u≠0 := nzu.1
  have xnz : 0< |a.re| := abs_pos.mpr (by intro h; simp [vform,h] at vnon)
  have ynz : 0< |a.im| := abs_pos.mpr (by intro h; simp [vform,h] at vnon)
  have order : |a.re|≠|a.im| := by
    intro h; apply unon
    have H := congrArg (·^2) h; simp only [sq_abs] at H
    rw [uform,H]; ring
  have U : 1< |u| := by
    by_contra! h
    have range := abs_le.mp h
    rcases lt_or_gt_of_ne order with H|H
    · have hxy : |a.re|+1≤|a.im| := by omega
      nlinarith only [mul_self_le_mul_self (show 0≤|a.re|+1 by positivity) hxy,sq_abs a.re,sq_abs a.im,range.1,uform,xnz]
    · have hyx : |a.im|+1≤|a.re| := by omega
      nlinarith only [mul_self_le_mul_self (show 0≤|a.im|+1 by positivity) hyx,sq_abs a.re,sq_abs a.im,range.2,uform,ynz]
  have V : 1< |v| := by
    rw [vform,abs_mul,abs_mul]; norm_num
    nlinarith only [mul_le_mul (show 1≤|a.re| by omega) (show 1≤|a.im| by omega) (by decide : (0:ℤ)≤1) (abs_nonneg a.re)]
  have p7 : 7≤p := by
    have s5 : 5 ≤ s := by have := hs.two_le; omega
    by_contra! hp'
    have pe : p=5 := by have := hp.two_le; omega
    have ps' : (p:ℤ)^2≤(s:ℤ)^2 := by gcongr; omega
    have bound {z : ℤ} (d : (s:ℤ)^2 ∣ z) (n : z≠0) : (s:ℤ)^4 ≤ z^2 := by
      have j := Nat.le_of_dvd (Int.natAbs_pos.mpr n) (Int.natAbs_dvd_natAbs.mpr d)
      have k : (s:ℤ)^2 ≤ |z| := by
        rw [←Int.natCast_natAbs]; exact_mod_cast (by simpa only [Int.natAbs_pow,Int.natAbs_natCast] using j : s^2≤z.natAbs)
      nlinarith only [mul_self_le_mul_self (sq_nonneg (s:ℤ)) k,sq_abs z]
    have PR := mul_self_le_mul_self (sq_nonneg (p:ℤ)) ps'
    rcases im with h|h
    · nlinarith only [bound h nz.1,AB,PR,sq_pos_of_ne_zero nz.2]
    · nlinarith only [bound h nz.2,AB,PR,sq_pos_of_ne_zero nz.1]
  apply AuditDescent.impossible hs (by exact_mod_cast p7) (by exact_mod_cast ht.pos)
    (by omega) (by omega) (by omega) (not_dvd_base hs hp ps.symm) (by exact_mod_cast pt)
    K U V height nz im real
  exact ⟨left_ne_zero_of_mul nz8,right_ne_zero_of_mul nz8⟩

theorem no_layout {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (po : p%4=1) (qo : q%4=1) (ro : r%4=1)
    {a b c : G} (na : normZ a=(p:ℤ)) (nb : normZ b=(q:ℤ)) (nc : normZ c=(r:ℤ)) :
    let d := fun j => offset (column a b c j)
    ¬ Layout (d 0) (d 1) (d 2) (d 3) := by
  dsimp only
  rw [cols]
  intro h
  change Fits a b c at h
  obtain ⟨P⟩ := component hp (by omega) na
  obtain ⟨Q⟩ := component hq (by omega) nb
  obtain ⟨R⟩ := component hr (by omega) nc
  have bound := weak_height hp hq hr pq pr qr (by omega) nb nc P Q h
  rcases complementary hq hr qr (by omega) (by omega) nb nc Q R h with ⟨s,t⟩|⟨s,t⟩
  · exact line_integer hp hq hr pq pr po qo ro na P s t bound
  · exact line_integer hp hr hq pr pq po ro qo na P s t (by nlinarith only [bound])

#print axioms no_layout
end ThreePrimeResidual.AuditLast
