import MagicSquareResearch.ThreePrimeResidualHeight

/-! The integer descent for the last complementary-axis entry in Schwarz's filter. -/
namespace ThreePrimeResidual.AuditDescent

/-- A prime square dividing a product lies in one factor when the prime
does not divide both. -/
theorem split {s : ℕ} (hs : s.Prime) {a b : ℤ}
    (free : ¬((s:ℤ) ∣ a ∧ (s:ℤ) ∣ b)) (hd : (s:ℤ)^2 ∣ a*b) :
    (s:ℤ)^2 ∣ a ∨ (s:ℤ)^2 ∣ b := by
  have aux {x y : ℤ} (hx : ¬(s:ℤ) ∣ x) (h : (s:ℤ)^2 ∣ x*y) : (s:ℤ)^2 ∣ y := by
    have H := (ZMod.intCast_zmod_eq_zero_iff_dvd (x*y) (s^2)).mpr (by exact_mod_cast h)
    rw [Int.cast_mul] at H
    have z : (y : ZMod (s^2))=0 := (intUnit hs hx).mul_right_inj.mp (by simpa using H)
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd y (s^2)).mp z
  by_cases a0 : (s:ℤ) ∣ a
  · exact Or.inl (aux (fun b0 => free ⟨a0,b0⟩) (mul_comm a b ▸ hd))
  · exact Or.inr (aux a0 hd)

private theorem abs_dvd {a b : ℤ} (h : a ∣ b) (nz : b≠0) : a ≤ |b| := by
  rcases le_or_gt 0 b with B|B
  · rw [abs_of_nonneg B]; exact Int.le_of_dvd (by omega) h
  · rw [abs_of_neg B]; exact Int.le_of_dvd (by omega) (dvd_neg.mpr h)

private theorem square8 {n : ℤ} (odd : n%2=1) : n^2%8=1 := by
  have h : n%8=1 ∨ n%8=3 ∨ n%8=5 ∨ n%8=7 := by omega
  rw [pow_two,Int.mul_emod]
  rcases h with h|h|h|h <;> rw [h] <;> decide

private theorem abs_square_factor {s : ℕ} (hs : s.Prime) {u v : ℤ}
    (nz : 1< |u|) (ub : |u|<(s:ℤ)^2)
    (cop : ¬((s:ℤ) ∣ u ∧ (s:ℤ) ∣ v)) (h : (s:ℤ)^2 = u*v) : False := by
  have ss : 0<(s:ℤ)^2 := by exact_mod_cast pow_pos hs.pos 2
  rcases split hs cop (by rw [←h]) with d|d
  · have := abs_dvd d (by intro Z; simp [Z] at nz)
    omega
  · have vn : v≠0 := by intro Z; exact ss.ne' (by simpa only [Z,mul_zero] using h)
    have bound := abs_dvd d vn
    have U := congrArg abs h
    rw [abs_of_nonneg ss.le,abs_mul] at U
    nlinarith only [U,bound,mul_pos (sub_pos.mpr nz) (abs_pos.mpr vn)]

/-- Use only p⁴≤2s²t², the two complementary axes and the fourth-power
parametrization. The variables u,v are the coordinates of the Gaussian square. -/
theorem impossible {sn : ℕ} (hs : sn.Prime) {p t u v : ℤ}
    (pp : 7≤p) (tp : 0<t) (po : p%2=1) (to1 : t%2=1) (so1 : (sn:ℤ)%2=1)
    (sp : ¬(sn:ℤ) ∣ p) (pt : p≠t) (uv : u^2+v^2=p^2)
    (un : 1< |u|) (vn : 1< |v|)
    (height : p^4 ≤ 2*(sn:ℤ)^2*t^2)
    (nz : u^2-v^2≠0 ∧ 2*u*v≠0)
    (imag : (sn:ℤ)^2 ∣ u^2-v^2 ∨ (sn:ℤ)^2 ∣ 2*u*v)
    (realAxis : t^2 ∣ (u^2-v^2) - 2*u*v ∨ t^2 ∣ (u^2-v^2) + 2*u*v)
    (lines : (u^2-v^2) - 2*u*v≠0 ∧ (u^2-v^2) + 2*u*v≠0) : False := by
  let s : ℤ := sn
  let A := u^2-v^2
  let B := 2*u*v
  have s0 : 0<s := by dsimp [s]; exact_mod_cast hs.pos
  have s2 := sq_pos_of_pos s0
  have p2 := sq_pos_of_pos (show 0<p by omega)
  have t2 := sq_pos_of_pos tp
  have prime : Prime s := Nat.prime_iff_prime_int.mp hs
  have two : ¬s ∣ 2 := by
    intro hd
    have := Int.le_of_dvd (by decide : (0:ℤ)<2) hd
    have low : 2≤s := by dsimp [s]; exact_mod_cast hs.two_le
    change s%2=1 at so1
    omega
  have ab : A^2+B^2=p^4 := by dsimp [A,B]; linear_combination (u^2+v^2+p^2)*uv
  have smallA : |A|<p^2 := by nlinarith only [sq_abs A,ab,sq_pos_of_ne_zero nz.2,p2,abs_nonneg A]
  have smallB : |B|<p^2 := by nlinarith only [sq_abs B,ab,sq_pos_of_ne_zero nz.1,p2,abs_nonneg B]
  change s^2 ∣ A ∨ s^2 ∣ B at imag
  have sl : s^2<p^2 := imag.elim (fun h => (abs_dvd h nz.1).trans_lt smallA)
    (fun h => (abs_dvd h nz.2).trans_lt smallB)
  obtain ⟨X,dX,xChoice,xn⟩ : ∃ X:ℤ, t^2∣X ∧ (X=A-B ∨ X=A+B) ∧ X≠0 := by
    rcases realAxis with h|h
    · exact ⟨_,h,Or.inl rfl,lines.1⟩
    · exact ⟨_,h,Or.inr rfl,lines.2⟩
  have xbound : X^2≤2*p^4 := by
    rcases xChoice with h|h <;> rw [h] <;> nlinarith only [ab,sq_nonneg (A-B),sq_nonneg (A+B)]
  have Tx := abs_dvd dX xn
  have tfour : t^4≤2*p^4 := by
    have H := mul_self_le_mul_self t2.le Tx
    nlinarith only [H,xbound,sq_abs X]
  have tnear : 2*t^2<3*p^2 := by
    by_contra! h
    have H := mul_self_le_mul_self (show 0≤3*p^2 by positivity) h
    nlinarith only [H,tfour,pow_pos (show 0<p by omega) 4]
  change p^4≤2*s^2*t^2 at height
  have sbig : p^2<3*s^2 := by
    by_contra! h
    nlinarith only [height,mul_lt_mul_of_pos_left tnear s2,mul_le_mul_of_nonneg_right h p2.le]
  have psmall : p^2<2*t^2 := by
    by_contra! h
    nlinarith only [height,mul_lt_mul_of_pos_right sl t2,mul_le_mul_of_nonneg_left h p2.le]
  have x3 : |X|<3*t^2 := by
    have H := mul_self_lt_mul_self p2.le psmall
    by_contra! h
    have K := mul_self_le_mul_self (show 0≤3*t^2 by positivity) h
    nlinarith only [K,H,xbound,sq_abs X]
  have xodd : X%2=1 := by
    have p8 := square8 po
    change X=(u^2-v^2)-2*u*v ∨ X=(u^2-v^2)+2*u*v at xChoice
    rcases xChoice with h|h <;> rw [h] <;>
      have even : 2*u*v=2*(u*v) := by ring
    all_goals rw [even]; omega
  obtain ⟨k,hk⟩ := dX
  have kodd : k%2=1 := by
    have t8 := square8 to1
    rw [hk,Int.mul_emod,show t^2%2=1 by omega] at xodd
    simpa using xodd
  have xunit : X=t^2 ∨ X= -t^2 := by
    rw [hk,abs_mul,abs_of_nonneg t2.le] at x3
    have small : |k|<3 := by
      by_contra! h
      nlinarith only [x3,mul_le_mul_of_nonneg_left h t2.le]
    have K : k=1 ∨ k= -1 := by rw [abs_lt] at small; omega
    rcases K with k1|k1 <;> simp [hk,k1]
  have dAB : s^2 ∣ 2*A*B := by
    rcases imag with a|b
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right a _) _
    · exact dvd_mul_of_dvd_right b _
  have sub : s^2 ∣ (t-p)*(t+p)*(t^2+p^2) := by
    have e : X^2=t^4 := by rcases xunit with e|e <;> rw [e] <;> ring
    rcases xChoice with h|h
    · have eq : (t-p)*(t+p)*(t^2+p^2) = -(2*A*B) := by rw [h] at e; linear_combination ab-e
      rw [eq]; exact dvd_neg.mpr dAB
    · have eq : (t-p)*(t+p)*(t^2+p^2) = 2*A*B := by rw [h] at e; linear_combination ab-e
      rw [eq]; exact dAB
  have near : t+p < s^2 := by
    have T : 4*t<5*p := by
      by_contra! h
      have K := mul_self_le_mul_self (show 0≤5*p by omega) h
      nlinarith only [K,tnear]
    nlinarith only [T,sbig,mul_nonneg (show 0≤p-7 by omega) (show 0≤p by omega)]
  have freeTwo : ¬(s ∣ (t-p)*(t+p) ∧ s ∣ t^2+p^2) := by
    rintro ⟨h,j⟩
    have f : s ∣ 2*p^2 := by rw [show 2*p^2=(t^2+p^2)-(t-p)*(t+p) by ring]; exact dvd_sub j h
    exact sp (prime.dvd_of_dvd_pow ((prime.dvd_mul.mp f).resolve_left two))
  have ds : s^2 ∣ t^2+p^2 := by
    rcases split hs freeTwo sub with bad|ok
    · have free : ¬(s ∣ t-p ∧ s ∣ t+p) := by
        rintro ⟨m,n⟩
        have z : s ∣ 2*p := by rw [show 2*p=(t+p)-(t-p) by ring]; exact dvd_sub n m
        exact sp ((prime.dvd_mul.mp z).resolve_left two)
      rcases split hs free bad with h|h
      · have D : s^2≤|t-p| := abs_dvd h (sub_ne_zero.mpr pt.symm)
        have H : |t-p| ≤ t+p := abs_le.mpr ⟨by omega,by omega⟩
        omega
      · have D : s^2≤t+p := Int.le_of_dvd (show 0<t+p by omega) h
        omega
    · exact ok
  obtain ⟨j,J⟩ := ds
  have j2 : j=2 := by
    have j8 : j%8=2 := by
      have e := congrArg (·%8) J
      change (t^2+p^2)%8=(s^2*j)%8 at e
      rw [Int.add_emod,Int.mul_emod,square8 po,square8 to1,square8 (n:=s) so1] at e
      simpa using e.symm
    have lo : 0<j := pos_of_mul_pos_right (show 0<s^2*j by rw [←J]; positivity) s2.le
    have hi : j<8 := by
      by_contra! h
      nlinarith only [J,tnear,sbig,mul_le_mul_of_nonneg_left h s2.le]
    omega
  subst j
  have gcdUV : ¬(s∣u ∧ s∣v) := by
    rintro ⟨h,k⟩
    apply sp
    apply prime.dvd_of_dvd_pow (n:=2)
    rw [←uv]
    exact dvd_add (h.trans (dvd_pow_self _ (by decide : 2≠0))) (k.trans (dvd_pow_self _ (by decide : 2≠0)))
  have bound {z w : ℤ} (e : z^2+w^2=p^2) : |z|<s^2 := by
    have zp : |z|≤p := by
      by_contra! h
      nlinarith only [e,sq_nonneg w,sq_abs z,mul_self_lt_mul_self (show 0≤p by omega) h]
    omega
  have U := bound uv
  have V := bound (show v^2+u^2=p^2 by linarith only [uv])
  change X=(u^2-v^2)-2*u*v ∨ X=(u^2-v^2)+2*u*v at xChoice
  rcases xChoice with E|E <;> rcases xunit with H|H
  · exact abs_square_factor hs un U (fun ⟨a,b⟩ => gcdUV ⟨a,by simpa using dvd_sub a b⟩)
      (by nlinarith only [uv,E,H,J] : s^2=u*(u-v))
  · exact abs_square_factor hs vn V (fun ⟨a,b⟩ => gcdUV ⟨by simpa using dvd_sub b a,a⟩)
      (by nlinarith only [uv,E,H,J] : s^2=v*(v+u))
  · exact abs_square_factor hs un U (fun ⟨a,b⟩ => gcdUV ⟨a,by simpa using dvd_sub b a⟩)
      (by nlinarith only [uv,E,H,J] : s^2=u*(u+v))
  · exact abs_square_factor hs vn V (fun ⟨a,b⟩ => gcdUV ⟨by simpa using dvd_sub a b,a⟩)
      (by nlinarith only [uv,E,H,J] : s^2=v*(v-u))

#print axioms impossible
end ThreePrimeResidual.AuditDescent
