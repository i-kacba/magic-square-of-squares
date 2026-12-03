import MagicSquareResearch.ThreePrimeDoubleInteriorCore
import MagicSquareResearch.ThreePrimeDoubleInteriorFourSquares

/-! The two real branches force four different squares in progression. -/
namespace ThreePrimeResidual.DoubleInterior

private theorem broad_of_height {p q : ℕ} (hq : 0<q)
    (h : p^4 ≤ 2*q^2 ∨ p^4 ≤ 2*q^4) : p^4 ≤ 2*q^4 := by
  rcases h with low | high
  · have pq : q^2 ≤ q^4 := Nat.pow_le_pow_right (by omega) (by decide)
    exact low.trans (Nat.mul_le_mul_left 2 pq)
  · exact high

private theorem small_branch_impossible {p q : ℕ} (qgt : 2<q)
    (small : p^4≤2*q^2) (reverse : q^4≤2*p^4) : False := by
  have H := reverse.trans (Nat.mul_le_mul_left 2 small)
  have D : q^2*q^2 ≤ 4*q^2 := by
    calc
      _ = q^4 := by ring
      _ ≤ 2*(2*q^2) := H
      _ = _ := by ring
  have S := Nat.le_of_mul_le_mul_right D (by positivity)
  nlinarith

private theorem split_real {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p≠q)
    (po : p%2=1) {Q : G} (NQ : normZ Q=q)
    (d : (↑(p^2):ℤ) ∣ (Q^8).re) :
    (↑(p^2):ℤ) ∣ (Q^4).re-(Q^4).im ∨ (↑(p^2):ℤ) ∣ (Q^4).re+(Q^4).im := by
  let a := (Q^4).re
  let b := (Q^4).im
  have F : (Q^8).re = (a-b)*(a+b) := by
    rw [show Q^8=Q^4*Q^4 by ring, Zsqrtd.re_mul]
    change a*a + -1*b*b=(a-b)*(a+b)
    ring
  have nrm : a^2+b^2=(q:ℤ)^4 := (normZ_pow Q 4).trans (congrArg (·^4) NQ)
  have free : ¬ (p:ℤ) ∣ a^2+b^2 := by
    rw [nrm]
    intro H
    exact pq ((Nat.prime_dvd_prime_iff_eq hp hq).mp
      (by exact_mod_cast (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow H))
  have pr := Nat.prime_iff_prime_int.mp hp
  have two : ¬ (p:ℤ) ∣ 2 := by
    intro H
    have d := Int.le_of_dvd (by decide : (0:ℤ)<2) H
    have P : p = 2 := by
      have E : p≤2 := by exact_mod_cast d
      exact le_antisymm E hp.two_le
    subst p
    norm_num at po
  have cop : ¬ ((p:ℤ) ∣ a-b ∧ (p:ℤ) ∣ a+b) := by
    rintro ⟨u,v⟩
    have A : (p:ℤ) ∣ 2*a := by rw [show 2*a=(a+b)+(a-b) by ring]; exact dvd_add v u
    have B : (p:ℤ) ∣ 2*b := by rw [show 2*b=(a+b)-(a-b) by ring]; exact dvd_sub v u
    exact free (dvd_add (((pr.dvd_mul.mp A).resolve_left two).trans (dvd_pow_self _ (by decide : 2≠0)))
      (((pr.dvd_mul.mp B).resolve_left two).trans (dvd_pow_self _ (by decide : 2≠0))))
  have cancel {x y : ℤ} (ux : ¬(p:ℤ)∣x) (D : (↑(p^2):ℤ)∣x*y) :
      (↑(p^2):ℤ)∣y := by
    have E := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr D
    rw [Int.cast_mul] at E
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
      ((intUnit hp ux).mul_right_inj.mp (by simpa using E))
  rw [F] at d
  by_cases h : (p:ℤ) ∣ a-b
  · exact Or.inl (cancel (fun k => cop ⟨h,k⟩) (by rwa [mul_comm]))
  · exact Or.inr (cancel h d)

private theorem other_factor_square {p q : ℕ} {x y : ℤ}
    (xn : x≠0) (yn : y≠0) (d : (↑(p^2):ℤ)∣x)
    (h : x^2+y^2=2*(q:ℤ)^4) (rev : q^4≤2*p^4) :
    ∃ k : ℕ, (k:ℤ)^2+(p:ℤ)^4=2*(q:ℤ)^4 := by
  have revZ : (q:ℤ)^4≤2*(p:ℤ)^4 := by exact_mod_cast rev
  have bound : x^2 < 4*(p:ℤ)^4 := by nlinarith only [h,revZ,sq_pos_of_ne_zero yn]
  obtain ⟨m,M⟩ := d
  push_cast at M
  have m0 : m≠0 := by intro z; exact xn (by simp [M,z])
  have mlo : 0 < m.natAbs := Int.natAbs_pos.mpr m0
  have mhi : m.natAbs<2 := by
    by_contra! L
    have Lz : (2:ℤ) ≤ m.natAbs := by exact_mod_cast L
    have Lm : (2:ℤ)≤|m| := by simpa only [Int.natCast_natAbs] using Lz
    have Ls : (2:ℤ)^2≤|m|^2 := (sq_le_sq₀ (by decide) (abs_nonneg _)).mpr Lm
    rw [sq_abs] at Ls
    have C := mul_le_mul_of_nonneg_left Ls (show 0≤(p:ℤ)^4 by positivity)
    rw [M] at bound
    nlinarith only [C,bound]
  have E : m.natAbs=1 := by omega
  have Em : m^2=1 := by
    have S := congrArg (fun n : ℕ => (n:ℤ)^2) E
    simpa only [Int.natCast_natAbs,sq_abs,Nat.cast_one,one_pow] using S
  refine ⟨y.natAbs, ?_⟩
  rw [Int.natCast_natAbs,sq_abs]
  rw [M,mul_pow,←pow_mul,show 2*2=4 by decide,Em,mul_one] at h
  linarith

/-- At each prime the real-part factorization supplies the other endpoint
of the progression, once the reverse norm bound is imposed. -/
theorem square_endpoint {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p≠q)
    (po : p%2=1) (qo : q%2=1) {Q : G} (NQ : normZ Q=q)
    (d : (↑(p^2):ℤ)∣(Q^8).re) (rev : q^4≤2*p^4) :
    ∃ k : ℕ, (k:ℤ)^2+(p:ℤ)^4=2*(q:ℤ)^4 := by
  let a := (Q^4).re
  let b := (Q^4).im
  have nz : (Q^8).re≠0 := (EFEComposite.pow_off_axes
    (by simpa using FullPrime.primitive_gaussian_power hq qo NQ 1)
    (by rw [NQ]; exact_mod_cast Nat.odd_iff.mpr qo)
    (by rw [NQ]; exact_mod_cast hq.one_lt) (by decide : 0<8)).1
  have K : (Q^8).re=(a-b)*(a+b) := by
    rw [show Q^8=Q^4*Q^4 by ring,Zsqrtd.re_mul]
    change a*a + -1*b*b=(a-b)*(a+b)
    ring
  have ns : a^2+b^2=(q:ℤ)^4 := (normZ_pow Q 4).trans (congrArg (·^4) NQ)
  have SS : (a-b)^2+(a+b)^2=2*(q:ℤ)^4 := by linear_combination 2*ns
  have N₁ := left_ne_zero_of_mul (K ▸ nz)
  have N₂ := right_ne_zero_of_mul (K ▸ nz)
  rcases split_real hp hq pq po NQ d with E | E
  · exact other_factor_square N₁ N₂ E SS rev
  · exact other_factor_square N₂ N₁ E (by rwa [add_comm]) rev

private theorem ordered_progression_false {p q w z : ℕ} (lt : p<q)
    (E : (w:ℤ)^2+(q:ℤ)^4=2*(p:ℤ)^4) (F : (z:ℤ)^2+(p:ℤ)^4=2*(q:ℤ)^4) :
    False := by
  have L := Nat.pow_lt_pow_left (n:=4) lt (by decide)
  let d := q^4-p^4
  have dp : 0<d := Nat.sub_pos_of_lt L
  have dz : (d:ℤ)=(q:ℤ)^4-(p:ℤ)^4 := by
    rw [show d=q^4-p^4 from rfl, Nat.cast_sub L.le]
    simp only [Nat.cast_pow]
  apply OMAErdos782.no_four_squares_ap (w:=w) (x:=p^2) (y:=q^2) (z:=z) dp
  · have H : ((p:ℤ)^2)^2=(w:ℤ)^2+(d:ℤ) := by
      rw [←pow_mul,dz]; norm_num
      linarith only [E]
    exact_mod_cast H
  · simpa only [←pow_mul, Nat.reduceMul, d] using (Nat.add_sub_of_le L.le).symm
  · have H : (z:ℤ)^2=((q:ℤ)^2)^2+(d:ℤ) := by
      rw [←pow_mul,dz]; norm_num
      linarith only [F]
    exact_mod_cast H

/-- The simultaneous shared-corner restrictions are impossible for distinct
odd prime norms, with no bound on either prime. -/
theorem restrictions_excluded {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p≠q)
    (po : p%2=1) (qo : q%2=1) {P Q : G} (NP : normZ P=p) (NQ : normZ Q=q)
    (A : CornerRestriction p Q) (B : CornerRestriction q P) : False := by
  have pgt : 2<p := by have := hp.two_le; omega
  have qgt : 2<q := by have := hq.two_le; omega
  have PA := branch_heights hp hq pq po qo NQ A
  have QB := branch_heights hq hp pq.symm qo po NP B
  have PH := broad_of_height hq.pos (PA.imp_right fun h => h.2.2)
  have QH := broad_of_height hp.pos (QB.imp_right fun h => h.2.2)
  obtain ⟨_,PD,_⟩ := PA.resolve_left (fun h => small_branch_impossible qgt h QH)
  obtain ⟨_,QD,_⟩ := QB.resolve_left (fun h => small_branch_impossible pgt h PH)
  obtain ⟨u,U⟩ := square_endpoint hp hq pq po qo NQ PD QH
  obtain ⟨v,V⟩ := square_endpoint hq hp pq.symm qo po NP QD PH
  rcases lt_or_gt_of_ne pq with L | L
  · exact ordered_progression_false L V U
  · exact ordered_progression_false L U V

#print axioms square_endpoint
#print axioms restrictions_excluded
end ThreePrimeResidual.DoubleInterior

