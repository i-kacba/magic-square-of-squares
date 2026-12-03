import MagicSquareResearch.EFEPhaseFibers

/-! Small integer exclusions for the Runge face congruences. -/
namespace ThreePrimeResidual.EFERunge.ACFibers

theorem odd_prime_norm_ge_five {p : ℕ} (hp : p.Prime) (po : p%2=1)
    {a : G} (na : normZ a=p) : 5 ≤ p := by
  by_contra! h
  have ge := hp.two_le
  have e : p=3 := by omega
  have squared (n : ℤ) : n^2%4=0 ∨ n^2%4=1 := by
    have H : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
    rw [pow_two,Int.mul_emod]
    rcases H with H|H|H|H <;> norm_num [H]
  change a.re^2+a.im^2=(p:ℤ) at na
  have E : a.re^2+a.im^2=3 := by simpa [e] using na
  have R := congrArg (fun z : ℤ => z%4) E
  rw [Int.add_emod] at R
  rcases squared a.re with x|x <;> rcases squared a.im with y|y <;> norm_num [x,y] at R

private theorem natAbs_bound {m : ℤ} {B : ℕ} (h : |m| ≤ (B:ℤ)) : m.natAbs ≤ B := by
  rw [←Int.natCast_natAbs] at h
  exact_mod_cast h

private theorem p_le_of_integer_dvd {p B : ℕ} {m : ℤ}
    (d : (p:ℤ)^2 ∣ m) (nz : m ≠ 0) (bound : m.natAbs ≤ B^2) : p ≤ B := by
  have D : p^2 ∣ m.natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr d
  have L : p^2 ≤ B^2 := (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) D).trans bound
  exact (pow_le_pow_iff_left₀ (Nat.zero_le p) (Nat.zero_le B) (by decide : 2 ≠ 0)).mp L

def realAResidue (k : ℤ) : Prop :=
  k % 64 = 22 ∨ k % 64 = 42 ∨ k % 64 = 2 ∨ k % 64 = 62 ∨ k % 16 = 0

def imaginaryAResidue (k : ℤ) : Prop :=
  k % 16 = 0 ∨ k = 2 ∨ k = -2 ∨ k = 6 ∨ k = -6

private instance (k : ℤ) : Decidable (realAResidue k) := by
  unfold realAResidue
  infer_instance

private instance (k : ℤ) : Decidable (imaginaryAResidue k) := by
  unfold imaginaryAResidue
  infer_instance

private def boundedValue (n : ℕ) (i : Fin (2*n+1)) : ℤ := (i.val : ℤ) - n

private theorem exists_boundedValue {n : ℕ} {k : ℤ} (h : |k| ≤ (n:ℤ)) :
    ∃ i : Fin (2*n+1), boundedValue n i = k := by
  have b := abs_le.mp h
  let i := (k+(n:ℤ)).toNat
  have ni : 0 ≤ k+(n:ℤ) := by omega
  have cast : (i:ℤ) = k+(n:ℤ) := Int.toNat_of_nonneg ni
  have bound : i < 2*n+1 := by omega
  exact ⟨⟨i,bound⟩,by simp [boundedValue,cast]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem tableAReal :
    ∀ i : Fin (2*62+1), realAResidue (boundedValue 62 i) →
    ∀ p : Fin 64, 5 ≤ p.val → p.val.Prime →
      ¬ (p.val:ℤ)^2 ∣ (boundedValue 62 i)^2+4 := by
  decide +kernel

theorem real_A_impossible {p : ℕ} (hp : p.Prime) (p5 : 5 ≤ p) {k : ℤ}
    (bound : |k| ≤ 62) (cong : realAResidue k) (d : (p:ℤ)^2 ∣ k^2+4) : False := by
  have U : k^2 ≤ 62^2 := by
    rw [←sq_abs k]
    exact (sq_le_sq₀ (abs_nonneg _) (by decide : (0:ℤ)≤62)).mpr bound
  norm_num at U
  have p63 := p_le_of_integer_dvd (B:=63) d (by positivity)
    (natAbs_bound (by rw [abs_of_nonneg (by positivity)]; norm_num; omega))
  obtain ⟨i,hi⟩ := exists_boundedValue bound
  rw [←hi] at cong d
  exact tableAReal i cong ⟨p,by omega⟩ p5 hp d

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem tableAImag :
    ∀ i : Fin (2*50+1), imaginaryAResidue (boundedValue 50 i) →
    ∀ p : Fin 51, 5 ≤ p.val → p.val.Prime →
      ¬ (p.val:ℤ)^2 ∣ (boundedValue 50 i)^2-144 := by
  decide +kernel

theorem imaginary_A_impossible {p : ℕ} (hp : p.Prime) (p5 : 5 ≤ p) {k : ℤ}
    (bound : |k| ≤ 50) (cong : imaginaryAResidue k) (d : (p:ℤ)^2 ∣ k^2-144) :
    False := by
  have nz : k^2-144 ≠ 0 := by
    intro eq
    have fac : (k-12)*(k+12)=0 := by linear_combination eq
    rcases mul_eq_zero.mp fac with e|e
    · have h : k=12 := by omega
      subst k
      exact (by decide : ¬ imaginaryAResidue 12) cong
    · have h : k= -12 := by omega
      subst k
      exact (by decide : ¬ imaginaryAResidue (-12)) cong
  have U : k^2 ≤ 50^2 := by
    rw [←sq_abs k]
    exact (sq_le_sq₀ (abs_nonneg _) (by decide : (0:ℤ)≤50)).mpr bound
  norm_num at U
  have K : 0 ≤ k^2 := sq_nonneg k
  have b : (k^2-144).natAbs ≤ 50^2 := natAbs_bound (abs_le.mpr (by norm_num; omega))
  have le := p_le_of_integer_dvd d nz b
  obtain ⟨i,hi⟩ := exists_boundedValue bound
  rw [←hi] at cong d
  exact tableAImag i cong ⟨p,by omega⟩ p5 hp d

set_option maxRecDepth 8192 in
private theorem tableC :
    ∀ i : Fin (2*8+1), ∀ p : Fin 10, 5 ≤ p.val →
      (¬ (p.val:ℤ)^2 ∣ (boundedValue 8 i)^2-2) ∧
      (¬ (p.val:ℤ)^2 ∣ (boundedValue 8 i)^2+2) := by
  decide +kernel

theorem C_impossible {p : ℕ} (p5 : 5 ≤ p) {k : ℤ} (bound : |k| ≤ 8)
    (d : (p:ℤ)^2 ∣ k^2-2 ∨ (p:ℤ)^2 ∣ k^2+2) : False := by
  obtain ⟨i,hi⟩ := exists_boundedValue bound
  have U : k^2 ≤ 8^2 := by
    rw [←sq_abs k]
    exact (sq_le_sq₀ (abs_nonneg _) (by decide : (0:ℤ)≤8)).mpr bound
  have nzMinus : k^2-2 ≠ 0 := by
    intro e
    by_cases h : |k| ≤ 1
    · have b : k^2 ≤ 1 := by
        rw [←sq_abs k]
        simpa using (sq_le_sq₀ (abs_nonneg k) (by decide : (0:ℤ)≤1)).mpr h
      omega
    · have h' : (2:ℤ) ≤ |k| := by omega
      have b : 4 ≤ k^2 := by
        rw [←sq_abs k]
        exact (sq_le_sq₀ (by decide : (0:ℤ)≤2) (abs_nonneg k)).mpr h'
      omega
  have p9 (m : ℤ) (hm : m≠0) (db : (p:ℤ)^2 ∣ m) (b : |m| ≤ 66) : p ≤ 9 :=
    p_le_of_integer_dvd (B:=9) db hm (natAbs_bound (by norm_num; omega))
  norm_num at U
  have K : 0 ≤ k^2 := sq_nonneg k
  rcases d with d|d
  · have le := p9 _ nzMinus d (abs_le.mpr (by omega))
    rw [←hi] at d
    exact (tableC i ⟨p,by omega⟩ p5).1 d
  · have le := p9 _ (by positivity) d (abs_le.mpr (by omega))
    rw [←hi] at d
    exact (tableC i ⟨p,by omega⟩ p5).2 d

#print axioms real_A_impossible
#print axioms imaginary_A_impossible
#print axioms C_impossible
end ThreePrimeResidual.EFERunge.ACFibers
