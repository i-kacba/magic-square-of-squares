import MagicSquareResearch.ThreePrimeResidualAuditStageOne

/-! Stage-one EEE exclusions using the original columns and both edge orders. -/
namespace ThreePrimeResidual.AuditStageOne

open ThreePrimeResidual Audit

private theorem not_dvd_pow_other {s t : ℕ} (hs : s.Prime) (ht : t.Prime) (ne : s ≠ t)
    (n : ℕ) : ¬ (s:ℤ) ∣ (t:ℤ)^n := by
  intro h
  have H : s ∣ t^n := by exact_mod_cast h
  exact ne ((Nat.prime_dvd_prime_iff_eq hs ht).mp (hs.dvd_of_dvd_pow H))

private theorem kill_square {s : ℕ} {a : G} (P : Component s a) {n : ℕ}
    (hn : 0 < n) : (P.f a ^ n)^2 = 0 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, P.kill, zero_pow hn.ne']

private theorem eee_core {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) (po : p%2=1) (qo : q%2=1) (ro : r%2=1)
    {a b c u v : G} (na : normZ a=(p:ℤ)) (nb : normZ b=(q:ℤ)) (nc : normZ c=(r:ℤ))
    (P : Component p a) (Q : Component q b) (R : Component r c)
    (ep : diff P.f u = 0 ∨ diff P.f v = 0)
    (eq : diff Q.f u = 0 ∨ diff Q.f v = 0)
    (er : diff R.f u = 0 ∨ diff R.f v = 0)
    (h : Layout (offset ((star a)^4*(star b)^2*(star c)^2))
      (offset ((star a)^4*(star b)^2*c^2)) (offset u) (offset v)) : False := by
  let A := (star a)^4*(star b)^2
  let X := (star c)^2
  have PX : IsUnit (P.f A) := by
    simpa [A] using (P.other.pow 4).mul ((norm_units hp hq pq nb P.f).2.pow 2)
  have QX : IsUnit (Q.f A) := by
    simpa [A] using ((norm_units hq hp pq.symm na Q.f).2.pow 4).mul (Q.other.pow 2)
  have killP : P.f (star A)^2 = 0 := by
    simp [A,star_mul,star_pow,map_pow,map_mul,mul_pow,kill_square P (by decide : 0 < 4)]
  have killQ : Q.f (star A)^2 = 0 := by
    simp [A,star_mul,star_pow,map_pow,map_mul,mul_pow,kill_square Q (by decide : 0 < 2)]
  have normX : normZ X = (r:ℤ)^2 := by simp [X,normZ_pow,normZ_star,nc]
  obtain ⟨R'⟩ := component hr ro (show normZ (star c) = (r:ℤ) by simpa [normZ_star] using nc)
  have axesX : (X^2).re ≠ 0 ∧ (X^2).im ≠ 0 := by
    simpa [X] using axes_of_factor hr (w := 1) R' 2 (by decide) (by simp)
  have orient0 : (star a)^4*(star b)^2*(star c)^2=A*X ∨
      star ((star a)^4*(star b)^2*(star c)^2)=A*X := Or.inl rfl
  have orient1 : (star a)^4*(star b)^2*c^2=A*star X ∨
      star ((star a)^4*(star b)^2*c^2)=A*star X :=
    Or.inl (by simp [A,X,star_pow])
  have bp := edge_bound hp po P.f h orient0 orient1 ep killP PX
    (by rw [normX]; exact not_dvd_pow_other hp hr pr 2) axesX
  have bq := edge_bound hq qo Q.f h orient0 orient1 eq killQ QX
    (by rw [normX]; exact not_dvd_pow_other hq hr qr 2) axesX
  have ar0 : (star a)^4*(star b)^2*(star c)^2=X*A ∨
      star ((star a)^4*(star b)^2*(star c)^2)=X*A := Or.inl (mul_comm A X)
  have ar1 : (star a)^4*(star b)^2*c^2=X*star A ∨
      star ((star a)^4*(star b)^2*c^2)=X*star A :=
    Or.inr (by simp [A,X,star_mul,star_pow] <;> ring)
  have normA : normZ A = (p:ℤ)^4*(q:ℤ)^2 := by simp [A,normZ_mul,normZ_pow,normZ_star,na,nb]
  obtain ⟨P'⟩ := component hp po (show normZ (star a) = (p:ℤ) by simpa [normZ_star] using na)
  have axesA : (A^2).re ≠ 0 ∧ (A^2).im ≠ 0 := by
    apply axes_of_factor hp P' 4 (by decide)
    simpa [star_pow] using (norm_units hp hq pq nb P'.f).1.pow 2
  have br := edge_bound hr ro R.f h ar0 ar1 er
    (by simpa [X,star_pow] using kill_square R (by decide : 0 < 2))
    (by simpa [X] using R.other.pow 2)
    (by
      rw [normA]
      exact fun hd => ((Nat.prime_iff_prime_int.mp hr).dvd_mul.mp hd).elim
        (not_dvd_pow_other hr hp pr.symm 4) (not_dvd_pow_other hr hq qr.symm 2)) axesA
  rw [normX] at bp bq
  rw [normA] at br
  have qpos : (0:ℤ)<q := by exact_mod_cast hq.pos
  have rpos : (0:ℤ)<r := by exact_mod_cast hr.pos
  have small : (r:ℤ)^2 < 4*(q:ℤ)^2 := by
    have H := mul_lt_mul_of_pos_right bp (show (0:ℤ)<2*(q:ℤ)^2 by positivity)
    have J : (r:ℤ)^2*((r:ℤ)^2) < (r:ℤ)^2*(4*(q:ℤ)^2) := by
      nlinarith only [H,br]
    exact lt_of_mul_lt_mul_left J (sq_nonneg _)
  have smallq : (q:ℤ)^2 < 8 := by
    have J : (q:ℤ)^2*((q:ℤ)^2) < (q:ℤ)^2*8 := by nlinarith only [bq,small]
    exact lt_of_mul_lt_mul_left J (sq_nonneg _)
  have q3 : (3:ℤ)≤q := by
    have := hq.two_le
    exact_mod_cast (show 3≤q by omega)
  nlinarith only [smallq,mul_self_le_mul_self (show (0:ℤ)≤3 by decide) q3]


/-- The four EEE names first excluded in stage one of the pinned ledger. -/
def stageOneEEE : List (ℕ × String) := [
  (1905,"I2:0000/00*1/010*"),
  (1907,"I2:0000/00*1/01*0"),
  (1987,"I2:0000/001*/010*"),
  (1989,"I2:0000/01*0/001*")]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem eee_no_layout {k : ℕ} {name : String} (row : (k,name) ∈ stageOneEEE)
    {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) (po : p%2=1) (qo : q%2=1) (ro : r%2=1)
    {a b c : G} (na : normZ a=(p:ℤ)) (nb : normZ b=(q:ℤ)) (nc : normZ c=(r:ℤ)) :
    let w := fun j => namedWord name a b c j
    ¬ Layout (offset (w 0)) (offset (w 1)) (offset (w 2)) (offset (w 3)) := by
  dsimp only
  intro h
  obtain ⟨P⟩ := component hp po na
  obtain ⟨Q⟩ := component hq qo nb
  obtain ⟨R⟩ := component hr ro nc
  simp only [stageOneEEE,List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at row
  rcases row with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have weights : namedWeights "I2:0000/00*1/010*" = ![![-2,-2,-1,-2],![-1,-1,0,1],![-1,1,-1,0]] := by
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    have H0 : namedWord "I2:0000/00*1/010*" a b c 0 =
        (star a)^4*(star b)^2*(star c)^2 := by
      norm_num [namedWord,weights,factor,Int.toNat,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring
    have H1 : namedWord "I2:0000/00*1/010*" a b c 1 =
        (star a)^4*(star b)^2*c^2 := by
      norm_num [namedWord,weights,factor,Int.toNat,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring
    rw [H0,H1] at h
    apply eee_core hp hq hr pq pr qr po qo ro na nb nc P Q R _ _ _ h
    · left
      norm_num [namedWord,weights,factor,Int.toNat,Matrix.cons_val_two,Matrix.cons_val_three,diff,star_mul,star_pow,map_mul,map_pow,mul_pow,
        P.kill,kill_square P (by decide : 0<3)]
    · left
      norm_num [namedWord,weights,factor,Int.toNat,Matrix.cons_val_two,Matrix.cons_val_three,diff,star_mul,star_pow,map_mul,map_pow,mul_pow,
        Q.kill]
    · right
      norm_num [namedWord,weights,factor,Int.toNat,Matrix.cons_val_two,Matrix.cons_val_three,diff,star_mul,star_pow,map_mul,map_pow,mul_pow,
        R.kill]
  · have weights : namedWeights "I2:0000/00*1/01*0" = ![![-2,-2,-1,-2],![-1,-1,0,1],![-1,1,0,-1]] := by
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    have H0 : namedWord "I2:0000/00*1/01*0" a b c 0 =
        (star a)^4*(star b)^2*(star c)^2 := by
      norm_num [namedWord,weights,factor,Int.toNat,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring
    have H1 : namedWord "I2:0000/00*1/01*0" a b c 1 =
        (star a)^4*(star b)^2*c^2 := by
      norm_num [namedWord,weights,factor,Int.toNat,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring
    rw [H0,H1] at h
    apply eee_core hp hq hr pq pr qr po qo ro na nb nc P Q R _ _ _ h
    · left
      norm_num [namedWord,weights,factor,Int.toNat,Matrix.cons_val_two,Matrix.cons_val_three,diff,star_mul,star_pow,map_mul,map_pow,mul_pow,
        P.kill,kill_square P (by decide : 0<3)]
    · left
      norm_num [namedWord,weights,factor,Int.toNat,Matrix.cons_val_two,Matrix.cons_val_three,diff,star_mul,star_pow,map_mul,map_pow,mul_pow,
        Q.kill]
    · left
      norm_num [namedWord,weights,factor,Int.toNat,Matrix.cons_val_two,Matrix.cons_val_three,diff,star_mul,star_pow,map_mul,map_pow,mul_pow,
        R.kill]
  · have weights : namedWeights "I2:0000/001*/010*" = ![![-2,-2,-1,-2],![-1,-1,1,0],![-1,1,-1,0]] := by
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    have H0 : namedWord "I2:0000/001*/010*" a b c 0 =
        (star a)^4*(star b)^2*(star c)^2 := by
      norm_num [namedWord,weights,factor,Int.toNat,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring
    have H1 : namedWord "I2:0000/001*/010*" a b c 1 =
        (star a)^4*(star b)^2*c^2 := by
      norm_num [namedWord,weights,factor,Int.toNat,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring
    rw [H0,H1] at h
    apply eee_core hp hq hr pq pr qr po qo ro na nb nc P Q R _ _ _ h
    · left
      norm_num [namedWord,weights,factor,Int.toNat,Matrix.cons_val_two,Matrix.cons_val_three,diff,star_mul,star_pow,map_mul,map_pow,mul_pow,
        P.kill,kill_square P (by decide : 0<3)]
    · right
      norm_num [namedWord,weights,factor,Int.toNat,Matrix.cons_val_two,Matrix.cons_val_three,diff,star_mul,star_pow,map_mul,map_pow,mul_pow,
        Q.kill]
    · right
      norm_num [namedWord,weights,factor,Int.toNat,Matrix.cons_val_two,Matrix.cons_val_three,diff,star_mul,star_pow,map_mul,map_pow,mul_pow,
        R.kill]
  · have weights : namedWeights "I2:0000/01*0/001*" = ![![-2,-2,-1,-2],![-1,1,0,-1],![-1,-1,1,0]] := by
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    have H0 : namedWord "I2:0000/01*0/001*" a b c 0 =
        (star a)^4*(star c)^2*(star b)^2 := by
      norm_num [namedWord,weights,factor,Int.toNat,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring
    have H1 : namedWord "I2:0000/01*0/001*" a b c 1 =
        (star a)^4*(star c)^2*b^2 := by
      norm_num [namedWord,weights,factor,Int.toNat,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring
    rw [H0,H1] at h
    apply eee_core hp hr hq pr pq qr.symm po ro qo na nc nb P R Q _ _ _ h
    · left
      norm_num [namedWord,weights,factor,Int.toNat,Matrix.cons_val_two,Matrix.cons_val_three,diff,star_mul,star_pow,map_mul,map_pow,mul_pow,
        P.kill,kill_square P (by decide : 0<3)]
    · right
      norm_num [namedWord,weights,factor,Int.toNat,Matrix.cons_val_two,Matrix.cons_val_three,diff,star_mul,star_pow,map_mul,map_pow,mul_pow,
        R.kill]
    · left
      norm_num [namedWord,weights,factor,Int.toNat,Matrix.cons_val_two,Matrix.cons_val_three,diff,star_mul,star_pow,map_mul,map_pow,mul_pow,
        Q.kill]

#print axioms eee_no_layout

end ThreePrimeResidual.AuditStageOne
