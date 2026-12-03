import MagicSquareResearch.Circle34225Twists

/-! The two secondary factors share one projective parameter and one twist. -/
namespace Circle34225
open MagicSquareCircleVariableSplit
open MagicSquareCircle289Twist (products mem_products)

def L {R : Type*} [CommRing R] (a b m n : R) := (a*m)^2-(b*n)^2

private theorem abs_root {z : ℤ} (pos : 0<z) :
    ∃ c : ℕ, Squarefree c ∧ ∃ q : ℤ, z=c*q^2 := by
  obtain ⟨c,q,_,_,eq,sf⟩ := Nat.sq_mul_squarefree_of_pos (n:=z.natAbs) (Int.natAbs_pos.mpr pos.ne')
  refine ⟨c,sf,q,?_⟩
  have H := congrArg (fun x : ℕ => (x:ℤ)) eq
  simpa [Int.natCast_natAbs,abs_of_pos pos,mul_comm] using H.symm

private theorem support_div {x y d : ℕ} (sf : Squarefree x) (sx : IsSquare (d*x*y))
    {m n r s : ℤ} (cp : IsCoprime m n)
    (A : (L 17 9 m n=x*r^2 ∧ L 9 17 m n=y*s^2) ∨ (L 9 17 m n=x*r^2 ∧ L 17 9 m n=y*s^2)) :
    x ∣ d*(208*370) := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr
  intro p k hp hd
  cases k with
  | zero => simp
  | succ k =>
    cases k with
    | succ k =>
      exact False.elim (Nat.squarefree_iff_prime_squarefree.mp sf p hp
        (by simpa [pow_two] using ((pow_dvd_pow p (by omega : 2≤k+1+1)).trans hd)))
    | zero =>
      have pdx : p∣x := by simpa using hd
      suffices v : p∣d*(208*370) by simpa using v
      by_cases pd : p∣d
      · exact dvd_mul_of_dvd_left pd _
      · obtain ⟨q,hq⟩ := sx.exists_sq
        have dx : x∣q := sf.isRadical 2 q (hq ▸ dvd_mul_of_dvd_left (dvd_mul_left x d) y)
        obtain ⟨a,ha⟩ := dx
        have dy : d*y=x*a^2 := by
          apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero sf.ne_zero)
          rw [ha] at hq; linear_combination hq
        have py := (hp.dvd_mul.mp (show p∣d*y by rw [dy]; exact dvd_mul_of_dvd_left pdx _)).resolve_left pd
        have px : (p:ℤ)∣(x:ℤ) := by exact_mod_cast pdx
        have py' : (p:ℤ)∣(y:ℤ) := by exact_mod_cast py
        have both : (p:ℤ)∣L 17 9 m n ∧ (p:ℤ)∣L 9 17 m n := by
          rcases A with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
          · exact ⟨dvd_mul_of_dvd_left px _,dvd_mul_of_dvd_left py' _⟩
          · exact ⟨dvd_mul_of_dvd_left py' _,dvd_mul_of_dvd_left px _⟩
        obtain ⟨i,I⟩ := both.1
        obtain ⟨j,J⟩ := both.2
        have M : (p:ℤ) ∣ (208*370)*m^2 := ⟨289*i-81*j,by unfold L at *; linear_combination 289*I-81*J⟩
        have N : (p:ℤ) ∣ (208*370)*n^2 := ⟨81*i-289*j,by unfold L at *; linear_combination 81*I-289*J⟩
        apply dvd_mul_of_dvd_right
        by_contra hn
        have hni : ¬(p:ℤ)∣(208*370:ℤ) := by exact_mod_cast hn
        have pr := Nat.prime_iff_prime_int.mp hp
        have hu := cp.isUnit_of_dvd' (pr.dvd_of_dvd_pow ((pr.dvd_mul.mp M).resolve_left hni))
          (pr.dvd_of_dvd_pow ((pr.dvd_mul.mp N).resolve_left hni))
        exact hp.not_dvd_one (by exact_mod_cast (isUnit_iff_dvd_one.mp hu))


structure SecondaryRow (d e f : ℕ) : Prop where
  has_coordinates : ∃ m n r s q : ℤ, IsCoprime m n ∧
    d*(L 13 4 m n*L 4 13 m n)=q^2 ∧ L 17 9 m n=e*r^2 ∧ L 9 17 m n=f*s^2

theorem factors {m n : ℤ} {d : ℕ} (cp : IsCoprime m n) (j : Joint d m n)
    (p : 0<L 17 9 m n) (q : 0<L 9 17 m n) :
    ∃ e f : ℕ, Squarefree e ∧ Squarefree f ∧ e∣d*(208*370) ∧ f∣d*(208*370) ∧
      IsSquare (d*e*f) ∧ SecondaryRow d e f ∧ ∃ r : ℤ, L 17 9 m n=e*r^2 := by
  obtain ⟨e,es,r,A⟩ := abs_root p
  obtain ⟨f,fs,s,B⟩ := abs_root q
  obtain ⟨k,K⟩ := j.2.exists_sq
  obtain ⟨t,T⟩ := j.1.exists_sq
  have W : L 17 9 m n * L 9 17 m n = partner 4 13 m n := by unfold L partner quartic; ring
  have P : d*(L 13 4 m n*L 4 13 m n)=t^2 := by unfold L quartic at *; linear_combination T
  have h : IsSquare (d*e*f) := by
    apply Rat.isSquare_natCast_iff.mp
    refine (isSquare_iff_exists_sq _).mpr ⟨(k:ℚ)/((r:ℚ)*s),?_⟩
    have ne : r*s≠0 := by
      intro z; rcases mul_eq_zero.mp z with z|z
      · simp [A,z] at p
      · simp [B,z] at q
    have H : ((d:ℤ)*e*f)*(r*s)^2=k^2 := by rw [←W,A,B] at K; linear_combination K
    rw [div_pow,eq_div_iff (pow_ne_zero _ (by exact_mod_cast ne : (r:ℚ)*s≠0))]
    exact_mod_cast H
  exact ⟨e,f,es,fs,support_div es h cp (Or.inl ⟨A,B⟩),
    support_div fs (by simpa [mul_assoc,mul_comm,mul_left_comm] using h) cp (Or.inr ⟨B,A⟩),
    h,⟨m,n,r,s,t,cp,P,A,B⟩,r,A⟩

end Circle34225
