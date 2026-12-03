import MagicSquareResearch.Circle34225OtherTwists
import MagicSquareResearch.Circle34225Factors

/-! Primitive squareclasses of complementary quadratic factors. -/
namespace Circle34225Other
open MagicSquareCircleVariableSplit
open Circle34225 (L)

private theorem abs_root {z : ℤ} (pos : 0<z) :
    ∃ c : ℕ, Squarefree c ∧ ∃ q : ℤ, z=c*q^2 := by
  obtain ⟨c,q,_,_,eq,sf⟩ := Nat.sq_mul_squarefree_of_pos (n:=z.natAbs) (Int.natAbs_pos.mpr pos.ne')
  refine ⟨c,sf,q,?_⟩
  have H := congrArg (fun x : ℕ => (x:ℤ)) eq
  simpa [Int.natCast_natAbs,abs_of_pos pos,mul_comm] using H.symm

def third (k j : ℕ) := (k/k.gcd j)*(j/k.gcd j)

theorem third_eq {k j l : ℕ} (ks : Squarefree k) (js : Squarefree j)
    (ls : Squarefree l) (sq : IsSquare (k*j*l)) : l=third k j := by
  let g := k.gcd j
  have gp : 0<g := Nat.gcd_pos_of_pos_left j (Nat.pos_of_ne_zero ks.ne_zero)
  have a : k/g*g=k := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have b : j/g*g=j := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have ts : Squarefree (third k j) := squarefree_mul_iff.mpr ⟨Nat.coprime_iff_isRelPrime.mp
    (Nat.coprime_div_gcd_div_gcd gp),ks.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)),
    js.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right ..))⟩
  have H : k*j*l=third k j*l*g^2 := by
    change k*j*l=(k/g*(j/g))*l*g^2
    calc _ = (k/g*g)*(j/g*g)*l := by rw [a,b]
         _ = _ := by ring
  have sq' : IsSquare (third k j*l) := by
    apply Rat.isSquare_natCast_iff.mp
    obtain ⟨w,W⟩ := sq.exists_sq
    have H' : ((third k j*l:ℕ):ℚ)*(g:ℚ)^2=(w:ℚ)^2 := by exact_mod_cast H.symm.trans W
    refine (isSquare_iff_exists_sq _).mpr ⟨(w:ℚ)/g,?_⟩
    rw [div_pow,eq_div_iff (pow_ne_zero _ (by exact_mod_cast gp.ne' : (g:ℚ)≠0))]
    exact H'
  have divides {u v : ℕ} (us : Squarefree u) (S : IsSquare (u*v)) : u∣v := by
    obtain ⟨r,R⟩ := S.exists_sq
    obtain ⟨t,P⟩ := us.isRadical 2 r (R ▸ dvd_mul_right u v)
    refine ⟨t^2,?_⟩
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero us.ne_zero)
    rw [R,P]; ring
  exact Nat.dvd_antisymm (divides ls (mul_comm l _ ▸ sq')) (divides ts sq')

private theorem support_div {x y d K e : ℕ} (sf : Squarefree x) (sx : IsSquare (d*x*y))
    {m n P Q r s : ℤ} (cp : IsCoprime m n) (eq : P=x*r^2 ∧ Q=y*s^2)
    (det : ∀ p : ℤ, p∣P → p∣Q → p∣(K:ℤ)*m^e ∧ p∣(K:ℤ)*n^e) : x∣d*K := by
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
      suffices v : p∣d*K by simpa using v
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
        obtain ⟨M,N⟩ := det p (eq.1 ▸ dvd_mul_of_dvd_left px _) (eq.2 ▸ dvd_mul_of_dvd_left py' _)
        apply dvd_mul_of_dvd_right
        by_contra hn
        have hni : ¬(p:ℤ)∣(K:ℤ) := by exact_mod_cast hn
        have pr := Nat.prime_iff_prime_int.mp hp
        have hu := cp.isUnit_of_dvd' (pr.dvd_of_dvd_pow ((pr.dvd_mul.mp M).resolve_left hni))
          (pr.dvd_of_dvd_pow ((pr.dvd_mul.mp N).resolve_left hni))
        exact hp.not_dvd_one (by exact_mod_cast (isUnit_iff_dvd_one.mp hu))




theorem pair_cores {P Q m n : ℤ} {d K e : ℕ} (cp : IsCoprime m n)
    (sd : Squarefree d) (p : 0<P) (q : 0<Q) (sq : IsSquare ((d:ℤ)*(P*Q)))
    (det : ∀ v : ℤ, v∣P → v∣Q → v∣(K:ℤ)*m^e ∧ v∣(K:ℤ)*n^e) :
    ∃ k : ℕ, Squarefree k ∧ k∣d*K ∧ ∃ r s : ℤ, P=k*r^2 ∧ Q=third d k*s^2 := by
  obtain ⟨k,ks,r,R⟩ := abs_root p
  obtain ⟨j,js,s,S⟩ := abs_root q
  obtain ⟨u,U⟩ := sq.exists_sq
  have nrs : r*s≠0 := by
    intro z; rcases mul_eq_zero.mp z with h|h
    · simp [R,h] at p
    · simp [S,h] at q
  have H : ((d:ℤ)*k*j)*(r*s)^2=u^2 := by rw [R,S] at U; linear_combination U
  have sk : IsSquare (d*k*j) := by
    apply Rat.isSquare_natCast_iff.mp
    refine (isSquare_iff_exists_sq _).mpr ⟨(u:ℚ)/((r:ℚ)*s),?_⟩
    rw [div_pow,eq_div_iff (pow_ne_zero _ (by exact_mod_cast nrs))]
    exact_mod_cast H
  exact ⟨k,ks,support_div ks sk cp ⟨R,S⟩ det,r,s,R,third_eq sd ks js sk ▸ S⟩

private theorem det_pair {a b m n : ℤ} {K : ℕ} (D : a^4-b^4=(K:ℤ))
    (p : ℤ) (A : p∣L a b m n) (B : p∣L b a m n) :
    p∣(K:ℤ)*m^2 ∧ p∣(K:ℤ)*n^2 := by
  obtain ⟨i,I⟩ := A
  obtain ⟨j,J⟩ := B
  rw [←D]
  exact ⟨⟨a^2*i-b^2*j,by unfold L at *; linear_combination a^2*I-b^2*J⟩,
    ⟨b^2*i-a^2*j,by unfold L at *; linear_combination b^2*I-a^2*J⟩⟩

structure Row (d k l : ℕ) (m n : ℤ) : Prop where
  roots : ∃ U V R S : ℤ, L 11 8 m n=k*U^2 ∧ L 8 11 m n=third d k*V^2 ∧
    L 19 3 m n=l*R^2 ∧ L 3 19 m n=third d l*S^2

theorem factors {m n : ℤ} {d : ℕ} (cp : IsCoprime m n) (sd : Squarefree d)
    (j : Joint d m n) (pos : 0<L 3 19 m n) :
    ∃ k l : ℕ, Squarefree k ∧ Squarefree l ∧ k∣d*10545 ∧ l∣d*130240 ∧ Row d k l m n := by
  have sq1 : IsSquare ((d:ℤ)*(L 11 8 m n*L 8 11 m n)) := by
    convert j.1 using 1; unfold quartic L; ring
  have sq2 : IsSquare ((d:ℤ)*(L 19 3 m n*L 3 19 m n)) := by
    convert j.2 using 1; unfold partner quartic L; ring
  obtain ⟨k,ks,dk,u,v,U,V⟩ := pair_cores (d:=d) (m:=m) (n:=n) cp sd
    (by unfold L at *; nlinarith only [pos,sq_nonneg n] : 0<L 11 8 m n)
    (by unfold L at *; nlinarith only [pos,sq_nonneg n] : 0<L 8 11 m n) sq1 (det_pair (by decide : (11:ℤ)^4-8^4=10545))
  obtain ⟨l,ls,dl,r,s,R,S⟩ := pair_cores (d:=d) (m:=m) (n:=n) cp sd
    (by unfold L at *; nlinarith only [pos,sq_nonneg n] : 0<L 19 3 m n)
    pos sq2 (det_pair (by decide : (19:ℤ)^4-3^4=130240))
  exact ⟨k,l,ks,ls,dk,dl,⟨u,v,r,s,U,V,R,S⟩⟩

end Circle34225Other
