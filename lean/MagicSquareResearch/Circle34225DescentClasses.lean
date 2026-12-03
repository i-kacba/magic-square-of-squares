import MagicSquareResearch.Circle34225DescentCoordinates

/-! Full ordinary 2-descent: two possible squareclass triples on each upper component. -/
namespace Circle34225.Descent
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
open MagicSquareCircle289Twist (products mem_products)

private def K (p : List ℕ) := [3,13,17,257]++p
private def J (p : List ℕ) := [2,3,7,17]++p
private def Ls (p : List ℕ) := [2,7,13,257]++p

private theorem member {n C : ℕ} {ps : List ℕ} (hs : Squarefree n) (dv : n∣C)
    (hp : ∀ p ∈ ps, Nat.Prime p) (h : C ∣ ps.prod^6) : n∈products ps :=
  mem_products hp ((hs.dvd_pow_iff_dvd (by decide : (6:ℕ)≠0)).mp (dv.trans h))

def Classes (d x k j l : ℚ) : Prop :=
  ∃ p q r : ℚ, x=k*p^2 ∧ x-44217*d=j*q^2 ∧ x-43433*d=l*r^2

private def third (k j : ℕ) := (k/k.gcd j)*(j/k.gcd j)

private theorem third_eq {k j l : ℕ} (ks : Squarefree k) (js : Squarefree j)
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

private def check1 (k j l : ℕ) : Prop :=
  l∈products (Ls []) →
      possible (autoMasks 32 (-1)) (-1) k j l = true →
      possible (autoMasks 9 (-1)) (-1) k j l = true →
      possible (autoMasks 49 (-1)) (-1) k j l = true →
      possible (autoMasks 13 (-1)) (-1) k j l = true →
      possible (autoMasks 17 (-1)) (-1) k j l = true →
      possible (autoMasks 257 (-1)) (-1) k j l = true →
      (k=1 ∧ j=1 ∧ l=1) ∨ (k=4369 ∧ j=17 ∧ l=257)

private instance (k j l : ℕ) : Decidable (check1 k j l) := by unfold check1; infer_instance

private theorem rows1 {k j l : ℕ} (Hk : k∈products (K []))
    (Hj : j∈products (J [])) (Hl : l∈products (Ls []))
    (eq : l=third k j) (r : IntegralRow (-1) k j l) :
    (k=1 ∧ j=1 ∧ l=1) ∨ (k=4369 ∧ j=17 ∧ l=257) := by
  have E : ∀ k∈products (K []), ∀ j∈products (J []), check1 k j (third k j) := by decide +kernel
  subst l
  exact E k Hk j Hj Hl
    (small_sieve (p:=2) (e:=5) (by decide) (by decide) r)
    (small_sieve (p:=3) (e:=2) (by decide) (by decide) r)
    (small_sieve (p:=7) (e:=2) (by decide) (by decide) r)
    (small_sieve (p:=13) (e:=1) (by decide) (by decide) r)
    (small_sieve (p:=17) (e:=1) (by decide) (by decide) r)
    (small_sieve (p:=257) (e:=1) (by decide) (by decide) r)

private def check185 (k j l : ℕ) : Prop :=
  l∈products (Ls [5,37]) →
      possible (autoMasks 64 (-185)) (-185) k j l = true →
      possible (autoMasks 9 (-185)) (-185) k j l = true →
      possible (autoMasks 25 (-185)) (-185) k j l = true →
      possible (autoMasks 49 (-185)) (-185) k j l = true →
      possible (autoMasks 13 (-185)) (-185) k j l = true →
      possible (autoMasks 17 (-185)) (-185) k j l = true →
      possible (autoMasks 257 (-185)) (-185) k j l = true →
      possible (autoMasks 343 (-185)) (-185) k j l = true →
      (k=1 ∧ j=1 ∧ l=1) ∨ (k=4369 ∧ j=3145 ∧ l=47545)

private instance (k j l : ℕ) : Decidable (check185 k j l) := by unfold check185; infer_instance

private theorem rows185 {k j l : ℕ} (Hk : k∈products (K [5,37]))
    (Hj : j∈products (J [5,37])) (Hl : l∈products (Ls [5,37]))
    (eq : l=third k j) (r : IntegralRow (-185) k j l) :
    (k=1 ∧ j=1 ∧ l=1) ∨ (k=4369 ∧ j=3145 ∧ l=47545) := by
  have E : ∀ k∈products (K [5,37]), ∀ j∈products (J [5,37]), check185 k j (third k j) := by decide +kernel
  subst l
  exact E k Hk j Hj Hl
    (small_sieve (p:=2) (e:=6) (by decide) (by decide) r)
    (small_sieve (p:=3) (e:=2) (by decide) (by decide) r)
    (small_sieve (p:=5) (e:=2) (by decide) (by decide) r)
    (small_sieve (p:=7) (e:=2) (by decide) (by decide) r)
    (small_sieve (p:=13) (e:=1) (by decide) (by decide) r)
    (small_sieve (p:=17) (e:=1) (by decide) (by decide) r)
    (small_sieve (p:=257) (e:=1) (by decide) (by decide) r)
    (small_sieve (p:=7) (e:=3) (by decide) (by decide) r)

theorem classes {d u y : ℚ} (hd : Allowed d) (hu : Upper d u) (hy : Curve d u y) :
    Classes d u 1 1 1 ∨ Classes d u 4369 (-17*d) (-257*d) := by
  rcases hd with H|H <;> subst d
  · obtain ⟨k,j,l,ks,js,ls,kd,jd,ld,sq,r,p,q,t,hp,hq,ht⟩ := upper_coordinates (D:=-1) hu hy
    rcases rows1 (member ks kd (by decide +kernel) (by decide +kernel))
      (member js jd (by decide +kernel) (by decide +kernel))
      (member ls ld (by decide +kernel) (by decide +kernel)) (third_eq ks js ls sq) r with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact Or.inl ⟨p,q,t,hp,hq,ht⟩
    · exact Or.inr ⟨p,q,t,hp,by convert hq using 1 <;> norm_num,by convert ht using 1 <;> norm_num⟩
  · obtain ⟨k,j,l,ks,js,ls,kd,jd,ld,sq,r,p,q,t,hp,hq,ht⟩ := upper_coordinates (D:=-185) hu hy
    rcases rows185 (member ks kd (by decide +kernel) (by decide +kernel))
      (member js jd (by decide +kernel) (by decide +kernel))
      (member ls ld (by decide +kernel) (by decide +kernel)) (third_eq ks js ls sq) r with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact Or.inl ⟨p,q,t,hp,hq,ht⟩
    · exact Or.inr ⟨p,q,t,hp,by convert hq using 1 <;> norm_num,by convert ht using 1 <;> norm_num⟩

end Circle34225.Descent
