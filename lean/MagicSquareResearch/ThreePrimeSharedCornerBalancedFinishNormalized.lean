import MagicSquareResearch.ThreePrimeSharedCornerBalancedFinishLocal

/-! The shared corner leaves a Gaussian residual block of norm at most (pq)^3. -/
namespace ThreePrimeResidual.SharedCornerBalanced.Finish
open MagicSquareCenter
open SharedCornerBalanced (Fits norm_free power_free)

private theorem block_properties {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (pq : p≠q) (po : p%2=1) (qo : q%2=1) {P Q : G}
    (NP : normZ P=p) (NQ : normZ Q=q) {i j : ℕ} (hi : 0 < i) :
    Odd (normZ (P^i*Q^j)) ∧ 1 < normZ (P^i*Q^j) ∧ EFEComposite.Primitive (P^i*Q^j) := by
  have odP : Odd (p:ℤ) := by exact_mod_cast Nat.odd_iff.mpr po
  have odQ : Odd (q:ℤ) := by exact_mod_cast Nat.odd_iff.mpr qo
  have P1 : (1:ℤ)<p := by exact_mod_cast hp.one_lt
  have Q1 : (1:ℤ)<q := by exact_mod_cast hq.one_lt
  have primP := FullPrime.primitive_gaussian_power hp po NP i
  have primQ := FullPrime.primitive_gaussian_power hq qo NQ j
  refine ⟨?_,?_,EFEComposite.primitive_mul primP primQ ?_⟩
  · rw [normZ_mul,normZ_pow,normZ_pow,NP,NQ]
    exact odP.pow.mul odQ.pow
  · rw [normZ_mul,normZ_pow,normZ_pow,NP,NQ]
    exact one_lt_mul_of_lt_of_le (one_lt_pow₀ P1 hi.ne') (one_le_pow₀ Q1.le)
  · simpa only [normZ_pow,NP,NQ,Int.natAbs_pow,Int.natAbs_natCast] using
      (((Nat.coprime_primes hp hq).mpr pq).pow_left i).pow_right j

theorem normalized_excluded {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (po : p%2=1) (qo : q%2=1) (ro : r%2=1) (r5 : 5≤r)
    {P Q R : G} (NP : normZ P=p) (NQ : normZ Q=q) (NR : normZ R=r)
    {s t u v : Fin 4} (sc : s.val<2) (uc : u.val<2)
    (te : 2 ≤ t.val) (ve : 2 ≤ v.val) (us : u≠s) (vt : v≠t) {x y : ℤ}
    (dr : (↑(r^2):ℤ) ∣ directions x y t) (lo : 2*((p:ℤ)*(q:ℤ))^4<(r:ℤ)^4)
    {i j : ℕ} (hi : i=1 ∨ i=3) (hj : j=1 ∨ j=3)
    (Fs : Fits ((R^2*(P^i*Q^j))*star (P^(4-i)*Q^(4-j))) x y s)
    (Fu : Fits ((R^2*(P^i*Q^j))*(P^(4-i)*Q^(4-j))) x y u)
    (Fv : Fits (R^2*star ((P^i*Q^j)*(P^(4-i)*Q^(4-j)))) x y v) : False := by
  let T := P^i*Q^j
  let D := P^(4-i)*Q^(4-j)
  have UT (f : G →+* ZMod (r^2)) : IsUnit (f T) := by
    simp only [T,map_mul,map_pow]
    exact (((norm_units hr hp pr.symm NP f).1.pow i).mul
      ((norm_units hr hq qr.symm NQ f).1.pow j))
  have UD (f : G →+* ZMod (r^2)) : IsUnit (f D) := by
    simp only [D,map_mul,map_pow]
    exact (((norm_units hr hp pr.symm NP f).1.pow (4-i)).mul
      ((norm_units hr hq qr.symm NQ f).1.pow (4-j)))
  obtain ⟨f,es,eu,ev,Es,Eu,Ev,first,second⟩ :=
    r_comparisons hr ro (T:=T) (D:=D) NR UT sc uc te ve us vt dr Fs Fu Fv
  have PMD := corner_comparison Es Eu first
  have skew := coupled_edge Es Eu Ev (UD f) first second
  obtain ⟨oddD,oneD,primD⟩ := block_properties hp hq pq po qo NP NQ
    (i:=4-i) (j:=4-j) (by omega)
  obtain ⟨oddT,oneT,primT⟩ := block_properties hp hq pq po qo NP NQ
    (i:=i) (j:=j) (by omega)
  have axesD := EFEComposite.pow_off_axes primD oddD oneD (by decide : 0<2)
  have axesT := EFEComposite.pow_off_axes primT oddT oneT (by decide : 0<2)
  have free : ¬(r:ℤ)∣normZ D := by
    rw [show D=P^(4-i)*Q^(4-j) from rfl,normZ_mul]
    intro h
    rcases (Nat.prime_iff_prime_int.mp hr).dvd_mul.mp h with h | h
    · exact power_free hr (norm_free hr hp pr.symm NP) (4-i) h
    · exact power_free hr (norm_free hr hq qr.symm NQ) (4-j) h
  have heightD := edge_height hr ro free axesD (diff_coords hr ro f PMD)
  have heightT : 6*(r:ℤ)^2<(normZ T)^2 := by
    by_contra! h
    exact StageSeven.no_small_skew_component hr r5 ro f oddT (normZ_pow T 2) axesT skew h
  have rpos : (1:ℤ)≤r := by exact_mod_cast hr.pos
  have r_nonneg : (0:ℤ)≤r := (by decide : (0:ℤ)≤1).trans rpos
  have T_nonneg : 0≤normZ T := (by decide : (0:ℤ)≤1).trans oneT.le
  have D_nonneg : 0≤normZ D := (by decide : (0:ℤ)≤1).trans oneD.le
  have rT : (r:ℤ)≤normZ T := by
    by_contra! h
    have := (sq_lt_sq₀ T_nonneg r_nonneg).mpr h
    nlinarith only [heightT,this,sq_nonneg (r:ℤ)]
  have product : normZ T*normZ D=((p:ℤ)*(q:ℤ))^4 := by
    rw [←normZ_mul,show T*D=P^4*Q^4 from by
      calc
        _ = (P^i*P^(4-i))*(Q^j*Q^(4-j)) := by dsimp [T,D]; ring
        _ = _ := by rw [←pow_add,←pow_add,show i+(4-i)=4 by omega,show j+(4-j)=4 by omega],
      normZ_mul,normZ_pow,normZ_pow,NP,NQ,mul_pow]
  have coupled : (r:ℤ)^4*(r:ℤ)≤2*((p:ℤ)*(q:ℤ))^4 := by
    calc
      _ ≤ (2*normZ D)*normZ T :=
        mul_le_mul heightD rT r_nonneg (mul_nonneg (by decide) D_nonneg)
      _ = 2*(normZ T*normZ D) := by ring
      _ = _ := by rw [product]
  exact (not_lt_of_ge ((le_mul_of_one_le_right (by positivity) rpos).trans coupled)) lo

#print axioms normalized_excluded
end ThreePrimeResidual.SharedCornerBalanced.Finish

