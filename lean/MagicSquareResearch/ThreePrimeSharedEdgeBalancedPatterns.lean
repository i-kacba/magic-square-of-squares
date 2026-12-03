import MagicSquareResearch.ThreePrimeSharedEdgeBalancedArithmetic

/-! Elimination of the balanced branch at the shared edge. -/
namespace ThreePrimeResidual.SharedEdge.Balanced
open MagicSquareCenter
open SharedCornerBalanced (Fits side fit_conj norm_free power_free prime_axes pure_bound)

theorem one_change {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (po : p%2=1) (p5 : 5≤p) (ro : r%2=1)
    {P Q R W : G} (NP : normZ P=p) (NQ : normZ Q=q) (NR : normZ R=r)
    {x y : ℤ} {s t u v : Fin 4} (ts : t≠s) (us : u≠s) (vs : v≠s)
    (ut : u≠t) (vt : v≠t)
    (ru : weight t u=1) (rv : weight t v=1)
    (wu : (weight s t=1 ∧ weight s u=1) ∨ (weight s t=1 ∧ weight s u=2) ∨
      (weight s t=2 ∧ weight s u=1))
    (wv : (weight s t=1 ∧ weight s v=1) ∨ (weight s t=1 ∧ weight s v=2) ∨
      (weight s t=2 ∧ weight s v=1))
    (dp : (↑(p^2):ℤ)∣directions x y s) (dr : (↑(r^2):ℤ)∣directions x y t)
    (Fs : Fits (R^2*W) x y s)
    (Fu : Fits (R^2*(P^4*Q^4)) x y u) (Fv : Fits (R^2*((star P)^4*Q^4)) x y v)
    {b c : Bool} (Ft : Fits (((side P b)^4*(side Q c)^4)*((r:ℤ):G)) x y t) : False := by
  have aligned : ∃ a : Bool, Fits ((P^4*(side Q a)^4)*((r:ℤ):G)) x y t := by
    cases b
    · refine ⟨!c,fit_conj Ft ?_⟩
      cases c <;> simp [side,star_mul,star_pow] <;> ring
    · exact ⟨c,by simpa [side] using Ft⟩
  obtain ⟨a,FA⟩ := aligned
  have lower : (p:ℤ)^4≤2*(r:ℤ) ∨ 6*(p:ℤ)^2<(r:ℤ)^2 := by
    cases a
    · have FV : Fits ((P^4*(star Q)^4)*(star R)^2) x y v := by
        apply fit_conj Fv
        simp only [star_mul,star_pow,star_star]
        ring
      exact balanced_depth_bound hp hq hr pq pr po p5 ro NP ((normZ_star Q).trans NQ)
        ((normZ_star R).trans NR) ts vs dp wv FV (by simpa [side] using FA)
    · exact balanced_depth_bound hp hq hr pq pr po p5 ro NP NQ NR ts us dp wu
        (by rwa [mul_comm]) (by simpa [side] using FA)
  obtain ⟨f,es,eu,ev,Es,Eu,Ev,A,B⟩ := r_projections hr ro NR dr Fs Fu Fv ts.symm ut vt
  have E : f (Q^4*(star P)^4)^2=((ev*eu:ℤ):ZMod (r^2))*f (Q^4*P^4)^2 := by
    rw [mul_comm (Q^4),mul_comm (Q^4)]
    simpa only [ru,rv,Int.cast_one,one_mul,mul_one] using B
  have U : IsUnit (f (Q^4)) := by
    simpa only [map_pow] using (norm_units hr hq qr.symm NQ f).1.pow 4
  have C := pm_of_coeff (sign_mul Ev Eu) (power_cancel U E)
  exact one_change_false hp hr NP pr po ro f
    (by simpa only [←map_pow,←pow_mul,Nat.reduceMul,←star_pow] using pm_symm C) lower

private theorem product_primitives {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (pq : p≠q) (po : p%2=1) (qo : q%2=1) {P Q : G}
    (NP : normZ P=p) (NQ : normZ Q=q) {i j : ℕ} (hi : 0 < i) :
    Odd (normZ (P^i*Q^j)) ∧ 1 < normZ (P^i*Q^j) ∧ EFEComposite.Primitive (P^i*Q^j) := by
  have op : Odd (p:ℤ) := by exact_mod_cast Nat.odd_iff.mpr po
  have oq : Odd (q:ℤ) := by exact_mod_cast Nat.odd_iff.mpr qo
  have p1 : (1:ℤ)<p := by exact_mod_cast hp.one_lt
  have q1 : (1:ℤ)<q := by exact_mod_cast hq.one_lt
  refine ⟨?_,?_,EFEComposite.primitive_mul
    (FullPrime.primitive_gaussian_power hp po NP i) (FullPrime.primitive_gaussian_power hq qo NQ j) ?_⟩
  · rw [normZ_mul,normZ_pow,normZ_pow,NP,NQ]
    exact op.pow.mul oq.pow
  · rw [normZ_mul,normZ_pow,normZ_pow,NP,NQ]
    exact one_lt_mul_of_lt_of_le (one_lt_pow₀ p1 hi.ne') (one_le_pow₀ q1.le)
  · simpa only [normZ_pow,NP,NQ,Int.natAbs_pow,Int.natAbs_natCast] using
      (((Nat.coprime_primes hp hq).mpr pq).pow_left i).pow_right j

private theorem product_free {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pr : p≠r) (qr : q≠r) {P Q : G} (NP : normZ P=p) (NQ : normZ Q=q) (i j : ℕ) :
    ¬(r:ℤ)∣normZ (P^i*Q^j) := by
  rw [normZ_mul]
  intro h
  exact ((Nat.prime_iff_prime_int.mp hr).dvd_mul.mp h).elim
    (power_free hr (norm_free hr hp pr.symm NP) i)
    (power_free hr (norm_free hr hq qr.symm NQ) j)

private theorem product_unit {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pr : p≠r) (qr : q≠r) {P Q : G} (NP : normZ P=p) (NQ : normZ Q=q) (i j : ℕ)
    (f : G →+* ZMod (r^2)) : IsUnit (f (P^i*Q^j)) := by
  simp only [map_mul,map_pow]
  exact ((norm_units hr hp pr.symm NP f).1.pow i).mul ((norm_units hr hq qr.symm NQ f).1.pow j)

private theorem product_height {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (po : p%2=1) (qo : q%2=1) (ro : r%2=1)
    {P Q : G} (NP : normZ P=p) (NQ : normZ Q=q) {i j : ℕ} (hi : 0 < i)
    (f : G →+* ZMod (r^2))
    (H : PM (f ((P^i*Q^j)^2)) (f (star ((P^i*Q^j)^2)))) :
    (r:ℤ)^4≤2*normZ (P^i*Q^j) := by
  obtain ⟨O,N,F⟩ := product_primitives hp hq pq po qo NP NQ (j:=j) hi
  exact edge_height hr ro (product_free hp hq hr pr qr NP NQ i j)
    (EFEComposite.pow_off_axes F O N (by decide)) (diff_coords hr ro f H)

/-- Eliminating the sign of the reference corner preserves the exact signed
weight. The only canceled factor is the live square of the residual block. -/
theorem coupled_weight {A : Type*} [CommRing A] {f : G →+* A} {T D : G}
    {a b : A} (unit : IsUnit (f D))
    (H : f (star D)^2=a*f D^2)
    (J : f (star (T*D))^2=b*f (T*D)^2) :
    a*f (star T)^2=b*f T^2 := by
  rw [star_mul',map_mul,map_mul,mul_pow,mul_pow,H] at J
  apply (unit.pow 2).mul_left_inj.mp
  linear_combination J

private theorem join (P Q : G) {i j : ℕ} (hi : i≤4) (hj : j≤4) :
    (P^i*Q^j)*(P^(4-i)*Q^(4-j))=P^4*Q^4 := by
  rw [mul_mul_mul_comm (P^i) (Q^j) (P^(4-i)) (Q^(4-j)),
    ←pow_add,←pow_add,show i+(4-i)=4 by omega,show j+(4-j)=4 by omega]

set_option maxHeartbeats 600000 in
/-- At the shared edge the two opposite orientations force a joint norm
bound at a balanced corner, or the pure comparison at a balanced edge. -/
theorem two_changes {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (po : p%2=1) (qo : q%2=1) (ro : r%2=1)
    (p5 : 5≤p) (q5 : 5≤q) {P Q R : G} (NP : normZ P=p) (NQ : normZ Q=q) (NR : normZ R=r)
    {i j : ℕ} (hi : i=1 ∨ i=3) (hj : j=1 ∨ j=3)
    {x y : ℤ} {s t u v : Fin 4} (ts : t≠s) (us : u≠s) (vs : v≠s) (ut : u≠t) (vt : v≠t)
    (ru : weight t u=1) (rv : weight t v=1) (wu : weight s u=1)
    (ws : weight t s=if t.val<2 then 1 else 2) (wv : weight s v=if t.val<2 then 2 else 1)
    (dp : (↑(p^2):ℤ)∣directions x y s) (dq : (↑(q^2):ℤ)∣directions x y s)
    (dr : (↑(r^2):ℤ)∣directions x y t)
    (Fs : Fits (R^2*((P^i*Q^j)*star (P^(4-i)*Q^(4-j)))) x y s)
    (Fu : Fits (R^2*(P^4*Q^4)) x y u) (Fv : Fits (R^2*star (P^4*Q^4)) x y v) : False := by
  let T := P^i*Q^j
  let D := P^(4-i)*Q^(4-j)
  have J : T*D=P^4*Q^4 := join P Q (by omega) (by omega)
  have Fu' : Fits (R^2*(T*D)) x y u := by rwa [J]
  have Fv' : Fits (R^2*star (T*D)) x y v := by rwa [J]
  obtain ⟨f,es,eu,ev,Es,Eu,Ev,A,B⟩ := r_projections hr ro NR dr Fs Fu' Fv' ts.symm ut vt
  have Rd : IsUnit (f D) := product_unit hp hq hr pr qr NP NQ (4-i) (4-j) f
  have Rt : IsUnit (f T) := product_unit hp hq hr pr qr NP NQ i j f
  have first : f (star D)^2=((es*eu*weight t s:ℤ):ZMod (r^2))*f D^2 := by
    apply power_cancel Rt
    simpa only [ru,Int.cast_one,one_mul] using A
  have second : f (star (T*D))^2=((ev*eu:ℤ):ZMod (r^2))*f (T*D)^2 := by
    simpa only [ru,rv,Int.cast_one,mul_one,one_mul] using B
  have third := coupled_weight Rd first second
  have Fv'' : Fits ((P^4*Q^4)*(star R)^2) x y v := by
    apply fit_conj Fv
    simp only [star_mul,star_pow,star_star]
  obtain ⟨e,g,h,He,C,E⟩ := depth_pair hp hq pq po qo NP NQ us vs wu dp dq
    (by rwa [mul_comm]) Fv''
  by_cases tc : t.val<2
  · have DD : PM (f (star D)^2) (f D^2) := pm_of_coeff (sign_mul Es Eu)
      (by simpa only [ws,if_pos tc,mul_one] using first)
    have TT : PM (f (star T)^2) (f T^2) := by
      have K : ((es*eu:ℤ):ZMod (r^2))*f (star T)^2=((ev*eu:ℤ):ZMod (r^2))*f T^2 := by
        simpa only [ws,if_pos tc,mul_one] using third
      rcases sign_mul Es Eu with a|a <;> rcases sign_mul Ev Eu with b|b
      all_goals
        rw [a,b] at K
        norm_num at K
        first | exact Or.inl (by first | linear_combination K | linear_combination -K)
              | exact Or.inr (by first | linear_combination K | linear_combination -K)
    have Bd : (r:ℤ)^4≤2*normZ D := product_height hp hq hr pq pr qr po qo ro NP NQ
      (i:=4-i) (j:=4-j) (by omega) f (by simpa only [star_pow,map_pow] using pm_symm DD)
    have Bt : (r:ℤ)^4≤2*normZ T := product_height hp hq hr pq pr qr po qo ro NP NQ
      (i:=i) (j:=j) (by omega) f (by simpa only [star_pow,map_pow] using pm_symm TT)
    have ND : 0≤normZ D := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have nr : normZ T*normZ D=((p:ℤ)*(q:ℤ))^4 := by
      rw [←normZ_mul,J,normZ_mul,normZ_pow,normZ_pow,NP,NQ,mul_pow]
    have K := mul_le_mul Bd Bt (by positivity : 0≤(r:ℤ)^4)
      (mul_nonneg (by decide : (0:ℤ)≤2) ND)
    have K' : ((r:ℤ)^4)^2≤(2*((p:ℤ)*(q:ℤ))^2)^2 := by
      calc
        ((r:ℤ)^4)^2 = (r:ℤ)^4*(r:ℤ)^4 := pow_two _
        _ ≤ (2*normZ D)*(2*normZ T) := K
        _ = 4*(normZ T*normZ D) := by ring
        _ = (2*((p:ℤ)*(q:ℤ))^2)^2 := by rw [nr]; ring
    have cap := (sq_le_sq₀ (by positivity : 0≤(r:ℤ)^4)
      (by positivity : 0≤2*((p:ℤ)*(q:ℤ))^2)).mp K'
    have low := depth_skew_height hp hq hr pq po qo ro p5 q5 NR He g h
      (by simpa only [wv,if_pos tc,Int.cast_mul,Int.cast_ofNat,mul_assoc] using C)
      (by simpa only [wv,if_pos tc,Int.cast_mul,Int.cast_ofNat,mul_assoc] using E)
    nlinarith only [cap,low,sq_nonneg ((p:ℤ)*(q:ℤ))]
  · have K : PM (f ((P*Q)^8)) (f (star ((P*Q)^8))) := by
      have H := pm_symm (pm_of_coeff (sign_mul Ev Eu) second)
      rw [J,←mul_pow] at H
      simpa only [←map_pow,←star_pow,←pow_mul,Nat.reduceMul] using H
    obtain ⟨O,N,A⟩ := product_primitives hp hq pq po qo NP NQ (i:=1) (j:=1) (by decide)
    have axes : ((P*Q)^8).re≠0 ∧ ((P*Q)^8).im≠0 := by
      simpa only [pow_one] using EFEComposite.pow_off_axes A O N (by decide : 0<8)
    have free : ¬(r:ℤ)∣normZ (P*Q) := by
      simpa only [pow_one] using product_free hp hq hr pr qr NP NQ 1 1
    have cap := pure_bound hr ro free axes f K
    rw [normZ_mul,NP,NQ] at cap
    exact (not_lt_of_ge cap) (depth_pure_height hp hq hr pq po qo ro NR He g h
      (by simpa only [wv,if_neg tc,mul_one] using C)
      (by simpa only [wv,if_neg tc,mul_one] using E))

#print axioms one_change
#print axioms coupled_weight
#print axioms two_changes
end ThreePrimeResidual.SharedEdge.Balanced

