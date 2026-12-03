import MagicSquareResearch.ThreePrimeSharedEdgeBalancedLocal

/-! Norm bounds for the common-edge balanced case. -/
namespace ThreePrimeResidual.SharedEdge.Balanced
open MagicSquareCenter
open SharedCornerBalanced (Fits balanced_height pure_bound norm_free power_free prime_axes
  joint_square_dvd opposite_height single_flip_bounds_false)

theorem power_cancel {A : Type*} [CommRing A] {f : G →+* A} {U X Y : G} {c : A}
    (unit : IsUnit (f U)) (h : f (U*X)^2=c*f (U*Y)^2) : f X^2=c*f Y^2 := by
  simp only [map_mul,mul_pow] at h
  apply (unit.pow 2).mul_right_inj.mp
  linear_combination h

theorem pm_symm {A : Type*} [CommRing A] {x y : A} (h : PM x y) : PM y x := by
  rcases h with e|e
  · exact Or.inl e.symm
  · exact Or.inr (by linear_combination e)

private theorem skew_of_weight {p : ℕ} (hp : p.Prime) (p5 : 5≤p) (po : p%2=1)
    {r : ℕ} (ro : r%2=1) {R : G} (HR : r.Prime) (N : normZ R=r)
    (f : G →+* ZMod (p^2)) {a b : ℤ}
    (weights : (a=1 ∧ b=2) ∨ (a=2 ∧ b=1))
    (h : PM ((a:ZMod (p^2))*f (R^2)) ((b:ZMod (p^2))*f (star (R^2)))) :
    6*(p:ℤ)^2<(r:ℤ)^2 := by
  have axes := prime_axes HR ro N (by decide : 0<2)
  have no : Odd (r:ℤ) := by exact_mod_cast Nat.odd_iff.mpr ro
  have HN : normZ (R^2)=(r:ℤ)^2 := by rw [normZ_pow,N]
  by_contra! cap
  rcases weights with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have H : PM (f (star (star (R^2)))) (2*f (star (R^2))) := by simpa using h
    exact StageSeven.no_small_skew_component hp p5 po f no ((normZ_star _).trans HN)
      ⟨axes.1,by rw [Zsqrtd.im_star]; exact neg_ne_zero.mpr axes.2⟩ H cap
  · have H : PM (f (star (R^2))) (2*f (R^2)) := by simpa using pm_symm h
    exact StageSeven.no_small_skew_component hp p5 po f no HN axes H cap

/-- A rational balanced factor and an aligned extreme factor compare the
squares of conjugate factors, with the original physical weights. -/
theorem balanced_depth_bound {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (po : p%2=1) (p5 : 5≤p) (ro : r%2=1)
    {P Q R : G} (NP : normZ P=p) (NQ : normZ Q=q) (NR : normZ R=r)
    {x y : ℤ} {s t u : Fin 4} (ts : t≠s) (us : u≠s)
    (dp : (↑(p^2):ℤ)∣directions x y s)
    (weights : (weight s t=1 ∧ weight s u=1) ∨
      (weight s t=1 ∧ weight s u=2) ∨ (weight s t=2 ∧ weight s u=1))
    (Fu : Fits ((P^4*Q^4)*R^2) x y u) (Ft : Fits ((P^4*Q^4)*((r:ℤ):G)) x y t) :
    (p:ℤ)^4≤2*(r:ℤ) ∨ 6*(p:ℤ)^2<(r:ℤ)^2 := by
  obtain ⟨e,he,E⟩ := signed_pair Fu Ft us ts
  obtain ⟨f,F⟩ := depth_compare hp hq pq po NP NQ (E _ dp)
  have nR : ((r:ℤ):G)=R*star R := by rw [←NR,normZ_eq,Zsqrtd.norm_eq_mul_conj]
  have N : f ((r:ℤ):G)^2=f (R^2)*f (star (R^2)) := by
    rw [nR,map_mul,mul_pow,star_pow,map_pow,map_pow]
  rw [N] at F
  have E' : (weight s t:ZMod (p^2))*f (R^2)=
      ((e*weight s u:ℤ):ZMod (p^2))*f (star (R^2)) := by
    apply ((norm_units hp hr pr NR f).1.pow 2 |>.mul_right_inj).mp
    rw [←map_pow f R]
    linear_combination F
  have B : PM ((weight s t:ZMod (p^2))*f (R^2))
      ((weight s u:ZMod (p^2))*f (star (R^2))) :=
    pm_of_coeff he (by simpa only [Int.cast_mul,mul_assoc] using E')
  rcases weights with ⟨a,b⟩|K
  · left
    have H : PM (f (R^2)) (f (star (R^2))) := by simpa [a,b] using B
    exact edge_height hp po (norm_free hp hr pr NR) (prime_axes hr ro NR (by decide : 0<2))
      (diff_coords hp po f H) |>.trans_eq (by rw [NR])
  · exact Or.inr (skew_of_weight hp p5 po ro hr NR f K B)

/-- A single change between the extreme words compares one depth-two
generator at the simple-prime square. -/
theorem one_change_false {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    {P : G} (NP : normZ P=p) (pr : p≠r) (po : p%2=1) (ro : r%2=1)
    (f : G →+* ZMod (r^2))
    (comparison : PM (f (P^8)) (f (star (P^8))))
    (from_depth : (p:ℤ)^4≤2*(r:ℤ) ∨ 6*(p:ℤ)^2<(r:ℤ)^2) : False := by
  have upper : (r:ℤ)^4≤2*(p:ℤ)^4 := by
    simpa only [NP] using pure_bound hr ro (norm_free hr hp pr.symm NP)
      (prime_axes hp po NP (by decide : 0<8)) f comparison
  rcases from_depth with h|h
  · exact single_flip_bounds_false hp h (Or.inl upper)
  · have p0 : (0:ℤ)≤p := by positivity
    have r0 : (0:ℤ)≤r := by positivity
    have H : (2*(p:ℤ)^2)^2≤((r:ℤ)^2)^2 := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mpr
      nlinarith only [h,sq_nonneg (p:ℤ)]
    nlinarith only [H,upper,pow_pos (show (0:ℤ)<p by exact_mod_cast hp.pos) 4]

/-- Comparison of the two opposite extreme orientations at both depth-two
squares, after conjugating the second word to align their common factors. -/
theorem depth_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p≠q)
    (po : p%2=1) (qo : q%2=1) {P Q R : G} (NP : normZ P=p) (NQ : normZ Q=q)
    {x y : ℤ} {s u v : Fin 4} (us : u≠s) (vs : v≠s) (wu : weight s u=1)
    (dp : (↑(p^2):ℤ)∣directions x y s) (dq : (↑(q^2):ℤ)∣directions x y s)
    (Fu : Fits ((P^4*Q^4)*R^2) x y u) (Fv : Fits ((P^4*Q^4)*(star R)^2) x y v) :
    ∃ (e : ℤ) (f : G →+* ZMod (p^2)) (g : G →+* ZMod (q^2)), Sign e ∧
      f (star (R^4))=((e*weight s v:ℤ):ZMod (p^2))*f (R^4) ∧
      g (star (R^4))=((e*weight s v:ℤ):ZMod (q^2))*g (R^4) := by
  obtain ⟨e,S,E⟩ := signed_pair Fv Fu vs us
  obtain ⟨f,H⟩ := depth_compare hp hq pq po NP NQ (E _ dp)
  obtain ⟨g,J⟩ := depth_compare hq hp pq.symm qo NQ NP
    (by simpa only [mul_comm (Q^4) (P^4)] using E _ dq :
      (weight s u:ZMod (q^2))*(offset ((Q^4*P^4)*(star R)^2):ZMod (q^2))=
        ((e*weight s v:ℤ):ZMod (q^2))*(offset ((Q^4*P^4)*R^2):ZMod (q^2)))
  exact ⟨e,f,g,S,
    by simpa only [wu,Int.cast_one,one_mul,←map_pow,←pow_mul,Nat.reduceMul,star_pow] using H,
    by simpa only [wu,Int.cast_one,one_mul,←map_pow,←pow_mul,Nat.reduceMul,star_pow] using J⟩

theorem depth_pure_height {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (po : p%2=1) (qo : q%2=1) (ro : r%2=1)
    {R : G} (NR : normZ R=r) {e : ℤ} (S : Sign e)
    (f : G →+* ZMod (p^2)) (g : G →+* ZMod (q^2))
    (H : f (star (R^4))=(e:ZMod (p^2))*f (R^4))
    (J : g (star (R^4))=(e:ZMod (q^2))*g (R^4)) : 2*((p:ℤ)*(q:ℤ))^4<(r:ℤ)^4 := by
  apply (by simpa only [Nat.cast_mul] using
    (opposite_height (Nat.mul_pos hp.pos hq.pos) NR (prime_axes hr ro NR (by decide : 0<4))) :
    ((↑((p*q)^2):ℤ)∣(R^4).re ∨ (↑((p*q)^2):ℤ)∣(R^4).im) → _)
  rcases S with h|h
  · right
    exact joint_square_dvd hp hq pq
      (EFEExceptional.imag_dvd_of_eq hp po f (by simpa [h] using H.symm))
      (EFEExceptional.imag_dvd_of_eq hq qo g (by simpa [h] using J.symm))
  · left
    exact joint_square_dvd hp hq pq
      (EFEExceptional.real_dvd_of_neg hp po f (by rw [h,Int.cast_neg,Int.cast_one,neg_one_mul] at H; rw [H,neg_neg]))
      (EFEExceptional.real_dvd_of_neg hq qo g (by rw [h,Int.cast_neg,Int.cast_one,neg_one_mul] at J; rw [J,neg_neg]))

private theorem norm_minus (Z : G) : normZ (2*Z-star Z)=Z.re^2+9*Z.im^2 := by
  simp [normZ,Zsqrtd.re_sub,Zsqrtd.im_sub,Zsqrtd.re_mul,Zsqrtd.im_mul]
  ring

private theorem norm_plus (Z : G) : normZ (2*Z+star Z)=Z.im^2+9*Z.re^2 := by
  simp [normZ,Zsqrtd.re_add,Zsqrtd.im_add,Zsqrtd.re_mul,Zsqrtd.im_mul]
  ring

/-- Because the coefficient-two sign agrees at both prime squares, the
skew norm is divisible by the square of the product. -/
theorem depth_skew_height {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (po : p%2=1) (qo : q%2=1) (ro : r%2=1)
    (p5 : 5≤p) (q5 : 5≤q) {R : G} (NR : normZ R=r) {e : ℤ} (S : Sign e)
    (f : G →+* ZMod (p^2)) (g : G →+* ZMod (q^2))
    (H : f (star (R^4))=(e:ZMod (p^2))*(2*f (R^4)))
    (J : g (star (R^4))=(e:ZMod (q^2))*(2*g (R^4))) :
    6*((p:ℤ)*(q:ℤ))^2<(r:ℤ)^4 := by
  let Z := R^4
  have N : Z.re^2+Z.im^2=((r:ℤ)^2)^2 := by
    change normZ (R^4)=_
    rw [normZ_pow,NR,←pow_mul]
  have axes := prime_axes hr ro NR (by decide : 0<4)
  have bp : (0:ℤ)<p := by exact_mod_cast hp.pos
  have bq : (0:ℤ)<q := by exact_mod_cast hq.pos
  have a3 (n : ℕ) (hn : n.Prime) (n5 : 5≤n) : ¬(3:ℤ)∣(n:ℤ) := by
    intro h
    have k : 3∣n := by exact_mod_cast h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hn).mp k
    omega
  have b3 : ¬(3:ℤ)∣(p:ℤ)*(q:ℤ) := by
    intro h
    exact ((Nat.prime_iff_prime_int.mp Nat.prime_three).dvd_mul.mp h).elim
      (a3 p hp p5) (a3 q hq q5)
  have op : Odd (p:ℤ) := by exact_mod_cast Nat.odd_iff.mpr po
  have oq : Odd (q:ℤ) := by exact_mod_cast Nat.odd_iff.mpr qo
  have or' : Odd (r:ℤ) := by exact_mod_cast Nat.odd_iff.mpr ro
  by_contra! cap
  have cap' : ((r:ℤ)^2)^2≤6*((p:ℤ)*(q:ℤ))^2 := by simpa only [←pow_mul,Nat.reduceMul] using cap
  rcases S with h|h
  · have zero {A : Type} [CommRing A] (l : G →+* A)
        (k : l (star Z)=(e:A)*(2*l Z)) : l (2*Z-star Z)=0 := by
      rw [map_sub,map_mul,map_ofNat,k,h,Int.cast_one,one_mul,sub_self]
    have div := joint_square_dvd hp hq pq (EFEExceptional.norm_div f (zero f H))
      (EFEExceptional.norm_div g (zero g J))
    rw [norm_minus] at div
    exact StageSeven.no_small_skew_norm (mul_pos bp bq) (op.mul oq) b3 or'.pow
      axes.1 axes.2 N (by exact_mod_cast div) cap'
  · have zero {A : Type} [CommRing A] (l : G →+* A)
        (k : l (star Z)=(e:A)*(2*l Z)) : l (2*Z+star Z)=0 := by
      rw [map_add,map_mul,map_ofNat,k,h,Int.cast_neg,Int.cast_one,neg_one_mul,add_neg_cancel]
    have div := joint_square_dvd hp hq pq (EFEExceptional.norm_div f (zero f H))
      (EFEExceptional.norm_div g (zero g J))
    rw [norm_plus] at div
    exact StageSeven.no_small_skew_norm (mul_pos bp bq) (op.mul oq) b3 or'.pow
      axes.2 axes.1 (by rwa [add_comm]) (by exact_mod_cast div) cap'

#print axioms balanced_depth_bound
#print axioms one_change_false
#print axioms depth_pair
#print axioms depth_pure_height
#print axioms depth_skew_height
end ThreePrimeResidual.SharedEdge.Balanced

