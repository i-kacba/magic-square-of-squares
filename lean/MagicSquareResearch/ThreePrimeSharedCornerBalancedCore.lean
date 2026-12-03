import MagicSquareResearch.ThreePrimeSharedEdgeCore
import MagicSquareResearch.NoncongruentAxisFermat

/-! Arithmetic for the shared corner with a balanced retained simple-prime index. -/
namespace ThreePrimeResidual.SharedCornerBalanced

open EFEExceptional
open SharedEdge (Skew)

/-- Cancel the active side of a common Gaussian factor after showing that
its conjugate square is killed by the component. -/
theorem projection_reduce {n : ℕ} (f : G →+* ZMod n) {A Z W : G}
    (u : IsUnit (f A)) (kill : f (star A)^2=0) {c d : ℤ}
    (eq : (c:ZMod n)*(offset (A*Z):ZMod n)=(d:ZMod n)*(offset (A*W):ZMod n)) :
    (c:ZMod n)*f Z^2=(d:ZMod n)*f W^2 := by
  have E : (c:ZMod n)*diff f (A*Z)=(d:ZMod n)*diff f (A*W) := by
    simp only [diff_eq]
    linear_combination f (⟨0,2⟩:G) * eq
  simp only [diff, star_mul, map_mul, mul_pow, kill, mul_zero, sub_zero] at E
  apply (u.pow 2).mul_right_inj.mp
  linear_combination E

theorem norm_free {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p≠q)
    {z : G} (N : normZ z=q) : ¬(p:ℤ)∣normZ z := by
  rw [N]
  intro d
  exact ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (by exact_mod_cast d))

theorem power_free {p : ℕ} (hp : p.Prime) {z : G} (free : ¬(p:ℤ)∣normZ z) (n : ℕ) :
    ¬(p:ℤ)∣normZ (z^n) := by
  rw [normZ_pow]
  exact fun h => free ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h)

theorem prime_axes {p n : ℕ} (hp : p.Prime) (po : p%2=1)
    {z : G} (N : normZ z=p) (pos : 0<n) : (z^n).re≠0 ∧ (z^n).im≠0 := by
  apply EFEComposite.pow_off_axes
    (by simpa using FullPrime.primitive_gaussian_power hp po N 1) _ _ pos
  · rw [N]; exact_mod_cast Nat.odd_iff.mpr po
  · rw [N]; exact_mod_cast hp.one_lt

/-- After orienting the common depth-two sides, a balanced-versus-extreme
simple-prime pair compares the conjugate squares of its generator. -/
theorem balanced_height {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (pr : p≠r)
    (po : p%2=1) (ro : r%2=1) {R : G} (NR : normZ R=r)
    (f : G →+* ZMod (p^2))
    (h : PM (f R^4) (((r:ℤ):ZMod (p^2))^2)) : (p:ℤ)^4≤2*(r:ℤ) := by
  have N : ((r:ℤ):G)=R*star R := by rw [←NR,normZ_eq,Zsqrtd.norm_eq_mul_conj]
  have E : ((r:ℤ):ZMod (p^2))=f R*f (star R) := by
    simpa only [map_intCast,map_mul] using congrArg f N
  have D : PM (f (R^2)) (f (star (R^2))) := by
    rw [star_pow,map_pow,map_pow]
    apply pm_cancel ((norm_units hp hr pr NR f).1.pow 2)
    rw [←pow_add,show 2+2=4 by decide,mul_comm (f (star R)^2),←mul_pow,←E]
    exact h
  simpa only [NR] using edge_height hp po (norm_free hp hr pr NR)
    (prime_axes hr ro NR (by decide : 0<2)) (diff_coords hp po f D)

theorem pure_bound {r : ℕ} (hr : r.Prime) (ro : r%2=1)
    {Z : G} (free : ¬(r:ℤ)∣normZ Z) (axes : (Z^8).re≠0 ∧ (Z^8).im≠0)
    (f : G →+* ZMod (r^2))
    (h : PM (f (Z^8)) (f (star (Z^8)))) : (r:ℤ)^4≤2*(normZ Z)^4 := by
  have B := edge_height hr ro (power_free hr free 4) (w:=Z^4)
    (by simpa only [←pow_mul,Nat.reduceMul] using axes)
    (by simpa only [←pow_mul,Nat.reduceMul] using diff_coords hr ro f h)
  simpa only [normZ_pow] using B

theorem skew_bound {r : ℕ} (hr : r.Prime) (r4 : r%4=1)
    {Z : G} (odd : Odd (normZ Z)) (axes : (Z^8).re≠0 ∧ (Z^8).im≠0)
    (f : G →+* ZMod (r^2)) (h : Skew f Z) : 6*(r:ℤ)^2<(normZ Z)^8 := by
  by_contra! hcap
  have r5 : 5≤r := by have := hr.two_le; omega
  have ro : r%2=1 := by omega
  have N : normZ (Z^8)=((normZ Z)^4)^2 := by rw [normZ_pow,←pow_mul]
  have cap : ((normZ Z)^4)^2≤6*(r:ℤ)^2 := by simpa only [←pow_mul,Nat.reduceMul] using hcap
  rcases h with E | E
  · exact StageSeven.no_small_skew_component hr r5 ro f (z:=star (Z^8)) odd.pow
      ((normZ_star _).trans N) ⟨axes.1,by rw [Zsqrtd.im_star]; exact neg_ne_zero.mpr axes.2⟩
      (by simpa only [star_star] using E) cap
  · exact StageSeven.no_small_skew_component hr r5 ro f odd.pow N axes E cap

/-- A single change between the two extreme columns cannot accommodate
either coefficient pattern at the balanced column. -/
theorem single_flip_bounds_false {p r : ℕ} (hp : p.Prime) (h : (p:ℤ)^4≤2*(r:ℤ))
    (other : (r:ℤ)^4≤2*(p:ℤ)^4 ∨ 6*(r:ℤ)^2<(p:ℤ)^8) : False := by
  have P : (2:ℤ)≤p := by exact_mod_cast hp.two_le
  have H := (sq_le_sq₀ (by positivity : 0≤(p:ℤ)^4) (by positivity : 0≤2*(r:ℤ))).mpr h
  have E : (p:ℤ)^8≤4*(r:ℤ)^2 := by
    calc
      _ = ((p:ℤ)^4)^2 := by ring
      _ ≤ (2*(r:ℤ))^2 := H
      _ = _ := by ring
  rcases other with pure | skew
  · have R : (2:ℤ)<r := by
      have L : (2:ℤ)^4≤(p:ℤ)^4 := by gcongr
      norm_num at L
      omega
    have r_sq : 4*(r:ℤ)^2 < (r:ℤ)^4 := by
      have a : (2:ℤ)^2<(r:ℤ)^2 := (sq_lt_sq₀ (by decide) (by positivity)).mpr R
      have b := mul_lt_mul_of_pos_right a (show 0<(r:ℤ)^2 by positivity)
      calc
        _ = (2:ℤ)^2*(r:ℤ)^2 := by ring
        _ < (r:ℤ)^2*(r:ℤ)^2 := b
        _ = _ := by ring
    nlinarith only [r_sq,pure,h]
  · nlinarith only [E,skew,sq_nonneg (r:ℤ)]

theorem joint_square_dvd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p≠q)
    {x : ℤ} (d : (↑(p^2):ℤ) ∣ x) (e : (↑(q^2):ℤ) ∣ x) :
    (((p*q:ℕ)^2:ℕ):ℤ) ∣ x := by
  have a : p^2∣x.natAbs := Int.natCast_dvd.mp d
  have b : q^2∣x.natAbs := Int.natCast_dvd.mp e
  have c := (Nat.coprime_pow_primes 2 2 hp hq pq).mul_dvd_of_dvd_of_dvd a b
  exact Int.natCast_dvd.mpr (by simpa only [mul_pow] using c)

private theorem fourth_gap {c r : ℕ} {a b : ℤ}
    (cp : 0<c) (an : a≠0) (bn : b≠0)
    (d : (↑(c^2):ℤ)∣a) (N : a^2+b^2=(r:ℤ)^4) : 2*(c:ℤ)^4<(r:ℤ)^4 := by
  by_contra! H
  have C := sq_nonneg ((c:ℤ)^2)
  have lt : a^2 < 4*(c:ℤ)^4 := by nlinarith only [N,H,sq_pos_of_ne_zero bn,C]
  obtain ⟨k,K⟩ := d
  push_cast at K
  have k0 : k≠0 := by intro z; exact an (by simp [K,z])
  have K1 : k^2=1 := by
    have L : k.natAbs<2 := by
      by_contra! h
      have W : (2:ℤ)≤|k| := by rw [←Int.natCast_natAbs]; exact_mod_cast h
      have S : (2:ℤ)^2≤k^2 := by rw [←sq_abs k]; exact (sq_le_sq₀ (by decide) (abs_nonneg _)).mpr W
      have T := mul_le_mul_of_nonneg_left S (show 0≤(c:ℤ)^4 by positivity)
      rw [K] at lt
      nlinarith only [T,lt]
    have A : k.natAbs=1 := by have := Int.natAbs_pos.mpr k0; omega
    have B := congrArg (fun n : ℕ => (n:ℤ)^2) A
    simpa only [Int.natCast_natAbs,sq_abs,Nat.cast_one,one_pow] using B
  have eq : a^2=(c:ℤ)^4 := by rw [K,mul_pow,←pow_mul,show 2*2=4 by decide,K1,mul_one]
  rw [eq] at N
  have c0 : (c:ℚ)≠0 := by exact_mod_cast cp.ne'
  have NR : (b:ℚ)^2+(c:ℚ)^4=(r:ℚ)^4 := by
    exact_mod_cast (show b^2+(c:ℤ)^4=(r:ℤ)^4 by linarith only [N])
  have br : (b:ℚ)≠0 := by exact_mod_cast bn
  apply MagicSquareNoncongruentAxis.fourth_power_difference_not_square c0
    (show (c:ℚ)^4<(r:ℚ)^4 by nlinarith only [NR,sq_pos_of_ne_zero br])
  exact (isSquare_iff_exists_sq _).mpr ⟨b,by linarith only [NR]⟩

/-- If the two corner comparisons give one joint coordinate of the simple
prime, its fourth power must be above the pure-comparison bound. -/
theorem opposite_height {c r : ℕ} (cp : 0<c) {R : G} (NR : normZ R=r)
    (axes : (R^4).re≠0 ∧ (R^4).im≠0)
    (D : (↑(c^2):ℤ)∣(R^4).re ∨ (↑(c^2):ℤ)∣(R^4).im) :
    2*(c:ℤ)^4<(r:ℤ)^4 := by
  have NN : (R^4).re^2+(R^4).im^2=(r:ℤ)^4 := (normZ_pow R 4).trans (congrArg (·^4) NR)
  rcases D with d | d
  · exact fourth_gap cp axes.1 axes.2 d NN
  · exact fourth_gap cp axes.2 axes.1 d (by rwa [add_comm])

#print axioms projection_reduce
#print axioms balanced_height
#print axioms pure_bound
#print axioms skew_bound
#print axioms single_flip_bounds_false
#print axioms opposite_height
end ThreePrimeResidual.SharedCornerBalanced

