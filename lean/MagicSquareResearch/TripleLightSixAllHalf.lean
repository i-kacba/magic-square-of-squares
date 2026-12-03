import MagicSquareResearch.AllDepthTripleLightAllHalf
import MagicSquareResearch.ThreePrimeSharedEdgeBalancedLocal
import MagicSquareResearch.ThreePrimeSharedEdgeCore

/-! The three signed light words in the all-half depth-two configuration. -/
namespace MagicSquareCenter.TripleLightSixAllHalf

open ThreePrimeResidual EFEExceptional
open ThreePrimeResidual.SharedEdge.Balanced (Sign signed_pair weight)
open ThreePrimeResidual.SharedCornerBalanced (Fits)

def lightWord (P Q R : G) : G := (star P * Q * R)^4

def heavyWord (P Q R : G) : G := (P * star P) * (Q * star Q) * (R * star R) * (P * Q * R)^2

theorem lightWord_swap (P Q R : G) : lightWord P Q R = lightWord P R Q := by
  unfold lightWord
  congr 1
  ring

theorem heavyWord_swap₁ (P Q R : G) : heavyWord P Q R = heavyWord Q P R := by
  unfold heavyWord
  ring

theorem heavyWord_swap₂ (P Q R : G) : heavyWord P Q R = heavyWord P R Q := by
  unfold heavyWord
  ring

theorem heavy_dvd {p : ℕ} {P Q R : G} (NP : normZ P = p) :
    ((p^2 : ℕ) : ℤ) ∣ offset (heavyWord P Q R) := by
  let V := (Q * star Q) * (R * star R) * (P * Q * R)^2
  have E : heavyWord P Q R = (p:G)*V := by
    rw [TwoPrimeCenter.norm_factor NP]
    unfold heavyWord V
    ring
  refine ⟨(V^2).im, ?_⟩
  rw [E,offset,mul_pow,←Nat.cast_pow,←Int.cast_natCast]
  change ((p^2 : ℕ):ℤ) * (V^2).im + 0 * (V^2).re = _
  ring

private theorem diff_translate {p : ℕ} {P Q R : G} (C : Component p P) :
    let f := C.f
    let K := f (star P)^8 * f Q^8
    diff f (lightWord P Q R) = K * f R^8 ∧
      diff f (lightWord Q P R) = -(K * f (star R)^8) := by
  have H : C.f P ^ 8 = 0 := by
    rw [show 8 = 2*4 by decide, pow_mul, C.kill, zero_pow (by decide)]
  constructor <;> simp only [lightWord, diff, star_pow, star_mul, star_star,
    map_pow, map_mul, mul_pow, ←pow_mul, Nat.reduceMul, H, mul_zero, zero_mul, sub_zero, zero_sub]
  all_goals ring

/-- At the modulus of the first tagged light word, the two signed projections
cancel the same live factors. The surviving comparison is on the third block. -/
theorem projection {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p ≠ q)
    {P Q R : G} (NQ : normZ Q = q) (C : Component p P) {c d : ℤ}
    (E : (c : ZMod (p^2)) * (offset (lightWord P Q R) : ZMod (p^2)) =
      (d : ZMod (p^2)) * (offset (lightWord Q P R) : ZMod (p^2))) :
    (c : ZMod (p^2)) * C.f (R^8) = -(d : ZMod (p^2)) * C.f (star (R^8)) := by
  let f := C.f
  let K := f (star P)^8 * f Q^8
  have U : IsUnit K := (C.other.pow 8).mul ((norm_units hp hq pq NQ f).1.pow 8)
  obtain ⟨A,B⟩ := diff_translate (Q:=Q) (R:=R) C
  have D : (c : ZMod (p^2)) * diff f (lightWord P Q R) =
      (d : ZMod (p^2)) * diff f (lightWord Q P R) := by
    simp only [diff_eq, mul_left_comm (↑c : ZMod (p^2)), mul_left_comm (↑d : ZMod (p^2)), E]
  rw [A, B] at D
  apply U.mul_left_inj.mp
  rw [star_pow, map_pow, map_pow]
  convert D using 1 <;> ring

/-- For both moduli, keep the same board sign and the same two light weights.
The two equalities differ by exchanging the active and conjugate powers. -/
theorem paired_projections {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p ≠ q)
    (po : p % 2 = 1) (qo : q % 2 = 1)
    {P Q R : G} (NP : normZ P = p) (NQ : normZ Q = q)
    {a b : ℤ} {heavy j k : Fin 4} (jh : j ≠ heavy) (kh : k ≠ heavy)
    (F : Fits (lightWord P Q R) a b j) (G' : Fits (lightWord Q P R) a b k)
    (H : Fits (heavyWord P Q R) a b heavy) :
    ∃ (s : ℤ) (_ : Sign s) (C : Component p P) (D : Component q Q),
      (weight heavy k : ZMod (p^2)) * C.f (R^8) =
        -(s : ZMod (p^2)) * (weight heavy j : ZMod (p^2)) * C.f (star (R^8)) ∧
      (weight heavy j : ZMod (q^2)) * D.f (R^8) =
        -(s : ZMod (q^2)) * (weight heavy k : ZMod (q^2)) * D.f (star (R^8)) := by
  obtain ⟨s,S,E⟩ := signed_pair F G' jh kh
  obtain ⟨C⟩ := component hp po NP
  obtain ⟨D⟩ := component hq qo NQ
  have dvd (m : ℤ) (M : m ∣ offset (heavyWord P Q R)) : m ∣ directions a b heavy := by
    rcases abs_eq_abs.mp H with e|e
    · rwa [←e]
    · have eq : directions a b heavy = -(offset (heavyWord P Q R)) := by omega
      exact eq ▸ dvd_neg.mpr M
  have A := E (p^2) (dvd _ (heavy_dvd (Q:=Q) (R:=R) NP))
  have B := E (q^2) (dvd _ (by rw [heavyWord_swap₁]; exact heavy_dvd (Q:=P) (R:=R) NQ))
  have B' : (weight heavy j : ZMod (q^2)) * (offset (lightWord Q P R) : ZMod (q^2)) =
      ((s * weight heavy k : ℤ) : ZMod (q^2)) *
        (offset (lightWord P Q R) : ZMod (q^2)) := by
    rcases S with T|T
    · rw [T] at B ⊢
      push_cast at B ⊢
      linear_combination -B
    · rw [T] at B ⊢
      push_cast at B ⊢
      linear_combination B
  refine ⟨s,S,C,D,?_,?_⟩
  · have K := projection hp hq pq NQ C A
    push_cast at K
    simpa only [neg_mul] using K
  · have K := projection hq hp pq.symm NP D B'
    push_cast at K
    simpa only [neg_mul] using K

private theorem coordinate_bound {R : G} {r : ℕ} (NR : normZ R = r) :
    |(R^8).re| ≤ (r:ℤ)^4 ∧ |(R^8).im| ≤ (r:ℤ)^4 := by
  have E := normZ_pow R 8
  rw [NR,normZ] at E
  constructor <;> apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp <;>
    rw [sq_abs,←pow_mul,show 4*2=8 by decide] <;> nlinarith only [E,sq_nonneg (R^8).re,sq_nonneg (R^8).im]

/-- At equal board weights the two prime squares divide the same coordinate
of the third eighth power. The choice of coordinate is fixed by the sign. -/
theorem equal_weight_bound {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p ≠ q)
    (po : p % 2 = 1) (qo : q % 2 = 1) (ro : r % 2 = 1)
    {P Q R : G} (NP : normZ P = p) (NQ : normZ Q = q) (NR : normZ R = r)
    {a b : ℤ} {heavy j k : Fin 4} (jh : j ≠ heavy) (kh : k ≠ heavy)
    (wj : weight heavy j = 1) (wk : weight heavy k = 1)
    (F : Fits (lightWord P Q R) a b j) (G' : Fits (lightWord Q P R) a b k)
    (H : Fits (heavyWord P Q R) a b heavy) :
    (p:ℤ) * q ≤ (r:ℤ)^2 := by
  obtain ⟨s,S,C,D,A,B⟩ := paired_projections hp hq pq po qo NP NQ jh kh F G' H
  rw [wj,wk] at A B
  have off : (R^8).re ≠ 0 ∧ (R^8).im ≠ 0 := by
    apply EFEComposite.pow_off_axes
      (by simpa using FullPrime.primitive_gaussian_power hr ro NR 1) _ _ (by decide : 0 < 8)
    · rw [NR]; exact_mod_cast Nat.odd_iff.mpr ro
    · rw [NR]; exact_mod_cast hr.one_lt
  have bd := coordinate_bound NR
  have both {z : ℤ} (zp : ((p^2:ℕ):ℤ) ∣ z) (zq : ((q^2:ℕ):ℤ) ∣ z)
      (nz : z ≠ 0) (cap : |z| ≤ (r:ℤ)^4) : (p:ℤ) * q ≤ (r:ℤ)^2 := by
    have d : p^2 * q^2 ∣ z.natAbs :=
      (Nat.coprime_pow_primes 2 2 hp hq pq).mul_dvd_of_dvd_of_dvd
        (Int.natCast_dvd.mp zp) (Int.natCast_dvd.mp zq)
    have leb := Nat.le_of_dvd (Int.natAbs_pos.mpr nz) d
    have M : (p:ℤ)^2*(q:ℤ)^2 ≤ |z| := by
      rw [←Int.natCast_natAbs]
      exact_mod_cast leb
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,←pow_mul]
    exact M.trans cap
  rcases S with S|S
  · norm_num [S] at A B
    exact both (real_dvd_of_neg hp po C.f (by simpa only [map_pow,star_pow] using A)) (real_dvd_of_neg hq qo D.f (by simpa only [map_pow,star_pow] using B)) off.1 bd.1
  · norm_num [S] at A B
    exact both (imag_dvd_of_eq hp po C.f (by simpa only [map_pow,star_pow] using A)) (imag_dvd_of_eq hq qo D.f (by simpa only [map_pow,star_pow] using B)) off.2 bd.2

/-- The light tag of smallest norm can never lie opposite a pair of unit
weights when its two companions both have larger norm. In particular a
heavy corner, for which all three light weights are one, is impossible. -/
theorem exclude_corner {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p ≠ q)
    (po : p % 2 = 1) (qo : q % 2 = 1) (ro : r % 2 = 1)
    (rp : r < p) (rq : r < q)
    {P Q R : G} (NP : normZ P = p) (NQ : normZ Q = q) (NR : normZ R = r)
    {a b : ℤ} {heavy j k : Fin 4} (jh : j ≠ heavy) (kh : k ≠ heavy)
    (corner : heavy.val < 2)
    (F : Fits (lightWord P Q R) a b j) (G' : Fits (lightWord Q P R) a b k)
    (H : Fits (heavyWord P Q R) a b heavy) : False := by
  have w (i : Fin 4) : weight heavy i = 1 := by simp [weight,show ¬2 ≤ heavy.val by omega]
  have E := equal_weight_bound hp hq hr pq po qo ro NP NQ NR jh kh (w j) (w k) F G' H
  have rp' : (r:ℤ) < p := by exact_mod_cast rp
  have rq' : (r:ℤ) < q := by exact_mod_cast rq
  have R : (0:ℤ) < r := by exact_mod_cast hr.pos
  have larger : (r:ℤ)*r < (p:ℤ)*q := by
    calc
      (r:ℤ)*r < (p:ℤ)*r := mul_lt_mul_of_pos_right rp' R
      _ < (p:ℤ)*q := mul_lt_mul_of_pos_left rq' (R.trans rp')
  exact (not_lt_of_ge E) (by simpa only [pow_two] using larger)

#print axioms paired_projections
#print axioms equal_weight_bound
#print axioms exclude_corner

end MagicSquareCenter.TripleLightSixAllHalf

