import MagicSquareResearch.ThreeBlockBinaryWords
import MagicSquareResearch.ThreePrimeMagicNumbersPhysical
import MagicSquareResearch.ThreePrimeContentCensusCertificate
import MagicSquareResearch.ThreePrimeStageTwoInputs

/-! Common primitive content for the four physical p³qr words. -/
namespace ThreePrimeResidual.CubedContent

open MagicSquareCenter Physical Physical.Binary.ThreeBlock
open FullPrime StageTwo ContentCensus

def exponents : Fin 3 → ℕ := ![3,1,1]

def generators (D : PrimeWords) : Fin 3 → G := ![D.a,D.b,D.c]

def words (D : PrimeWords) (I : Indices) (j : Fin 4) : G :=
  fullWord (generators D) exponents (I j)

def InRange (I : Indices) : Prop := ∀ j i, I j i ≤ 2*exponents i

def sideExponent (I : Indices) (i : Fin 3) (j : Fin 4) (flip side : Bool) : ℕ :=
  if flip=side then I j i else 2*exponents i-I j i

def minExponent (I : Indices) (i : Fin 3) (o : Fin 4) (flip : Fin 3 → Bool) (side : Bool) : ℕ :=
  min (sideExponent I i (retained o 0) (flip 0) side)
    (min (sideExponent I i (retained o 1) (flip 1) side)
      (sideExponent I i (retained o 2) (flip 2) side))

private theorem min_le_side (I : Indices) (i : Fin 3) (o : Fin 4)
    (flip : Fin 3 → Bool) (side : Bool) (j : Fin 3) :
    minExponent I i o flip side ≤ sideExponent I i (retained o j) (flip j) side := by
  fin_cases j
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

theorem odd_prime' {s : ℕ} (h : s%2=1) : Odd (s:ℤ) := by
  exact_mod_cast Nat.odd_iff.mpr h

private theorem conjugate_mul' (t : Bool) (z w : G) :
    conjugate t (z*w)=conjugate t z*conjugate t w := by
  cases t <;> simp [conjugate,star_mul,mul_comm]

theorem conjugate_norm' (t : Bool) (z : G) : normZ (conjugate t z)=normZ z := by
  cases t <;> simp [conjugate,normZ_star]

theorem conjugate_block (t : Bool) (z : G) {n j : ℕ} (h : j≤n) :
    conjugate t (block z n j)=block z n (if t then n-j else j) := by
  cases t
  · rfl
  · simp [conjugate,block,star_mul,star_pow,Nat.sub_sub_self h]

private theorem side_dvd_block (I : Indices) (i : Fin 3) (j : Fin 4) (z : G)
    (flip side : Bool) (m : ℕ) (h : m≤ sideExponent I i j flip side) :
    conjugate side z ^ m ∣ conjugate flip (block z (2*exponents i) (I j i)) := by
  cases flip <;> cases side <;>
    simp [conjugate,block,sideExponent,star_mul,star_pow] at h ⊢
  · exact dvd_mul_of_dvd_left (pow_dvd_pow _ h) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow _ h) _
  · exact dvd_mul_of_dvd_left (pow_dvd_pow _ h) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow _ h) _

theorem norm_words (D : PrimeWords) {I : Indices} (range : InRange I) (j : Fin 4) :
    normZ (words D I j)=(D.p:ℤ)^6*D.q^2*D.r^2 := by
  change normZ (block D.a 6 (I j 0)*block D.b 2 (I j 1)*block D.c 2 (I j 2))=_
  have ha : I j 0 ≤ 6 := range j 0
  have hb : I j 1 ≤ 2 := range j 1
  have hc : I j 2 ≤ 2 := range j 2
  rw [normZ_mul,normZ_mul,block_norm _ ha,block_norm _ hb,block_norm _ hc,D.na,D.nb,D.nc]

theorem primitive_content (D : PrimeWords) (sa sb sc : Bool) (u v w : ℕ) :
    EFEComposite.Primitive (conjugate sa D.a^u*conjugate sb D.b^v*conjugate sc D.c^w) := by
  have nA : normZ (conjugate sa D.a)=D.p := (conjugate_norm' _ _).trans D.na
  have nB : normZ (conjugate sb D.b)=D.q := (conjugate_norm' _ _).trans D.nb
  have nC : normZ (conjugate sc D.c)=D.r := (conjugate_norm' _ _).trans D.nc
  apply EFEComposite.primitive_mul
    (prime_pair_primitive D.hp D.hq D.pq D.po D.qo nA nB u v)
    (primitive_gaussian_power D.hr D.ro nC w)
  rw [normZ_mul,normZ_pow,normZ_pow,normZ_pow,nA,nB,nC]
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
  exact (Nat.coprime_pow_primes u w D.hp D.hr D.pr).mul_left
    (Nat.coprime_pow_primes v w D.hq D.hr D.qr)

theorem exponent_bound (D : PrimeWords) {I : Indices} (range : InRange I)
    (L : Layout (offset (words D I 0)) (offset (words D I 1))
      (offset (words D I 2)) (offset (words D I 3)))
    (nz : ∀ j, offset (words D I j)≠0)
    (o : Fin 4) (flip : Fin 3 → Bool) (sa sb sc : Bool) (u v w : ℕ)
    (eu : u≤ minExponent I 0 o flip sa) (ev : v≤ minExponent I 1 o flip sb)
    (ew : w≤ minExponent I 2 o flip sc) :
    ((D.p:ℤ)^u*D.q^v*D.r^w)^2 < K o*((D.p:ℤ)^6*D.q^2*D.r^2) := by
  let g := conjugate sa D.a^u*conjugate sb D.b^v*conjugate sc D.c^w
  have N : normZ g=(D.p:ℤ)^u*D.q^v*D.r^w := by
    simp only [g,normZ_mul,normZ_pow,conjugate_norm',D.na,D.nb,D.nc]
  have dvd (j : Fin 3) : g ∣ conjugate (flip j) (words D I (retained o j)) := by
    change g ∣ conjugate (flip j)
      (block D.a 6 (I (retained o j) 0)*block D.b 2 (I (retained o j) 1)*
        block D.c 2 (I (retained o j) 2))
    simp only [g,conjugate_mul']
    exact mul_dvd_mul (mul_dvd_mul
      (side_dvd_block I 0 _ D.a _ _ _ (eu.trans (min_le_side I 0 o flip sa j)))
      (side_dvd_block I 1 _ D.b _ _ _ (ev.trans (min_le_side I 1 o flip sb j))))
      (side_dvd_block I 2 _ D.c _ _ _ (ew.trans (min_le_side I 2 o flip sc j)))
  have choices (j : Fin 3) : g ∣ words D I (retained o j) ∨ g ∣ star (words D I (retained o j)) := by
    cases hf : flip j
    · exact Or.inl (by simpa only [hf,conjugate,if_false,Bool.false_eq_true] using dvd j)
    · exact Or.inr (by simpa only [hf,conjugate,if_true] using dvd j)
  have PP := positive_prime D.hp
  have QP := positive_prime D.hq
  have RP := positive_prime D.hr
  have h := layout_common_factor (g:=g) (primitive_content D sa sb sc u v w)
    (by rw [N]; exact (((odd_prime' D.po).pow.mul (odd_prime' D.qo).pow).mul (odd_prime' D.ro).pow))
    (show 0<(D.p:ℤ)^6*D.q^2*D.r^2 by positivity)
    (((odd_prime' D.po).pow.mul (odd_prime' D.qo).pow).mul (odd_prime' D.ro).pow)
    (norm_words D range) nz L o choices
  simpa only [K,N] using h

/-- Primitivity allows a single strictly interior index per prime row. -/
theorem single_interior {e p k} (H : Powers e p k) {x y : ℤ}
    (prim : Primitive (grid ((e:ℤ)^2) x y)) (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) x y i j))
    {a : Fin 3 → G} {I : Indices} (N : ∀ i, normZ (a i)=p i)
    (R : Represents a k I x y) (i : Fin 3) :
    AtMostOne (fun j => 0<I j i ∧ I j i<2*k i) := by
  have divBlock (j : Fin 4) (lo : 0<I j i) (hi : I j i<2*k i) :
      ((p i : ℕ):G) ∣ block (a i) (2*k i) (I j i) := by
    have E : ((p i : ℕ):G)=a i*star (a i) := by
      rw [←Int.cast_natCast,←N i,normZ_eq,Zsqrtd.norm_eq_mul_conj]
    rw [E]
    exact mul_dvd_mul (dvd_pow_self _ (by omega)) (dvd_pow_self _ (by omega))
  have divDir (j : Fin 4) (middle : 0<I j i ∧ I j i<2*k i) :
      (p i:ℤ) ∣ directions x y j := by
    have db := divBlock j middle.1 middle.2
    have dw : ((p i:ℕ):G) ∣ fullWord a k (I j) := by
      unfold fullWord
      fin_cases i
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left db _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right db _) _
      · exact dvd_mul_of_dvd_right db _
    have d := (dvd_pow_self (p i:ℤ) (by decide : 2≠0)).trans
      (FullPrime.rational_square_divides_offset (by simpa only [Int.cast_natCast] using dw))
    rcases abs_eq_abs.mp (R j).symm with a|a <;> rw [a]
    · exact d
    · exact dvd_neg.mpr d
  have split := MagicSquareCenter.primitive_center_prime_mod_four (H.prime i) (H.dvd_center i) prim sq
  intro l j a b
  by_contra ne
  exact MagicSquares.Witness.no_two_directions (H.prime i) (by omega) ne
    (MagicSquareCenter.primitive_center_prime_not_dvd_both_offsets prim (H.prime i) (H.dvd_center i))
    ⟨divDir l a,divDir j b⟩

#print axioms exponent_bound
#print axioms single_interior
end ThreePrimeResidual.CubedContent
