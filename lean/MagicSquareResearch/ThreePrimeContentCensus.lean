import MagicSquareResearch.ThreePrimeStageTwoQuotient

/-! Common primitive content for arbitrary retained-word orientations. -/
namespace ThreePrimeResidual.ContentCensus
open Audit Physical FullPrime StageTwo

def conjugate (f : Bool) (z : G) : G := if f then star z else z

/-- Exponent on one side of row i, after the whole column is oriented. -/
def sideExponent (name : String) (i : Fin 3) (j : Fin 4) (flip side : Bool) : ℕ :=
  ((AuditStageOne.block i : ℤ) + signed side (signed flip (namedWeights name i j))).toNat

/-- The matching prime can be removed from every word up to its smallest exponent. -/
def minimumExponent (name : String) (i : Fin 3) (o : Fin 4)
    (flip : Fin 3 → Bool) (side : Bool) : ℕ :=
  min (sideExponent name i (retained o 0) (flip 0) side)
    (min (sideExponent name i (retained o 1) (flip 1) side)
      (sideExponent name i (retained o 2) (flip 2) side))

private theorem minimum_le (name : String) (i : Fin 3) (o : Fin 4)
    (flip : Fin 3 → Bool) (side : Bool) (j : Fin 3) :
    minimumExponent name i o flip side ≤ sideExponent name i (retained o j) (flip j) side := by
  fin_cases j
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

private theorem conjugate_mul (f : Bool) (z w : G) :
    conjugate f (z*w) = conjugate f z * conjugate f w := by
  cases f <;> simp [conjugate,star_mul,mul_comm]

private theorem conjugate_norm (f : Bool) (z : G) : normZ (conjugate f z) = normZ z := by
  cases f <;> simp [conjugate,normZ_star]

private theorem side_dvd (z : G) (k w : ℤ) (m : ℕ) (flip side : Bool)
    (h : m ≤ (k + signed side (signed flip w)).toNat) :
    conjugate side z ^ m ∣ conjugate flip (factor z k w) := by
  cases flip <;> cases side <;>
    simp [conjugate,factor,signed,star_mul,star_pow,sub_eq_add_neg] at h ⊢
  · exact dvd_mul_of_dvd_left (pow_dvd_pow _ h) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow _ h) _
  · exact dvd_mul_of_dvd_left (pow_dvd_pow _ h) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow _ h) _

/-- Every deletion and every independent conjugation of the three retained
words gives its monomial bound. The side of each prime may be chosen
independently. -/
theorem named_exponent_bound {name : String} {p q r : ℕ} {a b c : G}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (po : p%2=1) (qo : q%2=1) (ro : r%2=1)
    (na : normZ a=p) (nb : normZ b=q) (nc : normZ c=r)
    (layout : NamedLayout name a b c) (o : Fin 4) (flip : Fin 3 → Bool)
    (sa sb sc : Bool) (u v w : ℕ)
    (eu : u ≤ minimumExponent name 0 o flip sa)
    (ev : v ≤ minimumExponent name 1 o flip sb)
    (ew : w ≤ minimumExponent name 2 o flip sc) :
    ((p:ℤ)^u*q^v*r^w)^2 < K o*((p:ℤ)^4*q^2*r^2) := by
  let A := conjugate sa a
  let B := conjugate sb b
  let C := conjugate sc c
  let g := A^u*B^v*C^w
  have nA : normZ A=p := (conjugate_norm _ _).trans na
  have nB : normZ B=q := (conjugate_norm _ _).trans nb
  have nC : normZ C=r := (conjugate_norm _ _).trans nc
  have N : normZ g=(p:ℤ)^u*q^v*r^w := by
    simp [g,normZ_mul,normZ_pow,nA,nB,nC]
  have prim : EFEComposite.Primitive g := by
    apply EFEComposite.primitive_mul
      (prime_pair_primitive hp hq pq po qo nA nB u v)
      (primitive_gaussian_power hr ro nC w)
    rw [normZ_mul,normZ_pow,normZ_pow,normZ_pow,nA,nB,nC]
    simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
    exact (Nat.coprime_pow_primes u w hp hr pr).mul_left (Nat.coprime_pow_primes v w hq hr qr)
  have dvd (j : Fin 3) : g ∣ conjugate (flip j) (namedWord name a b c (retained o j)) := by
    simp only [g,namedWord,conjugate_mul]
    apply mul_dvd_mul (mul_dvd_mul ?_ ?_) ?_
    · apply side_dvd
      exact eu.trans (minimum_le name 0 o flip sa j)
    · apply side_dvd
      exact ev.trans (minimum_le name 1 o flip sb j)
    · apply side_dvd
      exact ew.trans (minimum_le name 2 o flip sc j)
  have choices (j : Fin 3) :
      g ∣ namedWord name a b c (retained o j) ∨ g ∣ star (namedWord name a b c (retained o j)) := by
    cases hf : flip j
    · exact Or.inl (by simpa only [hf,conjugate,if_false,Bool.false_eq_true] using dvd j)
    · exact Or.inr (by simpa only [hf,conjugate,if_true] using dvd j)
  have pp := positive_prime hp
  have qp := positive_prime hq
  have rp := positive_prime hr
  have h := layout_common_factor (g:=g) prim
    (by rw [N]; exact (((odd_prime po).pow.mul (odd_prime qo).pow).mul (odd_prime ro).pow))
    (show 0<(p:ℤ)^4*q^2*r^2 by positivity)
    (((odd_prime po).pow.mul (odd_prime qo).pow).mul (odd_prime ro).pow)
    (fun j => by rw [word_norm,na,nb,nc])
    (fun j => AuditStageOne.named_offset_ne_zero name j hp hq hr pq pr qr po na nb nc)
    layout o choices
  simpa only [K,N] using h

#print axioms named_exponent_bound
end ThreePrimeResidual.ContentCensus
