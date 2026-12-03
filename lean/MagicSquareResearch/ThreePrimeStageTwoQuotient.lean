import MagicSquareResearch.ThreePrimeLayoutContent
import MagicSquareResearch.ThreePrimeResidualAuditStageOneNamedCorner

/-! Aligned quotient heights from the named signed Gaussian words. -/
namespace ThreePrimeResidual.StageTwo

open Audit Physical FullPrime

abbrev NamedLayout (name : String) (a b c : G) : Prop :=
  let w := namedWord name a b c
  Layout (offset (w 0)) (offset (w 1)) (offset (w 2)) (offset (w 3))

def K (o : Fin 4) : ℤ := if o.val < 2 then 2 else 3

def side (z : G) (pos : Bool) : G := if pos then z else star z
def weight (pos : Bool) : ℤ := if pos then 1 else -1

theorem side_norm (z : G) (pos : Bool) : normZ (side z pos) = normZ z := by
  cases pos <;> simp [side,normZ_star]

theorem positive_prime {p : ℕ} (h : p.Prime) : 0 < (p:ℤ) := by
  exact_mod_cast h.pos

theorem odd_prime {p : ℕ} (h : p%2=1) : Odd (p:ℤ) := by
  exact_mod_cast Nat.odd_iff.mpr h

theorem prime_pair_primitive {p q : ℕ} {a b : G}
    (hp : p.Prime) (hq : q.Prime) (ne : p≠q) (po : p%2=1) (qo : q%2=1)
    (na : normZ a=p) (nb : normZ b=q) (m n : ℕ) :
    EFEComposite.Primitive (a^m*b^n) := by
  apply EFEComposite.primitive_mul
    (primitive_gaussian_power hp po na m) (primitive_gaussian_power hq qo nb n)
  rw [normZ_pow,normZ_pow,na,nb]
  simpa only [Int.natAbs_pow,Int.natAbs_natCast] using
    ((Nat.coprime_primes hp hq).mpr ne).pow m n

private theorem factor_norm (z : G) (k : ℕ) {j : ℤ} (lo : -(k:ℤ)≤j) (hi : j≤k) :
    normZ (factor z k j)=(normZ z)^(2*k) := by
  rw [factor,normZ_mul,normZ_pow,normZ_pow,normZ_star,←pow_add]
  congr 1
  omega

theorem first_weight (name : String) (j : Fin 4) :
    namedWeights name 0 j=-1 ∨ namedWeights name 0 j=-2 := by
  let m : ℕ := if name.toList[1]?=some '0' then 0 else 2
  change (if (j:ℕ)=m then (-1:ℤ) else -2)=-1 ∨ (if (j:ℕ)=m then (-1:ℤ) else -2)=-2
  by_cases h : (j:ℕ)=m <;> simp [h]

private theorem lower_weight (name : String) (i : Fin 3) (j : Fin 4) (ne : i≠0) :
    -1≤namedWeights name i j ∧ namedWeights name i j≤1 := by
  unfold namedWeights
  simp only [if_neg ne]
  split <;> decide

theorem word_norm (name : String) (a b c : G) (j : Fin 4) :
    normZ (namedWord name a b c j)=normZ a^4*normZ b^2*normZ c^2 := by
  have P := first_weight name j
  have Q := lower_weight name 1 j (by decide)
  have R := lower_weight name 2 j (by decide)
  have A := factor_norm a 2 (j:=namedWeights name 0 j) (by omega) (by omega)
  have B := factor_norm b 1 Q.1 Q.2
  have C := factor_norm c 1 R.1 R.2
  norm_num at A B C
  rw [namedWord,normZ_mul,normZ_mul,A,B,C]

theorem named_common_bound {name : String} {p q r : ℕ} {a b c g : G}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (po : p%2=1) (qo : q%2=1) (ro : r%2=1) (na : normZ a=p) (nb : normZ b=q) (nc : normZ c=r)
    (o : Fin 4) (prim : EFEComposite.Primitive g) (odd : Odd (normZ g))
    (divides : ∀ i : Fin 3, g ∣ namedWord name a b c (retained o i))
    (layout : NamedLayout name a b c) :
    (normZ g)^2 < K o*((p:ℤ)^4*q^2*r^2) := by
  have pp := positive_prime hp
  have qp := positive_prime hq
  have rp := positive_prime hr
  apply layout_common_factor prim odd (by positivity)
    (((odd_prime po).pow.mul (odd_prime qo).pow).mul (odd_prime ro).pow)
    (fun j => by rw [word_norm,na,nb,nc])
    (fun j => AuditStageOne.named_offset_ne_zero name j hp hq hr pq pr qr po na nb nc)
    layout o (fun i => Or.inl (divides i))

theorem first_divisor_factor (a : G) {j : ℤ} (h : j = -1 ∨ j = -2) :
    ∃ u : G, factor a 2 j = (star a)^3*u := by
  rcases h with rfl|rfl
  · exact ⟨a,by norm_num [factor,Int.toNat]; ring⟩
  · exact ⟨star a,by norm_num [factor,Int.toNat]; ring⟩

theorem lower_full_factor (b : G) (pos : Bool) :
    factor b 1 (weight pos) = (side b pos)^2 := by
  cases pos <;> simp [factor,side,weight,Int.toNat]

theorem lower_divisor_factor (b : G) (pos : Bool) {j : ℤ} (h : j=0 ∨ j=weight pos) :
    ∃ u : G, factor b 1 j = side b pos*u := by
  rcases h with rfl|rfl
  · cases pos
    · exact ⟨b,by norm_num [factor,side]; ring⟩
    · exact ⟨star b,by norm_num [factor,side]⟩
  · exact ⟨side b pos,by rw [lower_full_factor,pow_two]⟩

/-- Aligned lower row and intermediate first-row divisor. -/
theorem aligned_lower_quotient {name : String} {p q r : ℕ} {a b c : G}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (po : p%2=1) (qo : q%2=1) (ro : r%2=1) (na : normZ a=p) (nb : normZ b=q) (nc : normZ c=r)
    (o : Fin 4) (pos sw : Bool)
    (aligned : ∀ i : Fin 3, namedWeights name (if sw then 2 else 1) (retained o i) = weight pos)
    (layout : NamedLayout name a b c) :
    (p:ℤ)^2*(if sw then (r:ℤ)^2 else (q:ℤ)^2) < K o*(if sw then (q:ℤ)^2 else (r:ℤ)^2) := by
  let z := side (if sw then c else b) pos
  let s := if sw then r else q
  let g := (star a)^3*z^2
  have ht : s.Prime := by cases sw <;> assumption
  have so : s%2=1 := by cases sw <;> assumption
  have ps : p≠s := by cases sw <;> assumption
  have nz : normZ z=s := by cases sw <;> simp [z,s,side_norm,nb,nc]
  have na' : normZ (star a)=p := by rw [normZ_star,na]
  have ng : normZ g=(p:ℤ)^3*s^2 := by rw [normZ_mul,normZ_pow,normZ_pow,na',nz]
  have dv (i : Fin 3) : g ∣ namedWord name a b c (retained o i) := by
    let j := retained o i
    obtain ⟨u,hu⟩ := first_divisor_factor a (first_weight name j)
    have h := aligned i
    cases sw
    · change namedWeights name 1 j=weight pos at h
      refine ⟨u*factor c 1 (namedWeights name 2 j),?_⟩
      rw [namedWord,hu,h,lower_full_factor]
      dsimp [g,z]
      ring
    · change namedWeights name 2 j=weight pos at h
      refine ⟨u*factor b 1 (namedWeights name 1 j),?_⟩
      rw [namedWord,hu,h,lower_full_factor]
      dsimp [g,z]
      ring
  have B := named_common_bound hp hq hr pq pr qr po qo ro na nb nc o
    (prime_pair_primitive hp ht ps po so na' nz 3 2)
    (by rw [ng]; exact ((odd_prime po).pow).mul (odd_prime so).pow) dv layout
  rw [ng] at B
  have pp := positive_prime hp
  have qp := positive_prime hq
  have rp := positive_prime hr
  cases sw
  · change (p:ℤ)^2*(q:ℤ)^2 < K o*(r:ℤ)^2
    apply lt_of_mul_lt_mul_left (a:=(p:ℤ)^4*q^2) _ (by positivity)
    dsimp [s] at B
    linear_combination B
  · change (p:ℤ)^2*(r:ℤ)^2 < K o*(q:ℤ)^2
    apply lt_of_mul_lt_mul_left (a:=(p:ℤ)^4*r^2) _ (by positivity)
    dsimp [s] at B
    linear_combination B

/-- Aligned first row and balanced q-divisor. -/
theorem aligned_first_quotient {name : String} {p q r : ℕ} {a b c : G}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (po : p%2=1) (qo : q%2=1) (ro : r%2=1) (na : normZ a=p) (nb : normZ b=q) (nc : normZ c=r)
    (o : Fin 4) (pos : Bool)
    (aligned : ∀ i : Fin 3, namedWeights name 0 (retained o i) = -2)
    (same : ∀ i : Fin 3, namedWeights name 1 (retained o i) = 0 ∨
      namedWeights name 1 (retained o i) = weight pos)
    (layout : NamedLayout name a b c) : (p:ℤ)^4 < K o*(r:ℤ)^2 := by
  let z := side b pos
  let g := (star a)^4*z^1
  have nz : normZ z=q := (side_norm b pos).trans nb
  have na' : normZ (star a)=p := by rw [normZ_star,na]
  have ng : normZ g=(p:ℤ)^4*q := by rw [normZ_mul,normZ_pow,normZ_pow,na',nz,pow_one]
  have dv (i : Fin 3) : g ∣ namedWord name a b c (retained o i) := by
    obtain ⟨u,hu⟩ := lower_divisor_factor b pos (same i)
    refine ⟨u*factor c 1 (namedWeights name 2 (retained o i)),?_⟩
    rw [namedWord,hu,aligned i]
    norm_num [factor,g,z,Int.toNat]
    ring
  have B := named_common_bound hp hq hr pq pr qr po qo ro na nb nc o
    (prime_pair_primitive hp hq pq po qo na' nz 4 1)
    (by rw [ng]; exact (odd_prime po).pow.mul (odd_prime qo)) dv layout
  rw [ng] at B
  have pp := positive_prime hp
  have qp := positive_prime hq
  apply lt_of_mul_lt_mul_left (a:=(p:ℤ)^4*q^2) _ (by positivity)
  linear_combination B

#print axioms aligned_lower_quotient
#print axioms aligned_first_quotient

end ThreePrimeResidual.StageTwo

