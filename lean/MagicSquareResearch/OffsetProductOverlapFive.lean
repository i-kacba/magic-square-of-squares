import MagicSquareResearch.OffsetProductOverlapValuations
import MagicSquareResearch.FiveFactorDenominators

/-! Exact offset and denominator valuations for the two five-factor families. -/

namespace MagicSquareCenter.OffsetProductOverlap

open PhaseRelations

/-- All columns except the indicated one retain the full denominator exponent. -/
def OtherColumns (e : ℕ) (a b : ℤ) (p : ℕ) (j : Fin 4) (full : ℕ) : Prop :=
  ∀ l, l ≠ j → (directions a b l).natAbs.factorization p = 0 ∧
    (offsetDens e a b l).factorization p = full

/-- A positive offset valuation below the cap singles out one column. -/
def ExactColumn (e : ℕ) (a b : ℤ) (p v den full : ℕ) : Prop :=
  ∃ j : Fin 4, (directions a b j).natAbs.factorization p = v ∧
    (offsetDens e a b j).factorization p = den ∧ OtherColumns e a b p j full

/-- If the overlap exponent vanishes, either all offsets are units at this prime
or a unique direction absorbs at least the whole center-square prime power. -/
def NoOverlapColumn (e : ℕ) (a b : ℤ) (p full : ℕ) : Prop :=
  (∀ j, (directions a b j).natAbs.factorization p = 0 ∧
    (offsetDens e a b j).factorization p = full) ∨
  (∃ j : Fin 4, full ≤ (directions a b j).natAbs.factorization p ∧
    (offsetDens e a b j).factorization p = 0 ∧ OtherColumns e a b p j full)

theorem no_overlap_column {e p : ℕ} {a b : ℤ} (he : 0 < e) (hp : p.Prime) (pe : p ∣ e)
    (prim : Primitive (grid ((e : ℤ)^2) a b))
    (distinct : (grid ((e : ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j))
    (overlap : (denominatorOverlap (offsetDens e a b)).factorization p = 0) :
    NoOverlapColumn e a b p (2 * e.factorization p) := by
  obtain ⟨j, hj, others⟩ := content_direction he hp pe prim distinct sq
  have E := overlap_exponent he prim sq p
  dsimp only at E
  rw [overlap, ← hj] at E
  have cap : 0 < 2 * e.factorization p := by
    have := hp.factorization_pos_of_dvd he.ne' pe
    omega
  have unit (l) (hl : (directions a b l).natAbs.factorization p = 0) :
      (directions a b l).natAbs.factorization p = 0 ∧
        (offsetDens e a b l).factorization p = 2 * e.factorization p :=
    ⟨hl, by rw [denominator_exponent he distinct, hl, Nat.sub_zero]⟩
  by_cases z : (directions a b j).natAbs.factorization p = 0
  · left
    intro l
    by_cases ne : l = j
    · exact unit l (ne.symm ▸ z)
    · exact unit l (others l ne)
  · right
    have large : 2 * e.factorization p ≤ (directions a b j).natAbs.factorization p := by omega
    exact ⟨j, large, by rw [denominator_exponent he distinct, Nat.sub_eq_zero_of_le large],
      fun l ne => unit l (others l ne)⟩

theorem three_prime_depths {e p q r i j : ℕ} (root : e = p^i * q^j * r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (t : ℕ) :
    e.factorization t = (if t = p then i else 0) + (if t = q then j else 0) +
      (if t = r then 1 else 0) := by
  rw [root, Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)) hr.ne_zero,
    Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
    hp.factorization_pow, hq.factorization_pow, hr.factorization]
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  have swap (u v n : ℕ) : (if u = v then n else 0) = (if v = u then n else 0) := by
    by_cases h : u = v
    · subst v
      rfl
    · simp [h, Ne.symm h]
  rw [swap p t i, swap q t j, swap r t 1]

private theorem center_prime_of_depth {e p : ℕ} (h : 0 < e.factorization p) : p ∣ e := by
  by_contra hn
  rw [Nat.factorization_eq_zero_of_not_dvd hn] at h
  omega

private theorem centered_five_factor_data {g : Fin 3 → Fin 3 → ℤ} {s : ℤ}
    (lines : Lines g s) (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    {e p q r i j : ℕ} (center : g 1 1 = (e : ℤ)^2) (root : e = p^i * q^j * r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (depth : i + j + 1 ≤ 5) :
    let G := grid ((e : ℤ)^2) (g 0 0 - g 1 1) (g 0 2 - g 1 1)
    0 < e ∧ Primitive G ∧ G.Injective2 ∧ ∀ u v, PositiveSquare (G u v) := by
  obtain ⟨he, normal⟩ := AllScalesPhase.centered_of_lines lines center (sq 1 1).1
  have prim := primitive_three_prime_powers_of_total_five lines distinct sq center
    (show e = p^i * q^j * r^1 by simpa using root) hp hq hr depth
  exact ⟨he, normal ▸ prim, normal ▸ distinct, normal ▸ sq⟩

private theorem partial_column_of_overlap {e p : ℕ} {a b : ℤ} (he : 0 < e) (hp : p.Prime)
    (prim : Primitive (grid ((e : ℤ)^2) a b))
    (distinct : (grid ((e : ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j))
    (overlap : (denominatorOverlap (offsetDens e a b)).factorization p = 2) :
    ExactColumn e a b p 2 (2 * e.factorization p - 2) (2 * e.factorization p) ∨
    ExactColumn e a b p (2 * e.factorization p - 2) 2 (2 * e.factorization p) := by
  let k := e.factorization p
  let v := (offsetContent e a b).factorization p
  have E := overlap_exponent he prim sq p
  change _ = min v (2*k-v) at E
  rw [overlap] at E
  have pe : p ∣ e := center_prime_of_depth (by change 0 < k; omega)
  have ex := exact_direction_of_partial_content he hp pe prim distinct sq (v := v) rfl
    (by change v < 2*k; omega)
  change ExactColumn e a b p v (2*k-v) (2*k) at ex
  change ExactColumn e a b p 2 (2*k-2) (2*k) ∨ ExactColumn e a b p (2*k-2) 2 (2*k)
  have alt : v = 2 ∨ v = 2*k-2 := by omega
  rcases alt with V | V
  · rw [V] at ex
    exact Or.inl ex
  · right
    have eq : 2*k-(2*k-2) = 2 := by omega
    rw [V, eq] at ex
    exact ex

/-- For p³qr there is one p-direction. Its offset/denominator exponents
are either (2,4) or (4,2). The simple factors have no partial directions. -/
theorem five_factor_cubed_offsets {g : Fin 3 → Fin 3 → ℤ} {s : ℤ}
    (lines : Lines g s) (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    {e p q r : ℕ} (center : g 1 1 = (e : ℤ)^2) (root : e = p^3 * q * r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) :
    let a := g 0 0 - g 1 1
    let b := g 0 2 - g 1 1
    denominatorOverlap (offsetDens e a b) = p^2 ∧
      (ExactColumn e a b p 2 4 6 ∨ ExactColumn e a b p 4 2 6) ∧
      NoOverlapColumn e a b q 2 ∧ NoOverlapColumn e a b r 2 := by
  intro a b
  have root' : e = p^3 * q^1 * r := by simpa using root
  obtain ⟨he, prim, D, S⟩ := centered_five_factor_data lines distinct sq center root' hp hq hr (by decide)
  have O : denominatorOverlap (offsetDens e a b) = p^2 := by
    simpa [a, b] using five_factor_denominator_values lines distinct sq center root' hp hq hr pq pr qr
      (Or.inl ⟨rfl, rfl⟩)
  have depth := three_prime_depths root' hp hq hr
  have dp : e.factorization p = 3 := by simp [depth, pq, pr]
  have dq : e.factorization q = 1 := by simp [depth, pq.symm, qr]
  have dr : e.factorization r = 1 := by simp [depth, pr.symm, qr.symm]
  have pv : (denominatorOverlap (offsetDens e a b)).factorization p = 2 := by
    rw [O, Nat.factorization_pow_self hp]
  have qv : (denominatorOverlap (offsetDens e a b)).factorization q = 0 := by
    simp [O, hp.factorization_pow, pq]
  have rv : (denominatorOverlap (offsetDens e a b)).factorization r = 0 := by
    simp [O, hp.factorization_pow, pr]
  refine ⟨O, ?_, ?_, ?_⟩
  · simpa [dp] using partial_column_of_overlap he hp prim D S pv
  · simpa [dq] using no_overlap_column he hq (center_prime_of_depth (dq.symm ▸ Nat.one_pos)) prim D S qv
  · simpa [dr] using no_overlap_column he hr (center_prime_of_depth (dr.symm ▸ Nat.one_pos)) prim D S rv

/-- For p²q²r the primes recorded by C each have one offset/denominator pair
(2,2). The remaining primes have either full denominator exponents everywhere
or one direction with denominator exponent zero. -/
theorem five_factor_double_pair_offsets {g : Fin 3 → Fin 3 → ℤ} {s : ℤ}
    (lines : Lines g s) (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    {e p q r : ℕ} (center : g 1 1 = (e : ℤ)^2) (root : e = p^2 * q^2 * r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) :
    let a := g 0 0 - g 1 1
    let b := g 0 2 - g 1 1
    let C := denominatorOverlap (offsetDens e a b)
    NoOverlapColumn e a b r 2 ∧
      ((C = p^2 ∧ ExactColumn e a b p 2 2 4 ∧ NoOverlapColumn e a b q 4) ∨
       (C = q^2 ∧ NoOverlapColumn e a b p 4 ∧ ExactColumn e a b q 2 2 4) ∨
       (C = (p*q)^2 ∧ ExactColumn e a b p 2 2 4 ∧ ExactColumn e a b q 2 2 4)) := by
  intro a b C
  obtain ⟨he, prim, D, S⟩ := centered_five_factor_data lines distinct sq center root hp hq hr (by decide)
  have O : C = p^2 ∨ C = q^2 ∨ C = (p*q)^2 := by
    simpa [a, b, C] using five_factor_denominator_values lines distinct sq center root hp hq hr pq pr qr
      (Or.inr ⟨rfl, rfl⟩)
  have depth := three_prime_depths root hp hq hr
  have dp : e.factorization p = 2 := by simp [depth, pq, pr]
  have dq : e.factorization q = 2 := by simp [depth, pq.symm, qr]
  have dr : e.factorization r = 1 := by simp [depth, pr.symm, qr.symm]
  have absent (t : ℕ) (ht : t.Prime) (k : ℕ) (hd : e.factorization t = k) (hk : 0 < k)
      (z : C.factorization t = 0) : NoOverlapColumn e a b t (2*k) := by
    simpa [hd] using no_overlap_column he ht (center_prime_of_depth (hd.symm ▸ hk)) prim D S z
  have present (t : ℕ) (ht : t.Prime) (hd : e.factorization t = 2) (z : C.factorization t = 2) :
      ExactColumn e a b t 2 2 4 := by
    simpa [hd] using partial_column_of_overlap he ht prim D S z
  rcases O with O | O | O
  · have rv : C.factorization r = 0 := by simp [O, hp.factorization_pow, pr]
    refine ⟨absent r hr 1 dr (by decide) rv, Or.inl ⟨O, present p hp dp ?_, absent q hq 2 dq (by decide) ?_⟩⟩
    · rw [O, Nat.factorization_pow_self hp]
    · simp [O, hp.factorization_pow, pq]
  · have rv : C.factorization r = 0 := by simp [O, hq.factorization_pow, qr]
    refine ⟨absent r hr 1 dr (by decide) rv, Or.inr (Or.inl ⟨O, absent p hp 2 dp (by decide) ?_, present q hq dq ?_⟩)⟩
    · simp [O, hq.factorization_pow, pq.symm]
    · rw [O, Nat.factorization_pow_self hq]
  · have fac (t : ℕ) : C.factorization t = (if p = t then 2 else 0) + (if q = t then 2 else 0) := by
      rw [O, mul_pow, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
        hp.factorization_pow, hq.factorization_pow, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
    have rv : C.factorization r = 0 := by simp [fac, pr, qr]
    exact ⟨absent r hr 1 dr (by decide) rv,
      Or.inr (Or.inr ⟨O, present p hp dp (by simp [fac, pq.symm]), present q hq dq (by simp [fac, pq])⟩)⟩

#print axioms no_overlap_column
#print axioms three_prime_depths
#print axioms five_factor_cubed_offsets
#print axioms five_factor_double_pair_offsets

end MagicSquareCenter.OffsetProductOverlap
