import MagicSquareResearch.CenterPrimeSupport
import MagicSquareResearch.SmallestRootNorm
import MagicSquareResearch.WitnessDescent

/-! A primitive magic square of positive squares has at least five root primes. -/

namespace MagicSquareCenter.SmallestRootSupport

private def plusCell (j : Fin 4) : Fin 3 × Fin 3 :=
  ![(0, 0), (0, 2), (2, 1), (1, 2)] j

private def minusCell (j : Fin 4) : Fin 3 × Fin 3 :=
  ![(2, 2), (2, 0), (0, 1), (1, 0)] j

private theorem plus_value (c a b : ℤ) (j : Fin 4) :
    grid c a b (plusCell j).1 (plusCell j).2 = c + directions a b j := by
  fin_cases j <;> simp [grid, plusCell, directions] <;> ring

private theorem minus_value (c a b : ℤ) (j : Fin 4) :
    grid c a b (minusCell j).1 (minusCell j).2 = c - directions a b j := by
  fin_cases j <;> simp [grid, minusCell, directions] <;> ring

private theorem shared_prime_dvd_center {p e u v : ℕ} (hp : p.Prime)
    (huv : u^2 + v^2 = 2*e^2) (hu : p ∣ u) (hv : p ∣ v) : p ∣ e := by
  have hd : p^2 ∣ 2*e^2 := huv ▸ dvd_add (pow_dvd_pow_of_dvd hu 2) (pow_dvd_pow_of_dvd hv 2)
  by_cases hp2 : p = 2
  · subst p
    obtain ⟨n, hn⟩ := hd
    exact Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ e^2 from ⟨n, by omega⟩)
  · have h := (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)).trans hd
    exact hp.dvd_of_dvd_pow ((hp.dvd_mul.mp h).resolve_left
      (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)))

private theorem prime_dvd_direction {p e u : ℕ} {d : ℤ} (pe : p ∣ e) (pu : p ∣ u)
    (h : (u : ℤ)^2 = (e : ℤ)^2+d) : (p : ℤ) ∣ d := by
  rw [show d = (u : ℤ)^2-(e : ℤ)^2 by linarith only [h]]
  have hbase := dvd_pow_self (p : ℤ) (by decide : (2 : ℕ) ≠ 0)
  exact dvd_sub (hbase.trans (pow_dvd_pow_of_dvd (by exact_mod_cast pu) 2))
    (hbase.trans (pow_dvd_pow_of_dvd (by exact_mod_cast pe) 2))

private theorem pure_smaller_root {p e u v : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : 0 < e) (hu : 0 < u) (huv : u < v) (hs : u^2+v^2 = 2*e^2)
    (su : ∀ q : ℕ, q.Prime → q ∣ u → q = p)
    (sv : ∀ q : ℕ, q.Prime → q ∣ v → q = p) :
    u = p^e.factorization p := by
  let k := u.primeFactorsList.length
  let l := v.primeFactorsList.length
  have uk : u = p^k := Nat.eq_prime_pow_of_unique_prime_dvd hu.ne' (su _)
  have vl : v = p^l := Nat.eq_prime_pow_of_unique_prime_dvd (hu.trans huv).ne' (sv _)
  have hkl : k < l := by
    by_contra! h
    exact (not_le_of_gt huv) (by rw [uk, vl]; exact Nat.pow_le_pow_right hp.pos h)
  let c := 1+p^(2*(l-k))
  have hfree : ¬ p ∣ c := by
    intro hd
    change p ∣ 1+p^(2*(l-k)) at hd
    have powdiv : p ∣ p^(2*(l-k)) := dvd_pow_self p (by omega)
    exact hp.not_dvd_one ((Nat.dvd_add_iff_left (m:=1) powdiv).mpr hd)
  have hf : p^(2*k)*c = 2*e^2 := by
    rw [uk, vl, ← pow_mul, ← pow_mul] at hs
    dsimp [c]
    rw [mul_add, mul_one, ← pow_add, show 2*k+2*(l-k)=l*2 by omega,
      show 2*k=k*2 by omega]
    exact hs
  have ht : ¬ p ∣ 2 := fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  have left_val : (p^(2*k)*c).factorization p = 2*k := by
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (show c ≠ 0 by dsimp [c]; omega),
      Finsupp.add_apply, Nat.factorization_pow_self hp,
      Nat.factorization_eq_zero_of_not_dvd hfree, add_zero]
  have right_val : (2*e^2).factorization p = 2*e.factorization p := by
    rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) (pow_ne_zero _ he.ne'),
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd ht, zero_add,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have hval : 2*k = 2*e.factorization p := left_val.symm.trans (hf ▸ right_val)
  exact uk.trans (congrArg (p ^ ·) (show k = e.factorization p by omega))

/-- The factor count is for the product of the nine actual roots of a
primitive square grid with pairwise distinct entries. -/
theorem grid_root_product_five_primes {e : ℕ} {a b : ℤ} {root : Fin 3 → Fin 3 → ℕ}
    (he : 0 < e) (distinct : (grid ((e : ℤ)^2) a b).Injective2)
    (pos : ∀ i j, 0 < root i j)
    (square : ∀ i j, grid ((e : ℤ)^2) a b i j = (root i j : ℤ)^2)
    (primitive : Primitive (grid ((e : ℤ)^2) a b)) :
    5 ≤ (∏ i : Fin 3, ∏ j : Fin 3, root i j).primeFactors.card := by
  classical
  let E := (e : ℤ)^2
  let d := directions a b
  let r (j : Fin 4) := root (plusCell j).1 (plusCell j).2
  let s (j : Fin 4) := root (minusCell j).1 (minusCell j).2
  let P := ∏ i : Fin 3, ∏ j : Fin 3, root i j
  have hsquare (i j : Fin 3) : PositiveSquare (grid E a b i j) :=
    ⟨by rw [square]; exact sq_pos_of_pos (by exact_mod_cast pos i j), root i j, square i j⟩
  have ha : a ≠ 0 := by
    intro h
    have H := distinct (show grid E a b 0 0 = grid E a b 1 1 by simp [grid, h])
    exact (by decide : (0 : Fin 3) ≠ 1) H.1
  have hb : b ≠ 0 := by
    intro h
    have H := distinct (show grid E a b 0 2 = grid E a b 1 1 by simp [grid, h])
    exact (by decide : (0 : Fin 3) ≠ 1) H.1
  obtain ⟨u, hu, hmin, _, hleast, _⟩ :=
    SmallestRootNorm.grid_smallest_root_bound he ha hb hsquare
  have root_gt_one (i j : Fin 3) : 1 < root i j := by
    have h := hleast i j
    rw [square] at h
    by_contra! h'
    have hc : (root i j : ℤ) ≤ 1 := by exact_mod_cast h'
    have hb := pow_le_pow_left₀ (show 0 ≤ (root i j : ℤ) by positivity) hc 2
    have hu' : (1 : ℤ) < (u : ℤ) := by exact_mod_cast hu
    have ha := pow_lt_pow_left₀ hu' (by norm_num) (by decide : (2 : ℕ) ≠ 0)
    exact (not_lt_of_ge (h.trans hb)) ha
  have hsmall : ∃ j : Fin 4, 2*|d j| < E := by
    have hu2 : 0 < (u : ℤ)^2 := by positivity
    rcases le_total |a| |b| with h | h
    · exact ⟨0, by change 2*|a| < E; linarith only [hmin, hu2, h]⟩
    · exact ⟨1, by change 2*|b| < E; linarith only [hmin, hu2, h]⟩
  have hr (j : Fin 4) : (r j : ℤ)^2 = E+d j :=
    (square _ _).symm.trans (plus_value E a b j)
  have hs (j : Fin 4) : (s j : ℤ)^2 = E-d j :=
    (square _ _).symm.trans (minus_value E a b j)
  have opposite (j : Fin 4) : r j ^ 2 + s j ^ 2 = 2*e^2 := by
    exact_mod_cast (show (r j : ℤ)^2 + (s j : ℤ)^2 = 2*(e : ℤ)^2 by
      change _ = 2*E
      linarith only [hr j, hs j])
  have pair_ne (j : Fin 4) : r j ≠ s j := by
    intro h
    have eq := distinct ((square _ _).trans ((congrArg (fun n : ℕ => (n : ℤ)^2) h).trans
      (square _ _).symm))
    exact (show plusCell j ≠ minusCell j by fin_cases j <;> decide) (Prod.ext eq.1 eq.2)
  have odd := primitive_center_odd primitive hsquare
  have center_prime_ne_two {p : ℕ} (pd : p ∣ e) : p ≠ 2 := by
    rintro rfl
    exact odd.not_two_dvd_nat pd
  have ppos : 0 < P := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => pos i j
  have prime_in_product {p : ℕ} (hp : p.Prime) {i j : Fin 3} (h : p ∣ root i j) :
      p ∈ P.primeFactors := by
    apply Nat.mem_primeFactors.mpr
    exact ⟨hp, h.trans ((Finset.dvd_prod_of_mem (root i) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ j : Fin 3, root i j) (Finset.mem_univ i))), ppos.ne'⟩
  have center_root : root 1 1 = e := by
    apply Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0)
    exact_mod_cast (show (root 1 1 : ℤ)^2 = (e : ℤ)^2 by simpa [grid] using (square 1 1).symm)
  have center_subset : e.primeFactors ⊆ P.primeFactors := by
    intro p hp
    obtain ⟨prime, dvd, _⟩ := Nat.mem_primeFactors.mp hp
    exact prime_in_product prime (show p ∣ root 1 1 by rwa [center_root])
  have center_card : 3 ≤ e.primeFactors.card := by
    have h := (center_prime_support ⟨a, b, he, distinct, hsquare⟩).1
    refine h.trans (Finset.card_le_card ?_)
    intro p hp
    obtain ⟨prime, dvd⟩ := (Nat.mem_primeFactorsList he.ne').mp
      (List.mem_filter.mp (List.mem_toFinset.mp hp)).1
    exact Nat.mem_primeFactors.mpr ⟨prime, dvd, he.ne'⟩
  change 5 ≤ P.primeFactors.card
  by_contra! cap
  have outside : (P.primeFactors \ e.primeFactors).card ≤ 1 := by
    rw [Finset.card_sdiff_of_subset center_subset]
    omega
  have prime_divides_direction {p : ℕ} {j : Fin 4} (pd : p ∣ e)
      (h : p ∣ r j ∨ p ∣ s j) : (p : ℤ) ∣ d j := by
    rcases h with h | h
    · exact prime_dvd_direction pd h (hr j)
    · apply dvd_neg.mp
      exact prime_dvd_direction pd h (by linarith only [hs j] : (s j : ℤ)^2 = E+(-d j))
  -- An uncovered pair would share the only prime outside the center.
  have ray_prime (j : Fin 4) : ∃ p : e.primeFactors, ((p : ℕ) : ℤ) ∣ d j := by
    by_contra hn
    obtain ⟨p, hp, pr⟩ := Nat.exists_prime_and_dvd (ne_of_gt (root_gt_one (plusCell j).1 (plusCell j).2))
    obtain ⟨q, hq, qs⟩ := Nat.exists_prime_and_dvd (ne_of_gt (root_gt_one (minusCell j).1 (minusCell j).2))
    have impossible {p : ℕ} (h : p ∣ r j ∨ p ∣ s j) :
        p ∉ e.primeFactors := by
      intro hm
      exact hn ⟨⟨p, hm⟩, prime_divides_direction (Nat.mem_primeFactors.mp hm).2.1 h⟩
    have pm := Finset.mem_sdiff.mpr ⟨prime_in_product hp pr, impossible (Or.inl pr)⟩
    have qm := Finset.mem_sdiff.mpr ⟨prime_in_product hq qs, impossible (Or.inr qs)⟩
    have eq := Finset.card_le_one_iff.mp outside pm qm
    have pe := shared_prime_dvd_center hp (opposite j) pr (eq.symm ▸ qs)
    exact impossible (Or.inl pr) (Nat.mem_primeFactors.mpr ⟨hp, pe, he.ne'⟩)
  choose assigned assigned_dvd using ray_prime
  have unique_ray {p : e.primeFactors} {i j : Fin 4}
      (pi : ((p : ℕ) : ℤ) ∣ d i) (pj : ((p : ℕ) : ℤ) ∣ d j) : i = j := by
    obtain ⟨prime, pe, _⟩ := Nat.mem_primeFactors.mp p.property
    by_contra hne
    exact MagicSquares.Witness.no_two_directions prime (center_prime_ne_two pe) hne
      (primitive_center_prime_not_dvd_both_offsets primitive prime pe) ⟨pi, pj⟩
  have inj : Function.Injective assigned := by
    intro i j eq
    exact unique_ray (assigned_dvd i) (eq.symm ▸ assigned_dvd j)
  have four : 4 ≤ e.primeFactors.card := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective assigned inj
  have le_four := (Finset.card_le_card center_subset).trans (show P.primeFactors.card ≤ 4 by omega)
  -- Four occupied directions exhaust the assumed prime support.
  have only_center : e.primeFactors = P.primeFactors :=
    Finset.eq_of_subset_of_card_le center_subset (by omega)
  have onto : Function.Surjective assigned :=
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj, by
      rw [Fintype.card_fin, Fintype.card_coe]
      omega⟩).2
  obtain ⟨j, hj⟩ := hsmall
  let p := (assigned j : ℕ)
  obtain ⟨hp, pe, _⟩ := Nat.mem_primeFactors.mp (assigned j).property
  have only_p (q : ℕ) (hq : q.Prime) (hd : q ∣ r j ∨ q ∣ s j) : q = p := by
    have hqP : q ∈ P.primeFactors := hd.elim (prime_in_product hq) (prime_in_product hq)
    let qC : e.primeFactors := ⟨q, only_center.symm ▸ hqP⟩
    have dq := prime_divides_direction (Nat.mem_primeFactors.mp qC.property).2.1 hd
    obtain ⟨i, hi⟩ := onto qC
    have eq : i = j := unique_ray (hi ▸ assigned_dvd i) dq
    exact (congrArg Subtype.val (eq ▸ hi)).symm
  have hmin_root : min (r j) (s j) = p^e.factorization p := by
    have rp : 0 < r j := pos _ _
    have sp : 0 < s j := pos _ _
    rcases lt_or_gt_of_ne (pair_ne j) with h | h
    · rw [min_eq_left h.le]
      exact pure_smaller_root hp (center_prime_ne_two pe) he rp h (opposite j)
        (fun q hq hd => only_p q hq (Or.inl hd)) (fun q hq hd => only_p q hq (Or.inr hd))
    · rw [min_eq_right h.le]
      exact pure_smaller_root hp (center_prime_ne_two pe) he sp h
        ((add_comm _ _).trans (opposite j))
        (fun q hq hd => only_p q hq (Or.inr hd)) (fun q hq hd => only_p q hq (Or.inl hd))
  obtain ⟨q, qne⟩ := Fintype.exists_ne_of_one_lt_card
    (show 1 < Fintype.card ↥e.primeFactors by rw [Fintype.card_coe]; omega) (assigned j)
  obtain ⟨hq, qe, _⟩ := Nat.mem_primeFactors.mp q.property
  have hediv : p^e.factorization p ∣ e := Nat.ordProj_dvd e p
  obtain ⟨t, ht⟩ := hediv
  have qprod : (q : ℕ) ∣ p^e.factorization p * t := by rw [← ht]; exact qe
  have qt : (q : ℕ) ∣ t := ((hq.dvd_mul.mp qprod).resolve_left fun h => qne
    (Subtype.ext ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))))
  have tpos : 0 < t := by
    by_contra! h
    have : t = 0 := by omega
    simp [this] at ht
    omega
  have ht₂ : 2 ≤ t := hq.two_le.trans (Nat.le_of_dvd tpos qt)
  have hle : 2*min (r j) (s j) ≤ e := by
    rw [hmin_root]
    calc
      _ = p^e.factorization p * 2 := by ring
      _ ≤ p^e.factorization p * t := Nat.mul_le_mul_left _ ht₂
      _ = e := ht.symm
  have hlarge : E < 2*(↑(min (r j) (s j)) : ℤ)^2 := by
    rcases min_choice (r j) (s j) with h | h
    · rw [h]
      linarith only [hr j, hj, neg_abs_le (d j)]
    · rw [h]
      linarith only [hs j, hj, le_abs_self (d j)]
  have hsquared := pow_le_pow_left₀ (show 0 ≤ 2*min (r j) (s j) by positivity) hle 2
  have hsquared' : (2*(↑(min (r j) (s j)) : ℤ))^2 ≤ E := by
    change _ ≤ (e : ℤ)^2
    exact_mod_cast hsquared
  nlinarith only [hlarge, hsquared', sq_nonneg (↑(min (r j) (s j)) : ℤ)]

#print axioms grid_root_product_five_primes

end MagicSquareCenter.SmallestRootSupport

namespace MagicSquares

open MagicSquareCenter

/-- All eight magic lines in the official natural-number setting, stated
on the squares of the actual positive roots. -/
theorem primitive_root_product_five_primes {r : Fin 3 → Fin 3 → ℕ} {t : ℕ}
    (pos : ∀ i j, 0 < r i j)
    (distinct : (fun i j => (r i j)^2).Injective2)
    (rows : ∀ i, ∑ j, (r i j)^2 = t) (cols : ∀ j, ∑ i, (r i j)^2 = t)
    (diag : (r 0 0)^2 + (r 1 1)^2 + (r 2 2)^2 = t)
    (anti : (r 0 2)^2 + (r 1 1)^2 + (r 2 0)^2 = t)
    (primitive : ∀ p : ℕ, p.Prime → ¬ ∀ i j, p ∣ r i j) :
    5 ≤ (∏ i : Fin 3, ∏ j : Fin 3, r i j).primeFactors.card := by
  let g (i j : Fin 3) : ℤ := (r i j : ℤ)^2
  have lines : Lines g (t : ℤ) := by
    refine ⟨fun i => ?_, fun j => ?_, ?_, ?_⟩
    · dsimp [g]; exact_mod_cast rows i
    · dsimp [g]; exact_mod_cast cols j
    · dsimp [g]; exact_mod_cast diag
    · dsimp [g]; exact_mod_cast anti
  have center := ((lines_iff g (t : ℤ)).mp lines).2
  let e := r 1 1
  let a := g 0 0 - g 1 1
  let b := g 0 2 - g 1 1
  change g = grid ((e : ℤ)^2) a b at center
  have inj : g.Injective2 := by
    intro i k j l eq
    apply distinct
    dsimp [g] at eq
    exact_mod_cast eq
  have prim : Primitive g := by
    intro p hp hall
    apply primitive p hp
    intro i j
    apply hp.dvd_of_dvd_pow (n:=2)
    have h := hall i j
    dsimp [g] at h
    exact_mod_cast h
  exact SmallestRootSupport.grid_root_product_five_primes (pos 1 1)
    (center ▸ inj) pos (fun i j => congrFun (congrFun center.symm i) j) (center ▸ prim)

#print axioms primitive_root_product_five_primes

/-- The upstream existence statement is equivalent to existence of a
primitive centered board whose actual root product has at least five primes. -/
theorem official_iff_primitive_five_root_primes :
    (type_of% @MagicSquares.exists_magic_square_squares) ↔
      ∃ (e : ℕ) (a b : ℤ) (r : Fin 3 → Fin 3 → ℕ), 0 < e ∧
        (grid ((e : ℤ)^2) a b).Injective2 ∧
        (∀ i j, 0 < r i j ∧ grid ((e : ℤ)^2) a b i j = (r i j : ℤ)^2) ∧
        Primitive (grid ((e : ℤ)^2) a b) ∧
        5 ≤ (∏ i : Fin 3, ∏ j : Fin 3, r i j).primeFactors.card := by
  constructor
  · intro h
    obtain ⟨e, a, b, he, distinct, sq, prim, _⟩ := official_iff_minimal_primitive_centered.mp h
    have roots (i j : Fin 3) : ∃ n : ℕ, 0 < n ∧ grid ((e : ℤ)^2) a b i j = (n : ℤ)^2 := by
      obtain ⟨pos, n, eq⟩ := sq i j
      refine ⟨n, Nat.pos_of_ne_zero (fun hz => ?_), eq⟩
      simp [eq, hz] at pos
    choose r hr using roots
    exact ⟨e, a, b, r, he, distinct, hr, prim,
      SmallestRootSupport.grid_root_product_five_primes he distinct
        (fun i j => (hr i j).1) (fun i j => (hr i j).2) prim⟩
  · rintro ⟨e, a, b, r, he, distinct, hr, _, _⟩
    refine official_iff_centered.mpr ⟨e, a, b, he, distinct, fun i j => ⟨?_, r i j, (hr i j).2⟩⟩
    rw [(hr i j).2]
    exact sq_pos_of_pos (by exact_mod_cast (hr i j).1)

#print axioms official_iff_primitive_five_root_primes

end MagicSquares
