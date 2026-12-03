import MagicSquareResearch.AllDepthTripleLightTypes

/-! The retained-triple norm bound for an explicit row-wise choice of divisor. -/
namespace MagicSquareCenter.AllDepthTripleLight

open ThreePrimeResidual ThreePrimeResidual.Physical GlobalQuartet
open GaussianWords PhaseRelations

def side (s : Bool) (x : G) : G := if s then x else star x

def onSide (r c : Bool) (k t : ℕ) : ℕ := if r = c then t else 2 * k - t

private theorem side_norm (s : Bool) (x : G) : normZ (side s x) = normZ x := by
  cases s <;> simp [side, normZ_star]

private theorem side_block (r c : Bool) (x : G) {k t : ℕ} (ht : t ≤ 2 * k) :
    side c (TwoPrimeCenter.block x k t) =
      TwoPrimeCenter.block (side r x) k (onSide r c k t) := by
  have E : 2 * k - (2 * k - t) = t := by omega
  cases r <;> cases c <;> simp [side, onSide, TwoPrimeCenter.block, E, star_pow, star_mul] <;> ac_rfl

theorem onSide_weight (r c : Bool) {k t : ℕ} (ht : t ≤ 2 * k) :
    weight k (onSide r c k t) = (signInt r : ℚ) * (signInt c : ℚ) * weight k t := by
  have neg : weight k (2 * k - t) = -weight k t := by
    unfold weight
    rw [Nat.cast_sub ht, Nat.cast_mul, Nat.cast_ofNat, ←neg_div]
    congr 1
    ring
  cases r <;> cases c <;> simp [onSide, signInt, neg]

/-- Every simultaneously retained factor, including one whose depth is zero
at some primes, obeys the norm bound of the actual three grid directions. -/
theorem divisor_bound {e : ℕ} {a b : ℤ} (he : 0 < e)
    (prim : Primitive (grid ((e : ℤ)^2) a b))
    (distinct : (grid ((e : ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i) = (i : ℕ)) (bound : ∀ i j, idx i j ≤ 2 * e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)| = |directions a b j|)
    (o : Fin 4) (r : e.primeFactors → Bool) (c : Fin 4 → Bool) (d : e.primeFactors → ℕ)
    (enough : ∀ i j, j ≠ o → d i ≤ onSide (r i) (c j) (e.factorization i) (idx i j)) :
    ((∏ i : e.primeFactors, (i : ℕ)^d i : ℕ) : ℤ)^2 <
      (if o.val < 2 then 2 else 3) * (e : ℤ)^2 := by
  classical
  let k (i : e.primeFactors) := e.factorization i
  let W := columnWords π k idx
  let P := {i : e.primeFactors // 0 < d i}
  have hp (i : e.primeFactors) := Nat.mem_primeFactors.mp i.property
  have odd (i : e.primeFactors) : (i : ℕ) % 2 = 1 := by
    have H := primitive_center_prime_mod_four (hp i).1 (hp i).2.1 prim sq
    omega
  let A (i : P) : EFEComposite.PrimeRow :=
    ⟨side (r i.val) (π i.val), i.val, d i.val, (hp i.val).1, odd i.val, i.property,
      (side_norm _ _).trans (norm i.val)⟩
  let rows := (Finset.univ : Finset P).toList.map A
  let g := EFEComposite.aggregate rows
  have prod_drop {D : Type} [CommMonoid D] (f : e.primeFactors → D)
      (vanish : ∀ i, d i = 0 → f i = 1) : (∏ i : P, f i.val) = ∏ i, f i := by
    rw [←Finset.prod_subtype (p := fun i : e.primeFactors => 0 < d i) (Finset.univ.filter (fun i : e.primeFactors => 0 < d i))
      (fun i => by simp) f]
    refine Finset.prod_subset (Finset.filter_subset _ _) ?_
    intro i _ ne
    apply vanish
    by_contra nz
    exact ne (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero nz⟩)
  have gprod : g = ∏ i : e.primeFactors, side (r i) (π i) ^ d i := by
    dsimp only [g, rows]
    rw [EFEComposite.aggregate, List.map_map, Finset.prod_map_toList]
    change (∏ i : P, side (r i.val) (π i.val) ^ d i.val) =
      ∏ i : e.primeFactors, side (r i) (π i) ^ d i
    exact prod_drop (fun i => side (r i) (π i) ^ d i) (fun i zi => by rw [zi, pow_zero])
  have gNorm : normZ g = ((∏ i : e.primeFactors, (i : ℕ)^d i : ℕ) : ℤ) := by
    rw [EFEComposite.norm_aggregate]
    congr 1
    dsimp only [rows]
    rw [EFEComposite.aggregateNorm, List.map_map, Finset.prod_map_toList]
    change (∏ i : P, (i.val : ℕ)^d i.val) = ∏ i : e.primeFactors, (i : ℕ)^d i
    exact prod_drop (fun i => (i : ℕ)^d i) (fun i zi => by rw [zi, pow_zero])
  have gPrim : EFEComposite.Primitive g := by
    apply EFEComposite.aggregate_primitive
    apply List.pairwise_map.mpr
    exact (Finset.univ : Finset P).nodup_toList.imp
      (fun ne eq => ne (Subtype.val_injective (Subtype.val_injective eq)))
  have divs (j : Fin 4) (hj : j ≠ o) : g ∣ W j ∨ g ∣ star (W j) := by
    have E : side (c j) (W j) =
        ∏ i : e.primeFactors, TwoPrimeCenter.block (side (r i) (π i)) (k i)
          (onSide (r i) (c j) (k i) (idx i j)) := by
      calc
        _ = ∏ i : e.primeFactors, side (c j) (TwoPrimeCenter.block (π i) (k i) (idx i j)) := by
          cases c j <;> simp [W, side, columnWords, star_prod]
        _ = _ := Finset.prod_congr rfl (fun i _ => side_block (r i) (c j) _ (bound i j))
    have D : g ∣ side (c j) (W j) := by
      rw [gprod, E]
      apply Finset.prod_dvd_prod_of_dvd
      intro i _
      unfold TwoPrimeCenter.block
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (enough i j hj)) _
    cases hc : c j
    · exact Or.inr (by simpa [side, hc] using D)
    · exact Or.inl (by simpa [side, hc] using D)
  have F : Physical.Fits W a b := ⟨Or.inl ⟨fit 0, fit 1⟩, Or.inl ⟨fit 2, fit 3⟩⟩
  have WNorm (j : Fin 4) : normZ (W j) = (e : ℤ)^2 := by
    have E := congrArg (fun n : ℕ => (n : ℤ)) (columnWords_norm he π idx norm bound j)
    rwa [GaussianInt.abs_natCast_norm, Nat.cast_pow, ←normZ_eq] at E
  have oddE : Odd ((e : ℤ)^2) :=
    (show Odd (e : ℤ) by exact_mod_cast primitive_center_odd prim sq).pow
  have H := layout_common_factor gPrim (EFEComposite.aggregate_odd rows)
    (show 0 < (e : ℤ)^2 by positivity) oddE WNorm (MagicNumbers.magnitudes_of_fits distinct F).1
    (MagicNumbers.layout_of_fits F) o (fun j => divs _ (TwoPrimeCenter.retained_ne o j))
  rwa [gNorm] at H

#print axioms divisor_bound

end MagicSquareCenter.AllDepthTripleLight
