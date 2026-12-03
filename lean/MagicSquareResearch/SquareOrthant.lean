import MagicSquareResearch.CenterValuationRows
import MagicSquareResearch.CornerEdgeMatrix
import MagicSquareResearch.EFECompositeAggregation
import MagicSquareResearch.TwoPrimeCenterShapes
import MagicSquareResearch.ThreePrimeCenterDivisors

/-! No primitive physical matrix can be made entrywise nonnegative by row and column signs. -/
namespace SquareOrthant

open MagicSquareCenter
open MagicSquareCenter.GaussianWords (weight row_extremal)
open MagicSquareCenter.PhaseRelations (columnWords columnWords_norm)
open ThreePrimeResidual ThreePrimeResidual.Physical GlobalQuartet
open scoped BigOperators

/-- Row and column signs may be chosen independently. -/
def Coherent {ι : Type*} (R : ι → Fin 4 → ℚ) : Prop :=
  ∃ (r : ι → Bool) (c : Fin 4 → Bool),
    ∀ i j, 0 ≤ (signInt (r i):ℚ) * (signInt (c j):ℚ) * R i j

private def orient (s : Bool) (z : G) : G := if s then z else star z

private def orientedIndex (r c : Bool) (k t : ℕ) : ℕ := if r = c then t else 2*k-t

private theorem orient_norm (s : Bool) (z : G) : normZ (orient s z) = normZ z := by
  cases s <;> simp [orient,normZ_star]

private theorem oriented_block (z : G) (r c : Bool) {k t : ℕ} (ht : t ≤ 2*k) :
    orient c (TwoPrimeCenter.block z k t) =
      TwoPrimeCenter.block (orient r z) k (orientedIndex r c k t) := by
  have E : 2*k-(2*k-t)=t := by omega
  cases r <;> cases c <;> simp [orient,orientedIndex,TwoPrimeCenter.block,E,star_pow,star_mul] <;> ac_rfl

private theorem oriented_weight (r c : Bool) {k t : ℕ} (ht : t ≤ 2*k) :
    weight k (orientedIndex r c k t) = (signInt r:ℚ)*(signInt c:ℚ)*weight k t := by
  have complement : weight k (2*k-t) = -weight k t := by
    unfold weight
    rw [Nat.cast_sub ht, Nat.cast_mul, Nat.cast_ofNat, ← neg_div]
    congr 1
    ring
  cases r <;> cases c <;> simp [orientedIndex,signInt,complement]

private theorem abs_oriented_weight (r c : Bool) {k t : ℕ} (ht : t ≤ 2*k) :
    |weight k (orientedIndex r c k t)| = |weight k t| := by
  rw [oriented_weight r c ht]
  cases r <;> cases c <;> simp [signInt]

private theorem index_ge {k t : ℕ} (hk : 0 < k) (h : 0 ≤ weight k t) : k ≤ t := by
  have K : (0:ℚ) < k := by exact_mod_cast hk
  unfold weight at h
  have H := (le_div_iff₀ K).mp h
  rw [zero_mul] at H
  exact_mod_cast (sub_nonneg.mp H)

private theorem index_full {k t : ℕ} (hk : 0 < k) (h : weight k t = 1) : t = 2*k := by
  have K : (k:ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold weight at h
  have H := (div_eq_iff K).mp h
  have E : (t:ℚ) = 2*(k:ℚ) := by linarith only [H]
  exact_mod_cast E

/-- Coherence supplies a common primitive divisor of three physical words with
norm at least five times the center root, contradicting the layout bound. -/
theorem physical_not_coherent {e : ℕ} {a b : ℤ} (he : 0 < e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i) = (i:ℕ)) (bound : ∀ i j, idx i j ≤ 2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)| = |directions a b j|) :
    ¬ Coherent (fun (i : e.primeFactors) j => weight (e.factorization i) (idx i j)) := by
  classical
  rintro ⟨r,c,nonneg⟩
  let k (i : e.primeFactors) := e.factorization i
  let W := columnWords π k idx
  have hp (i : e.primeFactors) := Nat.mem_primeFactors.mp i.property
  have positive (i : e.primeFactors) : 0 < k i :=
    (hp i).1.factorization_pos_of_dvd he.ne' (hp i).2.1
  have mod4 (i : e.primeFactors) : (i:ℕ)%4 = 1 :=
    primitive_center_prime_mod_four (hp i).1 (hp i).2.1 prim sq
  have C : PrimitiveCenter e := ⟨a,b,he,distinct,sq,prim⟩
  have e1 : e ≠ 1 := fun H => primitive_center_ne_one (H ▸ C)
  let pick : e.primeFactors := ⟨e.minFac, Nat.mem_primeFactors.mpr
    ⟨Nat.minFac_prime e1, Nat.minFac_dvd e, he.ne'⟩⟩
  obtain ⟨o, extreme⟩ := (row_extremal he prim sq π idx norm bound fit pick).2
  let d (i : e.primeFactors) := k i + if i = pick then k i else 0
  let iota (i : e.primeFactors) (j : Fin 4) := orientedIndex (r i) (c j) (k i) (idx i j)
  have nonneg' (i : e.primeFactors) (j : Fin 4) : 0 ≤ weight (k i) (iota i j) := by
    dsimp only [iota]
    rw [oriented_weight (r i) (c j) (bound i j)]
    exact nonneg i j
  have enough (i : e.primeFactors) {j : Fin 4} (hj : j ≠ o) : d i ≤ iota i j := by
    by_cases same : i = pick
    · subst i
      have H := abs_oriented_weight (r pick) (c j) (bound pick j)
      change |weight (k pick) (iota pick j)| = |weight (k pick) (idx pick j)| at H
      rw [abs_of_nonneg (nonneg' pick j), extreme j hj] at H
      have E := index_full (positive pick) H
      simp [d, E]
      omega
    · simpa only [d, if_neg same, add_zero] using index_ge (positive i) (nonneg' i j)
  let A (i : e.primeFactors) : EFEComposite.PrimeRow :=
    ⟨orient (r i) (π i), i, d i, (hp i).1, by have := mod4 i; omega,
      by have := positive i; dsimp [d]; omega, (orient_norm (r i) (π i)).trans (norm i)⟩
  let rows := (Finset.univ : Finset e.primeFactors).toList.map A
  let g := EFEComposite.aggregate rows
  have gprod : g = ∏ i : e.primeFactors, orient (r i) (π i) ^ d i := by
    dsimp only [g, rows]
    rw [EFEComposite.aggregate, List.map_map, Finset.prod_map_toList] <;> rfl
  have gprim : EFEComposite.Primitive g := by
    apply EFEComposite.aggregate_primitive
    apply List.pairwise_map.mpr
    exact (Finset.univ : Finset e.primeFactors).nodup_toList.imp
      (fun ne eq => ne (Subtype.val_injective eq))
  have gOdd : Odd (normZ g) := EFEComposite.aggregate_odd rows
  have nNat : EFEComposite.aggregateNorm rows = e * (pick:ℕ)^k pick := by
    dsimp only [rows]
    rw [EFEComposite.aggregateNorm, List.map_map, Finset.prod_map_toList]
    change (∏ i : e.primeFactors, (i:ℕ)^d i) = _
    simp only [d, pow_add, Finset.prod_mul_distrib]
    have root : (∏ i : e.primeFactors, (i:ℕ)^k i) = e :=
      (Nat.prod_primeFactors_coe_pow_factorization he.ne').symm
    rw [root]
    congr 1
    rw [Finset.prod_eq_single_of_mem pick (Finset.mem_univ _)]
    · simp
    · intro i _ ne
      simp [ne]
  have gNorm : normZ g = (e:ℤ)*((pick:ℕ):ℤ)^k pick := by
    rw [EFEComposite.norm_aggregate, nNat, Nat.cast_mul, Nat.cast_pow]
  have common {j : Fin 4} (hj : j ≠ o) : g ∣ W j ∨ g ∣ star (W j) := by
    have H : orient (c j) (W j) =
        ∏ i : e.primeFactors, TwoPrimeCenter.block (orient (r i) (π i)) (k i) (iota i j) := by
      calc
        _ = ∏ i : e.primeFactors, orient (c j) (TwoPrimeCenter.block (π i) (k i) (idx i j)) := by
          cases c j <;> simp [orient,W,columnWords,star_prod]
        _ = _ := Finset.prod_congr rfl (fun i _ => oriented_block (π i) (r i) (c j) (bound i j))
    have D : g ∣ orient (c j) (W j) := by
      rw [gprod,H]
      apply Finset.prod_dvd_prod_of_dvd
      intro i _
      unfold TwoPrimeCenter.block
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (enough i hj)) _
    cases h : c j
    · exact Or.inr (by simpa [orient,h] using D)
    · exact Or.inl (by simpa [orient,h] using D)
  have F : Physical.Fits W a b := ⟨Or.inl ⟨fit 0,fit 1⟩,Or.inl ⟨fit 2,fit 3⟩⟩
  have nz := (MagicNumbers.magnitudes_of_fits distinct F).1
  have L := MagicNumbers.layout_of_fits F
  have WNorm (j : Fin 4) : normZ (W j) = (e:ℤ)^2 := by
    have eq := congrArg (fun n : ℕ => (n:ℤ)) (columnWords_norm he π idx norm bound j)
    rw [GaussianInt.abs_natCast_norm, Nat.cast_pow, ← normZ_eq] at eq
    exact eq
  have oddE : Odd ((e:ℤ)^2) := by
    have E : Odd (e:ℤ) := by exact_mod_cast primitive_center_odd prim sq
    exact E.pow
  have height := layout_common_factor gprim gOdd (show 0<(e:ℤ)^2 by positivity)
    oddE WNorm nz L o (fun j => common (TwoPrimeCenter.retained_ne o j))
  have simple := height.trans_le (mul_le_mul_of_nonneg_right
    (show (if o.val<2 then (2:ℤ) else 3)≤3 by split <;> decide) (sq_nonneg (e:ℤ)))
  have cap : (((pick:ℕ):ℤ)^k pick)^2 < 3 := by
    apply lt_of_mul_lt_mul_left (a:=(e:ℤ)^2) _ (by positivity)
    rw [gNorm] at simple
    nlinarith only [simple]
  have floor : (5:ℤ) ≤ ((pick:ℕ):ℤ) := by
    exact_mod_cast TwoPrimeCenter.prime_floor (hp pick).1 (mod4 pick)
  have growth : ((pick:ℕ):ℤ) ≤ ((pick:ℕ):ℤ)^k pick := by
    simpa using pow_le_pow_right₀ (by linarith : (1:ℤ) ≤ ((pick:ℕ):ℤ))
      (show 1 ≤ k pick from positive pick)
  have low := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 5) (floor.trans growth) 2
  omega

#print axioms physical_not_coherent

end SquareOrthant
