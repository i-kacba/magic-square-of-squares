import MagicSquareResearch.MixedFullRowCyclotomicPositive
import MagicSquareResearch.MixedFullRowCyclotomicPhysical
import MagicSquareResearch.SmallCenterDirections

/-! The cyclotomic condition for the actual squarefree rank-three grid. -/
namespace MagicSquareCenter.MixedFullRow
open ThreePrimeResidual SquarefreeDoublePair
open ThreePrimeResidual.Physical GaussianWords PhaseRelations OffsetDenominator.Profile

/-- Grid entry point. The sorted target offsets v allow any of the four normalized
mixed placements. Both rational phase traces and both prime divisors refer to the
same restored words. -/
theorem grid_positive_full_primes {e : ℕ} {a b : ℤ} (he : 0<e) (sf : Squarefree e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    (σ : Equiv.Perm (Fin 4)) (sg : Fin 4 → Bool)
    (ker : coefficient σ sg ∈ LinearMap.ker (valuationMatrix e idx).mulVecLin)
    (v : Fin 4 → ℤ) (lo hi : Bool) (mag : ∀ j, |v (σ j)|=|directions a b j|)
    (sum : v (heavy (!hi))=v (heavy hi)+v (light lo)) (diff : v (light (!lo))=v (heavy hi)-v (light lo)) :
    ∃ (tag : e.primeFactors → Fin 4) (A : e.primeFactors → G) (sign : Fin 4 → Bool),
      Function.Surjective tag ∧ (∀ i, normZ (A i)=(i:ℕ)) ∧
      (∀ i : e.primeFactors, HasType σ sg (fun j => weight (e.factorization i) (idx i j)) (tag i)) ∧
      (∀ j, cell A tag (fun _ => true) (σ j)=Binary.side (sg j) ((columnWords π (fun i => e.factorization i) idx j)^2)) ∧
      (∀ j, (cell A tag sign j).im=v j) ∧
      let B := cell A tag sign
      let N : ℚ := normZ (B (heavy hi))
      let r := ((B (heavy hi)*B (heavy (!hi))).re:ℚ)/N
      let s := ((B (light lo)*B (light (!lo))).re:ℚ)/N
      s=2*r^2-1 → ∃ i j : e.primeFactors, i≠j ∧ ((i:ℕ):ℤ)^4 ∣ mixedLeftCubic r.num r.den ∧
        ((j:ℕ):ℤ)^4 ∣ mixedRightCubic r.num r.den ∧ ((i:ℕ)%7=1 ∨ (i:ℕ)%7=6) := by
  obtain ⟨tag,A,onto,normA,T,E⟩ := physical_presentation he sf prim distinct sq π idx norm bound fit σ sg ker
  have fit' (j : Fin 4) : |(cell A tag (fun _ => true) j).im|=|v j| := by
    obtain ⟨l,rfl⟩ := σ.surjective j
    rw [E,mag]
    cases sg l <;> simpa only [Binary.side,Bool.false_eq_true,if_false,if_true,Zsqrtd.im_star,abs_neg,offset] using fit l
  obtain ⟨sign,F⟩ := restore_signs A tag v fit'
  refine ⟨tag,A,sign,onto,normA,T,E,F,?_⟩
  let B := cell A tag sign
  let N := normZ (B (heavy hi))
  let R := (B (heavy hi)*B (heavy (!hi))).re
  let S := (B (light lo)*B (light (!lo))).re
  have nn : N≠0 := by
    change normZ (cell A tag sign (heavy hi))≠0
    rw [cell_norm]; apply pow_ne_zero; apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw [normA]; exact_mod_cast (Nat.mem_primeFactors.mp i.property).1.ne_zero
  have nq : (N:ℚ)≠0 := by exact_mod_cast nn
  dsimp only
  intro positive
  change (S:ℚ)/N=2*((R:ℚ)/N)^2-1 at positive
  have trace : N*S=2*R^2-N^2 := by
    field_simp [nq] at positive
    exact_mod_cast (show (N:ℚ)*S=2*(R:ℚ)^2-(N:ℚ)^2 by linear_combination positive)
  exact positive_primes A tag onto normA (fun i =>
    primitive_center_prime_mod_four (Nat.mem_primeFactors.mp i.property).1 (Nat.mem_primeFactors.mp i.property).2.1 prim sq)
    sign lo hi (by simp only [F]; exact sum) (by simp only [F]; exact diff) trace

/-- The exception at 13 cannot occur at a full prime of a physical square. -/
theorem grid_disjoint_factors {p e : ℕ} (prime : p.Prime) (odd : p≠2) (pe : p∣e)
    {a b : ℤ} (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (ha : ¬(p:ℤ)∣a) (hb : ¬(p:ℤ)∣b) (r : ℚ) :
    ¬((p:ℤ) ∣ mixedLeftCubic r.num r.den ∧ (p:ℤ) ∣ mixedRightCubic r.num r.den) :=
  disjoint_factors prime odd (fun h => (small_center_corner (Or.inr h) pe sq).elim ha hb) r

#print axioms grid_disjoint_factors
#print axioms grid_positive_full_primes


end MagicSquareCenter.MixedFullRow
