import MagicSquareResearch.CenterValuationRows
import MagicSquareResearch.SupportTorusRankTwoSpan
import MagicSquareResearch.RankTwoGroupExclusion
import MagicSquareResearch.CenterPrimeSupport

/-! Any four Gaussian words on a primitive grid need three independent exponent rows. -/
namespace MagicSquareCenter.GaussianWords
open ThreePrimeResidual MagicSquares.Witness MagicSquareSupportTorus

theorem rank_of_physical_words {e : ℕ} {a b : ℤ} (he : 0<e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j ≤ 2*e.factorization i)
    (fit : ∀ j, |offset (∏ i, TwoPrimeCenter.block (π i) (e.factorization i) (idx i j))| = |directions a b j|) :
    3 ≤ (Matrix.of (fun (i : e.primeFactors) j => weight (e.factorization i) (idx i j))).rank := by
  classical
  have C : PrimitiveCenter e := ⟨a,b,he,distinct,sq,prim⟩
  have one : e≠1 := fun E => primitive_center_ne_one (E ▸ C)
  let pp := e.minFac
  have pm : pp∈e.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime one,Nat.minFac_dvd e,he.ne'⟩
  let _ : Nonempty e.primeFactors := ⟨⟨pp,pm⟩⟩
  have hp (i : e.primeFactors) := Nat.mem_primeFactors.mp i.property
  let R : RankTwoGroup.Rows e.primeFactors :=
    ⟨Subtype.val,π,fun i => e.factorization i,idx,fun i => (hp i).1,fun i => by
      have := primitive_center_prime_mod_four (hp i).1 (hp i).2.1 prim sq; omega,
      fun i => (hp i).1.factorization_pos_of_dvd he.ne' (hp i).2.1,norm,Subtype.val_injective,bound⟩
  have alignment : ∀ j, |offset (R.word Finset.univ j)|=|directions a b j| := fit
  have Fits : Physical.Fits (R.word Finset.univ) a b :=
    ⟨Or.inl ⟨fit 0,fit 1⟩,Or.inl ⟨fit 2,fit 3⟩⟩
  obtain ⟨nz,inj⟩ := MagicNumbers.magnitudes_of_fits distinct Fits
  have nd (j) : directions a b j≠0 := by
    intro E
    apply nz j
    exact abs_eq_zero.mp (by rw [alignment,E,abs_zero])
  have sep (j l : Fin 4) (ne : j≠l) := columns_separated π R.k R.positive idx bound distinct fit ne
  change 3 ≤ (Matrix.of R.row).rank
  by_contra! h
  obtain ⟨i,j,m,n,ne,U,V,E,F,all⟩ := rank_two_partition R.row
    (row_extremal he prim sq π idx norm bound fit) sep (by omega)
  exact RankTwoGroup.excluded_of_rows R ne E U F V ⟨i,Or.inl rfl⟩ ⟨j,Or.inl rfl⟩ all
    alignment nd (fun _ _ h => inj (by simpa only [alignment] using h))

theorem primitive_grid_rank_three {e : ℕ} {a b : ℤ} (he : 0<e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j)) :
    ∃ (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ),
      (∀ i, normZ (π i)=(i:ℕ)) ∧ (∀ i j, idx i j ≤ 2*e.factorization i) ∧
      (∀ j, |offset (∏ i, TwoPrimeCenter.block (π i) (e.factorization i) (idx i j))|=|directions a b j|) ∧
      3 ≤ (Matrix.of (fun (i : e.primeFactors) j => weight (e.factorization i) (idx i j))).rank := by
  obtain ⟨π,idx,norm,bound,fit⟩ := physical_words he prim sq
  exact ⟨π,idx,norm,bound,fit,rank_of_physical_words he prim distinct sq π idx norm bound fit⟩

#print axioms rank_of_physical_words
#print axioms primitive_grid_rank_three
end MagicSquareCenter.GaussianWords
