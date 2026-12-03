import MagicSquareResearch.OneInteriorPhase

/-! Any nontrivial character has four distinct absolute coefficients. -/
namespace MagicSquareCenter.OneInteriorFourThree
open ThreePrimeResidual GaussianWords PhaseRelations GlobalQuartet OneInteriorPhase

private theorem remaining_abs_injective :
    Function.Injective (fun j : Fin 4 => |remainingModel j|) := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [remainingModel]

private theorem remaining_abs_pos (j : Fin 4) : 0 < |remainingModel j| := by
  fin_cases j <;> norm_num [remainingModel]

/-- Every nonzero normal of the original matrix has four different
absolute coefficients. In particular comparisons of powers of two
disjoint pair quotients cannot give its character relation. -/
theorem normal_magnitudes_injective {e : ℕ} {a b : ℤ} (he : 0<e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    {p : e.primeFactors} {s : Fin 4} (H : OneInterior idx p s) (rank : (valuationMatrix e idx).rank≤3)
    (bRank : (binaryMatrix idx p).rank=3)
    {v : Fin 4 → ℚ} (K : v∈LinearMap.ker (valuationMatrix e idx).mulVecLin) (nz : v≠0) :
    Function.Injective (fun j => |v j|) := by
  let M := valuationMatrix e idx
  let L := LinearMap.ker M.mulVecLin
  obtain ⟨σ,_,R⟩ := rank_three_binary_part_remaining he prim distinct sq π idx norm bound fit H rank bRank
  let r (j : Fin 4) := signRow (M.row p) j * remainingModel (σ j)
  have absR (j : Fin 4) : |r j|=|remainingModel (σ j)| := by
    change |signRow (M.row p) j * remainingModel (σ j)|=_
    rw [abs_mul]
    have a : |signRow (M.row p) j|=1 := by unfold signRow; split <;> norm_num
    rw [a,one_mul]
  have rn : r≠0 := by
    intro E
    have H := absR 0
    rw [E,Pi.zero_apply,abs_zero] at H
    exact (remaining_abs_pos (σ 0)).ne' H.symm
  have dim : Module.finrank ℚ L≤1 := by
    have D := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    change M.rank+Module.finrank ℚ L=Module.finrank ℚ (Fin 4 → ℚ) at D
    rw [Module.finrank_pi,Fintype.card_fin] at D
    have rk : 3≤M.rank := rank_of_physical_words he prim distinct sq π idx norm bound fit
    omega
  have sub : Submodule.span ℚ {r}≤L := (Submodule.span_singleton_le_iff_mem r L).mpr R
  have eq : Submodule.span ℚ {r}=L := Submodule.eq_of_le_of_finrank_le sub
    (by rwa [finrank_span_singleton rn])
  change v∈L at K
  rw [←eq] at K
  obtain ⟨q,h⟩ := Submodule.mem_span_singleton.mp K
  have qn : q≠0 := by rintro rfl; rw [zero_smul] at h; exact nz h.symm
  intro j l E
  have V (t : Fin 4) : |v t| = |q| * |remainingModel (σ t)| := by
    rw [←h]
    change |q*r t|=_
    rw [abs_mul,absR]
  change |v j| = |v l| at E
  rw [V,V] at E
  exact σ.injective (remaining_abs_injective (mul_left_cancel₀ (abs_ne_zero.mpr qn) E))

/-- The criterion applies to torsion phase products of the physical words,
including every choice of conjugation encoded by coefficient signs. -/
theorem character_magnitudes_injective {e : ℕ} {a b : ℤ} (he : 0<e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    {p : e.primeFactors} {s : Fin 4} (H : OneInterior idx p s) (rank : (valuationMatrix e idx).rank≤3)
    (bRank : (binaryMatrix idx p).rank=3) {n : Fin 4 → ℤ} (nz : n≠0)
    (rel : (∏ j, gaussPhase (columnWords π (fun i => e.factorization i) idx j)^(n j))^4=1) :
    Function.Injective (fun j => |n j|) := by
  have K := physical_relation_mem_ker he prim sq π idx norm bound n rel
  have I := normal_magnitudes_injective he prim distinct sq π idx norm bound fit H rank bRank K
    (SquarefreeResidualProfiles.cast_ne_zero nz)
  intro j l e
  apply I
  change |(n j:ℚ)| = |(n l:ℚ)|
  exact_mod_cast (show |n j| = |n l| from e)

#print axioms character_magnitudes_injective
end MagicSquareCenter.OneInteriorFourThree

