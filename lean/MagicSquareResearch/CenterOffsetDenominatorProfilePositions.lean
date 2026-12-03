import MagicSquareResearch.CenterOffsetDenominatorProfile

/-! The denominators locate the light and doubled coefficients of every rational normal. -/
namespace MagicSquareCenter.OffsetDenominator.Profile
open ThreePrimeResidual GaussianWords PhaseRelations SquarefreeDoublePair

theorem Grouped.light_gcd {e a b σ B} (P : Grouped e a b σ B) (j : Fin 4) :
    offsetGCD e a b j=1 ↔ (σ j).val<2 := by
  have E := P.gcds (σ j)
  rw [σ.symm_apply_apply] at E
  rw [E]
  generalize σ j=l
  fin_cases l <;> simp [(P.large 1).ne',(P.large 0).ne']

theorem Grouped.full_denominator {e a b σ B} (P : Grouped e a b σ B) (he : 0<e) (j : Fin 4) :
    (normalizedCorner e (directions a b j)).den=e^2 ↔ (σ j).val<2 := by
  rw [←P.light_gcd j]
  constructor
  · intro E
    have H := P.recover_gcd he j
    rw [E,Nat.sqrt_eq',Nat.div_self he] at H
    exact H.symm
  · intro E
    simp [P.den j,E]

private theorem coefficient_abs (σ : Equiv.Perm (Fin 4)) (sg : Fin 4 → Bool) (j : Fin 4) :
    |coefficient σ sg j|=if (σ j).val<2 then (1:ℚ) else 2 := by
  cases S : sg j <;> by_cases L : (σ j).val<2 <;>
    norm_num [coefficient,SquarefreeDenseBlocks.polarity,SquarefreeDoublePair.profile,S,L]

/-- Every nonzero rational kernel relation has the same two light positions.
Its absolute coefficients, up to scale, are read directly from the denominators. -/
theorem normal_magnitudes {e : ℕ} {a b : ℤ} (he : 0<e) (sf : Squarefree e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    (rank : (valuationMatrix e idx).rank=3) {c : Fin 4 → ℚ} (cn : c≠0)
    (K : c ∈ LinearMap.ker (valuationMatrix e idx).mulVecLin) :
    ∃ m : ℚ, 0 < m ∧ ∀ j, |c j|=m*(if (normalizedCorner e (directions a b j)).den=e^2 then 1 else 2) := by
  obtain ⟨σ,sg,C⟩ := normal_exists he sf prim distinct sq π idx norm bound fit rank.le
  obtain ⟨_,_,_,P⟩ := fixed_normal_groups he sf prim distinct sq π idx norm bound fit σ sg C
  have nn : coefficient σ sg≠0 := by
    intro z
    have H := coefficient_abs σ sg (σ.symm 0)
    rw [z,Pi.zero_apply,abs_zero,σ.apply_symm_apply] at H
    norm_num at H
  have dim := LinearMap.finrank_range_add_finrank_ker (valuationMatrix e idx).mulVecLin
  change (valuationMatrix e idx).rank+Module.finrank ℚ (LinearMap.ker (valuationMatrix e idx).mulVecLin)=
    Module.finrank ℚ (Fin 4 → ℚ) at dim
  rw [rank,Module.finrank_pi,Fintype.card_fin] at dim
  have one : Module.finrank ℚ (LinearMap.ker (valuationMatrix e idx).mulVecLin)=1 := by omega
  rw [eq_span_singleton_of_mem_of_finrank_eq_one one C nn] at K
  obtain ⟨q,E⟩ := Submodule.mem_span_singleton.mp K
  have nz : q≠0 := fun h => cn (by simpa [h] using E.symm)
  refine ⟨|q|,abs_pos.mpr nz,fun j => ?_⟩
  rw [←E,Pi.smul_apply,smul_eq_mul,abs_mul,coefficient_abs,if_congr (P.full_denominator he j) rfl rfl]

#print axioms normal_magnitudes
end MagicSquareCenter.OffsetDenominator.Profile
