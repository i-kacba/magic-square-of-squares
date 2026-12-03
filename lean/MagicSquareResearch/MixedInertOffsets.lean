import MagicSquareResearch.MixedInertOffsetsTables

/-! Inert divisors of the physical offsets of a squarefree rank-three grid. -/
namespace MagicSquareCenter.MixedInertOffsets

open ThreePrimeResidual ThreePrimeResidual.Physical SquarefreeDoublePair
open PhaseRelations (columnWords)
open GaussianWords (valuationMatrix)

private theorem div_of_scaled_zero {p e : ℕ} [Fact p.Prime] {a : ℤ}
    (unit : (e:ZMod p)≠0) (h : (a:ZMod p)/(e:ZMod p)^2=0) : (p:ℤ)∣a :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp
    ((div_eq_zero_iff.mp h).resolve_right (pow_ne_zero 2 unit))

/-- The non-doubled physical corner in a mixed placement. -/
def lightCorner (i j : Fin 4) : Fin 4 := if i=0 ∨ j=0 then 1 else 0

private theorem residue_light {p : ℕ} {a b : ZMod p} {i j : Fin 4}
    (H : LayoutResidue (fun _ y => y=0) a b i j) :
    (if i=0 ∨ j=0 then b else a)=0 := by
  fin_cases i <;> fin_cases j
  all_goals first
    | exact H
    | exact neg_eq_zero.mp H
    | contradiction

theorem layout_mod_light {p e : ℕ} [Fact p.Prime] (hp : p%4=3) (he : 0<e)
    {a b : ℤ} {i j : Fin 4} (prim : Primitive (grid ((e:ℤ)^2) a b))
    (sq : ∀ u v, PositiveSquare (grid ((e:ℤ)^2) a b u v))
    (M : MixedLayoutTest ((a:ℚ)/(e:ℚ)^2) ((b:ℚ)/(e:ℚ)^2) i j)
    (cert : ∀ x y : ZMod p, Board x y → ∀ r, High x y r → Low x y r → y=0) :
    (p:ℤ)∣directions a b (lightCorner i j) := by
  have unit : (e:ZMod p)≠0 := inert_unit hp prim sq
  have H := residue_light (layout_residue he unit sq M (fun _ (y : ZMod p) => y=0) cert)
  by_cases W : i=0 ∨ j=0
  · have Z : (b:ZMod p)/(e:ZMod p)^2=0 := by simpa only [W,if_true] using H
    simpa [lightCorner,W,directions] using div_of_scaled_zero unit Z
  · have Z : (a:ZMod p)/(e:ZMod p)^2=0 := by simpa only [W,if_false] using H
    simpa [lightCorner,W,directions] using div_of_scaled_zero unit Z

/-- Modulo three the board square conditions alone force zero offsets. -/
theorem grid_mod_three {e : ℕ} {a b : ℤ}
    (prim : Primitive (grid ((e:ℤ)^2) a b))
    (sq : ∀ u v, PositiveSquare (grid ((e:ℤ)^2) a b u v)) :
    (3:ℤ)∣a ∧ (3:ℤ)∣b := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have U : (e:ZMod 3)≠0 := inert_unit (by decide) prim sq
  have B := board_of_grid U sq
  exact ⟨div_of_scaled_zero U (table_three _ B.1),div_of_scaled_zero U (table_three _ B.2.1)⟩

/-- All four offsets are divisible by seven. The same choice of the
non-doubled corner in the physical normal is divisible by eleven and nineteen. -/
theorem physical_congruences {e : ℕ} {a b : ℤ} (he : 0<e) (sf : Squarefree e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    (rank : (valuationMatrix e idx).rank≤3) :
    ((7:ℤ)∣a ∧ (7:ℤ)∣b) ∧ ∃ σ sg,
      coefficient σ sg ∈ LinearMap.ker (valuationMatrix e idx).mulVecLin ∧
      MixedLayoutTest ((a:ℚ)/(e:ℚ)^2) ((b:ℚ)/(e:ℚ)^2) (σ.symm 2) (σ.symm 3) ∧
      let c := lightCorner (σ.symm 2) (σ.symm 3)
      (11:ℤ)∣directions a b c ∧ (19:ℤ)∣directions a b c := by
  obtain ⟨_,σ,sg,K,_,_,M⟩ := residual_mixed_layout he sf prim distinct sq π idx norm bound fit rank
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
  exact ⟨layout_mod_seven he prim sq M,σ,sg,K,M,
    layout_mod_light (p:=11) (by decide) he prim sq M table_eleven,
    layout_mod_light (p:=19) (by decide) he prim sq M table_nineteen⟩

#print axioms grid_mod_three
#print axioms layout_mod_light
#print axioms physical_congruences
end MagicSquareCenter.MixedInertOffsets
