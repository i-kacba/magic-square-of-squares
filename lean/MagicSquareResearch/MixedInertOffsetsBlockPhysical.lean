import MagicSquareResearch.MixedInertOffsetsBlocks
import MagicSquareResearch.MixedInertOffsets
import MagicSquareResearch.MixedFullRowCyclotomicPhysical

/-! Transport the two axis constraints to the four physical row groups. -/
namespace MagicSquareCenter.MixedInertOffsets

open ThreePrimeResidual ThreePrimeResidual.Physical ThreePrimeResidual.Physical.Binary
open SquarefreeDoublePair MixedFullRow
open PhaseRelations (columnWords)
open GaussianWords (valuationMatrix)

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

def rowBlock {ι : Type*} [Fintype ι] (A : ι → G) (tag : ι → Fin 4) (t : Fin 4) : G :=
  ∏ i ∈ Finset.univ.filter (fun i => tag i=t), A i

private theorem part_product {ι : Type*} (A : ι → G) (s : Finset ι) (d : Digit) :
    part (∏ i ∈ s, A i) d=∏ i ∈ s, part (A i) d := by
  fin_cases d <;> simp [part,star_prod,←Finset.prod_pow,Finset.prod_mul_distrib]

private theorem norm_product {ι : Type*} (A : ι → G) (s : Finset ι) :
    normZ (∏ i ∈ s, A i)=∏ i ∈ s, normZ (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [normZ]
  | insert i s h ih => simp [h,normZ_mul,ih]

theorem cell_eq_block_product {ι : Type*} [Fintype ι] (A : ι → G) (tag : ι → Fin 4)
    (j : Fin 4) :
    cell A tag (fun _ => true) j=∏ t, (part (rowBlock A tag t) (pattern j t))^2 := by
  unfold cell
  simp only [if_true]
  rw [←Finset.prod_fiberwise Finset.univ tag (fun i => (part (A i) (pattern j (tag i)))^2)]
  apply Finset.prod_congr rfl
  intro t _
  rw [rowBlock,part_product,Finset.prod_pow]
  apply congrArg (fun z : G => z^2)
  apply Finset.prod_congr rfl
  intro i hi
  rw [(Finset.mem_filter.mp hi).2]

/-- The actual products of the two balanced prime groups have real fourth
powers modulo seven. The two full groups have matching fourth-power axes. -/
theorem physical_block_axes {e : ℕ} {a b : ℤ} (he : 0<e) (sf : Squarefree e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    (rank : (valuationMatrix e idx).rank≤3) :
    ∃ (tag : e.primeFactors → Fin 4) (A : e.primeFactors → G),
      Function.Surjective tag ∧ ∃ σ sg,
      coefficient σ sg ∈ LinearMap.ker (valuationMatrix e idx).mulVecLin ∧
      (∀ j, cell A tag (fun _ => true) (σ j)=side (sg j)
        ((columnWords π (fun i => e.factorization i) idx j)^2)) ∧
      let B := rowBlock A tag
      (((B 0)^4).im:ZMod 7)=0 ∧ (((B 1)^4).im:ZMod 7)=0 ∧
      ((((B 2)^4).im:ZMod 7)=0 ↔ (((B 3)^4).im:ZMod 7)=0) := by
  obtain ⟨⟨ha,hb⟩,σ,sg,K,_,_⟩ := physical_congruences he sf prim distinct sq π idx norm bound fit rank
  obtain ⟨tag,A,onto,AN,_,W⟩ := physical_presentation he sf prim distinct sq π idx norm bound fit σ sg K
  let B := rowBlock A tag
  have U : (e:ZMod 7)≠0 := inert_unit (by decide) prim sq
  have N (t : Fin 4) : (normZ (B t):ZMod 7)≠0 := by
    change (normZ (rowBlock A tag t):ZMod 7)≠0
    rw [rowBlock,norm_product,Int.cast_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw [AN,Int.cast_natCast]
    intro Z
    exact U ((ZMod.natCast_eq_zero_iff e 7).mpr
      (((ZMod.natCast_eq_zero_iff (i:ℕ) 7).mp Z).trans (Nat.mem_primeFactors.mp i.property).2.1))
  have a0 := (ZMod.intCast_zmod_eq_zero_iff_dvd a 7).mpr ha
  have b0 := (ZMod.intCast_zmod_eq_zero_iff_dvd b 7).mpr hb
  have D (j : Fin 4) : (directions a b j:ZMod 7)=0 := by
    fin_cases j <;> simp [directions,a0,b0]
  have C (j : Fin 4) : (offset (columnWords π (fun i => e.factorization i) idx j):ZMod 7)=0 := by
    rcases abs_eq_abs.mp (fit j) with H|H <;> simp [H,D]
  have real (j : Fin 4) :
      (((∏ i : Fin 4, (part (B i) (pattern j i))^2 : G).im : ℤ):ZMod 7)=0 := by
    change (((∏ i : Fin 4, (part (rowBlock A tag i) (pattern j i))^2 : G).im : ℤ):ZMod 7)=0
    rw [←cell_eq_block_product]
    have H := W (σ.symm j)
    rw [σ.apply_symm_apply] at H
    rw [H]
    have Z := C (σ.symm j)
    change (((columnWords π (fun i => e.factorization i) idx (σ.symm j))^2).im:ZMod 7)=0 at Z
    cases sg (σ.symm j)
    · simpa only [side,Bool.false_eq_true,if_false,Zsqrtd.im_star,Int.cast_neg,neg_eq_zero] using Z
    · exact Z
  exact ⟨tag,A,onto,σ,sg,K,W,axes_of_blocks B N real⟩

#print axioms cell_eq_block_product
#print axioms physical_block_axes
end MagicSquareCenter.MixedInertOffsets
