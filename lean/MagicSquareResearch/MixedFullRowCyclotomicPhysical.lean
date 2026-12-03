import MagicSquareResearch.MixedFullRowCyclotomicRows
import MagicSquareResearch.CenterOffsetDenominatorProfileRows

/-! Recover the row labels and the Gaussian cells from any physical 1122 factorization. -/
namespace MagicSquareCenter.MixedFullRow
open ThreePrimeResidual ThreePrimeResidual.Physical ThreePrimeResidual.Physical.Binary
open GaussianWords PhaseRelations SquarefreeDoublePair OffsetDenominator.Profile
open SquarefreeDenseBlocks (digitWeight polarity)

private theorem oriented_factor (z : G) (d l : Digit) (b c : Bool)
    (E : digitWeight d=polarity b*(polarity c*digitWeight l)) :
    side c (TwoPrimeCenter.block z 1 d.val)=part (side b z) l := by
  cases b <;> cases c <;> fin_cases d <;> fin_cases l <;>
    norm_num [digitWeight,polarity,side,part,TwoPrimeCenter.block,star_mul,star_pow,mul_comm] at *

/-- These are the words before restoring the signs of the physical imaginary parts.
Each prime generator is conjugated once for its entire row. -/
theorem physical_presentation {e : ℕ} {a b : ℤ} (he : 0<e) (sf : Squarefree e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    (σ : Equiv.Perm (Fin 4)) (sg : Fin 4 → Bool)
    (ker : coefficient σ sg ∈ LinearMap.ker (valuationMatrix e idx).mulVecLin) :
    ∃ (tag : e.primeFactors → Fin 4) (A : e.primeFactors → G),
      Function.Surjective tag ∧ (∀ i, normZ (A i)=(i:ℕ)) ∧
      (∀ i : e.primeFactors, HasType σ sg (fun j => weight (e.factorization i) (idx i j)) (tag i)) ∧
      ∀ j, cell A tag (fun _ => true) (σ j)=side (sg j) ((columnWords π (fun i => e.factorization i) idx j)^2) := by
  classical
  obtain ⟨tag,onto,T⟩ := type_assignment he sf prim distinct sq π idx norm bound fit σ sg ker
  have E (i : e.primeFactors) : ∃ b : Bool, ∀ j, weight (e.factorization i) (idx i j)=polarity b*(polarity (sg j)*digitWeight (pattern (σ j) (tag i))) := by
    rcases T i with H|H
    · exact ⟨true,fun j => by simpa [polarity,row_entry] using congrFun H j⟩
    · exact ⟨false,fun j => by cases C : sg j <;> simpa [polarity,row_entry,C] using congrFun H j⟩
  choose b B using E
  let A (i : e.primeFactors) := side (b i) (π i)
  refine ⟨tag,A,onto,fun i => (side_norm ..).trans (norm i),T,fun j => ?_⟩
  have factor (i : e.primeFactors) : side (sg j) (TwoPrimeCenter.block (π i) (e.factorization i) (idx i j)) =
      part (A i) (pattern (σ j) (tag i)) := by
    obtain ⟨hp,pe,_⟩ := Nat.mem_primeFactors.mp i.property
    have one := Nat.factorization_eq_one_of_squarefree sf hp pe
    let d : Digit := ⟨idx i j,by have := bound i j; omega⟩
    rw [one]
    exact oriented_factor (π i) d _ (b i) _ (by simpa only [one,weight,Nat.cast_one,div_one,digitWeight,d] using B i j)
  simp only [cell,if_true,Finset.prod_pow]
  rw [←show (∏ i, side (sg j) (TwoPrimeCenter.block (π i) (e.factorization i) (idx i j))) =
    ∏ i, part (A i) (pattern (σ j) (tag i)) from Finset.prod_congr rfl (fun i _ => factor i)]
  cases sg j <;> simp [side,columnWords,star_prod,star_pow]

/-- Every mixed placement is normalized by giving the heavy corner value a, the light
corner value b, and the heavy edge value a+b. Absolute fits allow the required signs. -/
theorem restore_signs {ι : Type*} [Fintype ι] (A : ι → G) (tag : ι → Fin 4) (v : Fin 4 → ℤ)
    (fit : ∀ j, |(cell A tag (fun _ => true) j).im|=|v j|) :
    ∃ sign : Fin 4 → Bool, ∀ j, (cell A tag sign j).im=v j := by
  have pick j : ∃ s : Bool, (if s then cell A tag (fun _ => true) j else -(cell A tag (fun _ => true) j)).im=v j := by
    rcases abs_eq_abs.mp (fit j) with H|H
    · exact ⟨true,H⟩
    · exact ⟨false,by simp [H]⟩
  choose sign S using pick
  exact ⟨sign,fun j => by cases H : sign j <;> simpa [cell,H] using S j⟩

#print axioms physical_presentation
#print axioms restore_signs
end MagicSquareCenter.MixedFullRow
