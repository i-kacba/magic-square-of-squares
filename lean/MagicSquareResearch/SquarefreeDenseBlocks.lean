import MagicSquareResearch.SquarefreeDenseBlocksOrbit
import MagicSquareResearch.SquarefreeDenseBlocksGroup
import MagicSquareResearch.CenterRankThree
import Mathlib.Data.Nat.Squarefree

/-! No signed permutation of 1:2:3:4 lies in the normalized row kernel
at a primitive squarefree center root. -/
namespace MagicSquareCenter.SquarefreeDenseBlocks

open ThreePrimeResidual ThreePrimeResidual.Physical.Binary
open MagicSquareCenter.GaussianWords (weight row_extremal rank_of_physical_words)

def profile (j : Fin 4) : ℚ := (j.val:ℚ)+1

def polarity (s : Bool) : ℚ := if s then 1 else -1

/-- Independent coefficient signs in the original physical column order. -/
def signedCoefficient (weights : Fin 4 → ℚ) (σ : Equiv.Perm (Fin 4))
    (sg : Fin 4 → Bool) (j : Fin 4) : ℚ :=
  polarity (sg j)*weights (σ j)

def coefficient (σ : Equiv.Perm (Fin 4)) (sg : Fin 4 → Bool) (j : Fin 4) : ℚ :=
  polarity (sg j)*profile (σ j)

private def orient (s : Bool) (d : Digit) : Digit := if s then d else complement d

private theorem orient_twice (s : Bool) (d : Digit) : orient s (orient s d)=d := by
  cases s <;> fin_cases d <;> decide

private theorem oriented_weight (s : Bool) (d : Digit) :
    digitWeight (orient s d)=polarity s*digitWeight d := by
  cases s <;> simp [orient,polarity,digitWeight_complement]

/-- In sorted coefficient order the only projective rows with at most
one balanced digit are the three rows of pattern. -/
theorem profile_rows : ∀ v : Fin 4 → Digit,
    (∃ o : Fin 4, ∀ j, j≠o → v j≠1) → (∑ j, profile j*digitWeight (v j))=0 →
    ∃ t : Fin 3, v=(fun j => pattern j t) ∨ v=(fun j => complement (pattern j t)) := by
  decide +kernel

/-- A signed valuation relation with three possible projective rows
partitions the physical words into three primitive coprime blocks. -/
theorem physical_blocks_of_kernel (weights : Fin 4 → ℚ) (P : Matrix3)
    (rowCover : ∀ v : Fin 4 → Digit,
      (∃ o : Fin 4, ∀ j, j≠o → v j≠1) → (∑ j, weights j*digitWeight (v j))=0 →
      ∃ t : Fin 3, v=(fun j => P j t) ∨ v=(fun j => complement (P j t)))
    {e : ℕ} {a b : ℤ} (he : 0<e) (sf : Squarefree e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (∏ i, TwoPrimeCenter.block (π i) (e.factorization i) (idx i j))|=
      |directions a b j|)
    (σ : Equiv.Perm (Fin 4)) (sg : Fin 4 → Bool)
    (mem : signedCoefficient weights σ sg ∈ LinearMap.ker
      (Matrix.of (fun (i : e.primeFactors) j => weight (e.factorization i) (idx i j))).mulVecLin) :
    ∃ A : Fin 3 → G, Blocks A ∧ ∀ j, |offset (value A (P (σ j)))|=|directions a b j| := by
  classical
  rw [LinearMap.mem_ker,Matrix.mulVecLin_apply] at mem
  have hp (i : e.primeFactors) := Nat.mem_primeFactors.mp i.property
  have one (i : e.primeFactors) : e.factorization i=1 :=
    Nat.factorization_eq_one_of_squarefree sf (hp i).1 (hp i).2.1
  let R : RankTwoGroup.Rows e.primeFactors :=
    ⟨Subtype.val,π,fun i => e.factorization i,idx,fun i => (hp i).1,fun i => by
      have := primitive_center_prime_mod_four (hp i).1 (hp i).2.1 prim sq
      omega,
      fun i => by rw [one]; decide,norm,Subtype.val_injective,bound⟩
  have rank : 3≤(Matrix.of R.row).rank :=
    rank_of_physical_words he prim distinct sq π idx norm bound fit
  let M : Matrix3 := fun j t => orient (sg j) (P (σ j) t)
  have classify (i : e.primeFactors) : ∃ t : Fin 3,
      R.row i=(fun j => digitWeight (M j t)) ∨ R.row i= -(fun j => digitWeight (M j t)) := by
    let d (j : Fin 4) : Digit := ⟨idx i j, by have H := bound i j; rw [one i] at H; omega⟩
    have dW (j : Fin 4) : digitWeight (d j)=R.row i j := by
      simp [d,digitWeight,R,RankTwoGroup.Rows.row,one]
    let v (l : Fin 4) := orient (sg (σ.symm l)) (d (σ.symm l))
    have O (l : Fin 4) : digitWeight (v l)=polarity (sg (σ.symm l))*R.row i (σ.symm l) := by
      dsimp only [v]
      rw [oriented_weight,dW]
    have zero : ∑ l, weights l*digitWeight (v l)=0 := by
      rw [←Equiv.sum_comp σ (fun l => weights l*digitWeight (v l))]
      have E := congrFun mem i
      change (∑ j, R.row i j*signedCoefficient weights σ sg j)=0 at E
      simpa only [O,Equiv.symm_apply_apply,signedCoefficient,mul_assoc,mul_left_comm,mul_comm] using E
    obtain ⟨o,extremal⟩ := (row_extremal he prim sq π idx norm bound fit i).2
    have shape : ∃ o : Fin 4, ∀ l, l≠o → v l≠1 := by
      refine ⟨σ o,?_⟩
      intro l ne bal
      have N : σ.symm l≠o := fun E => ne (by rw [←E,σ.apply_symm_apply])
      have E := O l
      rw [bal,show digitWeight 1=0 by norm_num [digitWeight]] at E
      have sg0 : polarity (sg (σ.symm l))≠0 := by cases sg (σ.symm l) <;> norm_num [polarity]
      have Z : R.row i (σ.symm l)=0 := (mul_eq_zero.mp E.symm).resolve_left sg0
      have H : |R.row i (σ.symm l)|=1 := extremal (σ.symm l) N
      rw [Z,abs_zero] at H
      norm_num at H
    obtain ⟨t,choice⟩ := rowCover v shape zero
    have I (j : Fin 4) : d j=orient (sg j) (v (σ j)) := by
      dsimp only [v]
      rw [σ.symm_apply_apply,orient_twice]
    refine ⟨t,?_⟩
    rcases choice with pos|neg
    · left
      funext j
      change R.row i j=digitWeight (orient (sg j) (P (σ j) t))
      rw [←dW j,I j,pos]
    · right
      funext j
      change R.row i j= -digitWeight (orient (sg j) (P (σ j) t))
      rw [←dW j,I j,neg,oriented_weight,oriented_weight,digitWeight_complement,mul_neg]
  obtain ⟨A,B,W⟩ := aggregate_three R M rank classify
  refine ⟨A,B,fun j => ?_⟩
  have H : |offset (value A (M j))|=|directions a b j| := by
    rw [←W]
    exact fit j
  cases h : sg j with
  | false =>
    change |offset (value A (fun t => orient (sg j) (P (σ j) t)))|=_ at H
    simp only [h,orient,Bool.false_eq_true,if_false] at H
    rw [flip_value] at H
    simpa [offset,←star_pow,Zsqrtd.im_star] using H
  | true =>
    simpa [M,orient,h] using H

/-- The excluded relation for every signed permutation and every physical
factorization of the four words. The matrix is the one in CenterRankThree. -/
theorem profile_not_in_kernel {e : ℕ} {a b : ℤ} (he : 0<e) (sf : Squarefree e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (∏ i, TwoPrimeCenter.block (π i) (e.factorization i) (idx i j))|=
      |directions a b j|)
    (σ : Equiv.Perm (Fin 4)) (sg : Fin 4 → Bool) :
    coefficient σ sg ∉ LinearMap.ker
      (Matrix.of (fun (i : e.primeFactors) j => weight (e.factorization i) (idx i j))).mulVecLin := by
  intro mem
  obtain ⟨A,B,F⟩ := physical_blocks_of_kernel profile pattern profile_rows
    he sf prim distinct sq π idx norm bound fit σ sg mem
  exact pattern_excluded B σ F

#print axioms profile_rows
#print axioms physical_blocks_of_kernel
#print axioms profile_not_in_kernel
end MagicSquareCenter.SquarefreeDenseBlocks
