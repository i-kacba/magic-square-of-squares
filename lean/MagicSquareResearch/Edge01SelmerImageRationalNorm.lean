import MagicSquareResearch.Edge01SelmerImageRational
import Mathlib.Algebra.BigOperators.Fin

/-! The seven norm equations of FullTwo as characters of the actual field norm. -/
namespace MagicSquares.Witness.EdgeSieve.Edge01SelmerImageRational

open Edge01Abel Edge01SelmerRank Edge01SelmerImageNorm
open MagicSquareCenter.MixedDyadicDivisors (SquareClasses squareClass)
open Multiplicative
noncomputable section

abbrev basisPairs105 : Fin 9 → ℚ × ℚ := fun i => (rationalFullTwo% units105)[i.val]'(by exact i.isLt)
abbrev basisPairs385 : Fin 10 → ℚ × ℚ := fun i => (rationalFullTwo% units385)[i.val]'(by exact i.isLt)
abbrev pairNorm (n : ℕ) (u : ℚ × ℚ) : ℚ := u.1^2-(n:ℚ)*u.2^2

/-- Sign, 2, 3, 5, 7, 11, 17. Bit i of each word selects global column i. -/
def normMasks : Fin 7 → ℕ := ![7354369,15738882,3147780,4198408,8396816,16777248,64]
def entry (j : Fin 7) (i : ℕ) : ZMod 2 := if (normMasks j).testBit i then 1 else 0

set_option maxHeartbeats 3500000 in
theorem literal_norm_rows : (rationalFullTwo% equations).take 7=List.ofFn normMasks := by
  decide +kernel

theorem normA_nonzero : ∀ i, pairNorm 105 (basisPairs105 i)≠0 := by decide +kernel
theorem normB_nonzero : ∀ i, pairNorm 385 (basisPairs385 i)≠0 := by decide +kernel

private theorem pair_nonzero (n : ℕ) (nsq : ¬IsSquare (n:ℚ)) (u : ℚ × ℚ)
    (h : pairNorm n u≠0) : pairValue n u≠0 := by
  intro z
  apply h
  let _ : FiniteDimensional ℚ (QuadraticField n) := (quadraticPowerBasis n).finite
  exact ((pair_norm n nsq u).symm.trans (congrArg (Algebra.norm ℚ) z)).trans (Algebra.norm_zero ..)

def generatorA (i : Fin 9) : SquareClasses (QuadraticField 105) :=
  squareClass (pairValue 105 (basisPairs105 i))
    (pair_nonzero 105 (by decide +kernel) _ (normA_nonzero i))
def generatorB (i : Fin 10) : SquareClasses (QuadraticField 385) :=
  squareClass (pairValue 385 (basisPairs385 i))
    (pair_nonzero 385 (by decide +kernel) _ (normB_nonzero i))

theorem norm_bits_rational : ∀ (j i : Fin 7), entry j i = if j=i then 1 else 0 := by
  decide +kernel

set_option maxHeartbeats 2500000 in
theorem norm_bits_quadratic :
    (∀ (j : Fin 7) (i : Fin 9), bitValue (places j) (pairNorm 105 (basisPairs105 i))=entry j (7+i.val)) ∧
    (∀ (j : Fin 7) (i : Fin 10), bitValue (places j) (pairNorm 385 (basisPairs385 i))=entry j (16+i.val)) := by
  decide +kernel

theorem read_norm_A (j : Fin 7) (i : Fin 9) :
    ((character (places j) (place_ok j)).comp (squareClassNorm (QuadraticField 105))
      (generatorA i)).toAdd=entry j (7+i.val) := by
  rw [MonoidHom.comp_apply,generatorA,squareClassNorm_apply,character_value,pair_norm 105 (by decide +kernel)]
  exact norm_bits_quadratic.1 j i

theorem read_norm_B (j : Fin 7) (i : Fin 10) :
    ((character (places j) (place_ok j)).comp (squareClassNorm (QuadraticField 385))
      (generatorB i)).toAdd=entry j (16+i.val) := by
  rw [MonoidHom.comp_apply,generatorB,squareClassNorm_apply,character_value,pair_norm 385 (by decide +kernel)]
  exact norm_bits_quadratic.2 j i

/-- The selected rational bit is fixed by the two actual quadratic classes. -/
theorem actual_norm_bits (G : DivisorClass) (j : Fin 7) :
    coordinates (etaleEvaluation G).1.toMul j+
      coordinates (squareClassNorm _ (etaleEvaluation G).2.1.toMul) j+
      coordinates (squareClassNorm _ (etaleEvaluation G).2.2.toMul) j=0 := by
  have E := congrArg (fun c => (character (places j) (place_ok j) c).toAdd) (etaleEvaluation_norm G)
  simpa only [coordinates,map_mul,toAdd_mul,map_one,toAdd_one] using E

def globalWord (q : Bits) (a : Fin 9 → ZMod 2) (b : Fin 10 → ZMod 2) : Fin 26 → ZMod 2 :=
  Fin.append q (Fin.append a b)

/-- A representation of each quadratic component by its listed columns discharges all seven
norm rows. The rational block is computed directly from the actual evaluation. -/
theorem actual_fullTwo_norm_rows (G : DivisorClass) (a : Fin 9 → ZMod 2) (b : Fin 10 → ZMod 2)
    (A : basisProduct generatorA a=(etaleEvaluation G).2.1.toMul)
    (B : basisProduct generatorB b=(etaleEvaluation G).2.2.toMul) (j : Fin 7) :
    ∑ i : Fin 26, globalWord (coordinates (etaleEvaluation G).1.toMul) a b i * entry j i=0 := by
  let q := coordinates (etaleEvaluation G).1.toMul
  let f := character (places j) (place_ok j)
  have EA := read_product (f.comp (squareClassNorm (QuadraticField 105))) generatorA a
  have EB := read_product (f.comp (squareClassNorm (QuadraticField 385))) generatorB b
  simp only [f,read_norm_A] at EA
  simp only [f,read_norm_B] at EB
  rw [A] at EA
  rw [B] at EB
  have R := actual_norm_bits G j
  change q j + _ + _=0 at R
  change coordinates (squareClassNorm _ (etaleEvaluation G).2.1.toMul) j=_ at EA
  change coordinates (squareClassNorm _ (etaleEvaluation G).2.2.toMul) j=_ at EB
  rw [EA,EB] at R
  rw [Fin.sum_univ_add (a:=7) (b:=19)]
  conv_lhs => rhs; rw [Fin.sum_univ_add (a:=9) (b:=10)]
  simp only [globalWord,Fin.append_left,Fin.append_right,Fin.val_castAdd,Fin.val_natAdd,norm_bits_rational]
  have offset (k : ℕ) : 7+(9+k)=16+k := by omega
  simpa only [mul_ite,mul_one,mul_zero,Fintype.sum_ite_eq,offset,add_assoc] using R

/-- The selected word is orthogonal to each of the first seven masks in the original matrix. -/
theorem actual_literal_norm_rows (G : DivisorClass) (a : Fin 9 → ZMod 2) (b : Fin 10 → ZMod 2)
    (A : basisProduct generatorA a=(etaleEvaluation G).2.1.toMul)
    (B : basisProduct generatorB b=(etaleEvaluation G).2.2.toMul)
    (r : ℕ) (hr : r ∈ (rationalFullTwo% equations).take 7) :
    ∑ i : Fin 26, globalWord (coordinates (etaleEvaluation G).1.toMul) a b i *
      (if r.testBit i then 1 else 0)=0 := by
  rw [literal_norm_rows,List.mem_ofFn] at hr
  obtain ⟨j,rfl⟩ := hr
  exact actual_fullTwo_norm_rows G a b A B j

#print axioms literal_norm_rows
#print axioms norm_bits_quadratic
#print axioms actual_norm_bits
#print axioms actual_fullTwo_norm_rows
#print axioms actual_literal_norm_rows
end
end MagicSquares.Witness.EdgeSieve.Edge01SelmerImageRational
