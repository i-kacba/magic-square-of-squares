import MagicSquareResearch.OneInteriorFourThreeBlocks
import MagicSquareResearch.OneInteriorFourThreeLock

/-! The two signed grid relations recover the middle block of the actual words. -/
namespace MagicSquareCenter.OneInteriorFourThree
open ThreePrimeResidual ThreePrimeResidual.Physical.Binary
open GaussianWords PhaseRelations OneInteriorPhase

def residualWord (P : G) (A : Fin 3 → G) : Fin 4 → G :=
  ![P^3*star P*(A 0)^2*(A 2*star (A 2)),
    P^4*(A 0)^2*(A 2)^2,
    (star P)^4*(star (A 0))^2*(A 2)^2,
    (star P)^4*(A 0*star (A 0))*(star (A 2))^2]

theorem middle_factor (P : G) (A : Fin 3 → G) (j : Fin 4) :
    (if j.val<2 then word P A j else star (word P A j))=(A 1)^2*residualWord P A j := by
  fin_cases j
  · change (P^3*star P)*((A 0)^2*(A 1)^2*(A 2*star (A 2))) =
      (A 1)^2*(P^3*star P*(A 0)^2*(A 2*star (A 2)))
    ring
  · change P^4*((A 0)^2*(A 1)^2*(A 2)^2) =
      (A 1)^2*(P^4*(A 0)^2*(A 2)^2)
    ring
  · change star (P^4*((A 0)^2*(star (A 1))^2*(star (A 2))^2)) =
      (A 1)^2*((star P)^4*(star (A 0))^2*(A 2)^2)
    simp only [star_mul,star_pow,star_star]
    ring
  · change star (P^4*((A 0*star (A 0))*(star (A 1))^2*(A 2)^2)) =
      (A 1)^2*((star P)^4*(A 0*star (A 0))*(star (A 2))^2)
    simp only [star_mul,star_pow,star_star]
    ring

def withoutMiddle (P : G) (A : Fin 3 → G) : ℤ :=
  (normZ P)^2 * normZ (A 0) * normZ (A 2)

theorem residual_norm (P : G) (A : Fin 3 → G) (j : Fin 4) :
    normZ (residualWord P A j)=(withoutMiddle P A)^2 := by
  fin_cases j <;> simp [residualWord,withoutMiddle,normZ_mul,normZ_pow,normZ_star] <;> ring

def signedFactors (P : G) (A : Fin 3 → G) (σ : Equiv.Perm (Fin 4))
    (signs : Fin 4 → Bool) (j : Fin 4) : G :=
  (signI (signs j):G)*(residualWord P A (σ j))^2

private theorem abs_offset_star (x : G) : |offset (star x)|=|offset x| := by
  simp [offset,←star_pow,Zsqrtd.im_star]

private theorem abs_offset_oriented (s : Bool) (x : G) :
    |offset (orientedWord s x)|=|offset x| := by
  cases s
  · exact abs_offset_star x
  · rfl

/-- This calculation retains the physical corner and edge labels.
The signs account for the original absolute offsets and for the
conjugations that orient the middle block. -/
theorem signed_layout {P : G} {A : Fin 3 → G} {a b : ℤ} (σ : Equiv.Perm (Fin 4))
    (fit : ∀ j, |offset (word P A (σ j))|=|directions a b j|) :
    ∃ signs : Fin 4 → Bool,
      let v := signedFactors P A σ signs
      ((A 1)^4*sumError v).im=0 ∧ ((A 1)^4*diffError v).im=0 := by
  have orientedFit (j : Fin 4) :
      |offset ((A 1)^2*residualWord P A (σ j))|=|directions a b j| := by
    rw [←middle_factor]
    by_cases h : (σ j).val<2
    · simpa only [if_pos h] using fit j
    · simpa only [if_neg h,abs_offset_star] using fit j
  have sign (j : Fin 4) : ∃ ε : Bool,
      signI ε*offset ((A 1)^2*residualWord P A (σ j))=directions a b j := by
    rcases abs_eq_abs.mp (orientedFit j) with H|H
    · exact ⟨false,by simpa only [signI,Bool.false_eq_true,if_false,one_mul] using H⟩
    · exact ⟨true,by simp [signI,H]⟩
  choose sg S using sign
  let v := signedFactors P A σ sg
  have E (j : Fin 4) : ((A 1)^4*v j).im=directions a b j := by
    have H : (A 1)^4*v j=(signI (sg j):G)*(((A 1)^2*residualWord P A (σ j))^2) := by
      unfold v signedFactors
      ring
    rw [H]
    simpa only [Zsqrtd.im_mul,Zsqrtd.im_intCast,Zsqrtd.re_intCast,zero_mul,add_zero,offset] using S j
  refine ⟨sg,?_⟩
  have L : (A 1)^4*sumError v=(A 1)^4*v 2-((A 1)^4*v 0+(A 1)^4*v 1) := by
    unfold sumError
    ring
  have R : (A 1)^4*diffError v=(A 1)^4*v 3-((A 1)^4*v 0-(A 1)^4*v 1) := by
    unfold diffError
    ring
  change ((A 1)^4*sumError v).im=0 ∧ ((A 1)^4*diffError v).im=0
  rw [L,R]
  simp only [Zsqrtd.im_sub,Zsqrtd.im_add,E]
  simp [directions]

private theorem signed_norm (P : G) (A : Fin 3 → G) (σ : Equiv.Perm (Fin 4))
    (sg : Fin 4 → Bool) (j : Fin 4) :
    normZ (signedFactors P A σ sg j)=(withoutMiddle P A)^4 := by
  rw [signedFactors,normZ_mul,normZ_pow,residual_norm]
  have Z : normZ (signI (sg j):G)=1 := by cases sg j <;> decide
  rw [Z,one_mul]
  ring

/-- The arithmetic condition on the three other blocks is exact.
It uses both equations and bounds the middle norm by the remaining
norms, with no bound assumed on the original center. -/
theorem grouped_recovery {P : G} {A : Fin 3 → G} {a b : ℤ} (Ppos : 0<normZ P)
    (blocks : Blocks A) (σ : Equiv.Perm (Fin 4))
    (fit : ∀ j, |offset (word P A (σ j))|=|directions a b j|) :
    ∃ sg : Fin 4 → Bool,
      let v := signedFactors P A σ sg
      sumError v*star (diffError v)=star (sumError v)*diffError v ∧
      ∃ q : G, (q=sumError v ∨ q=diffError v) ∧ q≠0 ∧
        (star (A 1))^4∣q ∧ (A 1)^4*q=(star (A 1))^4*star q ∧
        (normZ (A 1))^4≤9*(withoutMiddle P A)^4 := by
  obtain ⟨sg,L,R⟩ := signed_layout σ fit
  have Bn : A 1≠0 := by
    intro h
    have E := blocks.big 1
    rw [h,show normZ (0:G)=0 by decide] at E
    omega
  have Cp := (cop_conj (blocks.primitive 1) (blocks.odd 1)).symm
  have N : 0<withoutMiddle P A := by
    unfold withoutMiddle
    exact mul_pos (mul_pos (pow_pos Ppos 2) (zero_lt_one.trans (blocks.big 0)))
      (zero_lt_one.trans (blocks.big 2))
  exact ⟨sg,exact_recovery Bn Cp (pow_pos N 4) (signed_norm P A σ sg) L R⟩

/-- Apply recovery to the physical words and retain the factorization of
their original center in the output. -/
theorem physical_recovery {e : ℕ} {a b : ℤ} (he : 0<e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    {p : e.primeFactors} {s : Fin 4} (H : OneInterior idx p s) (rank : (valuationMatrix e idx).rank≤3)
    (bRank : (OneInteriorPhase.binaryMatrix idx p).rank=3) :
    ∃ (σ : Equiv.Perm (Fin 4)) (A : Fin 3 → G) (sg : Fin 4 → Bool),
      σ s=0 ∧ Blocks A ∧ (∀ t, (p:ℕ).Coprime (normZ (A t)).natAbs) ∧
      (e:ℤ)=((p:ℕ):ℤ)^2*total A ∧
      (let v := signedFactors (π p) A σ sg
       sumError v*star (diffError v)=star (sumError v)*diffError v ∧
       ∃ q : G, (q=sumError v ∨ q=diffError v) ∧ q≠0 ∧
         (star (A 1))^4∣q ∧ (A 1)^4*q=(star (A 1))^4*star q ∧
         (normZ (A 1))^4≤9*(withoutMiddle (π p) A)^4) := by
  obtain ⟨σ,c,A,hs,B,C,E,W⟩ := aggregate_original_words he prim distinct sq π idx norm bound fit H rank bRank
  have D (j : Fin 4) : |offset (word (π p) A (σ j))|=|directions a b j| := by
    rw [←W,abs_offset_oriented]
    exact fit j
  have positive : 0<normZ (π p) := by
    rw [norm]
    exact_mod_cast (Nat.mem_primeFactors.mp p.property).1.pos
  obtain ⟨sg,K⟩ := grouped_recovery positive B σ D
  exact ⟨σ,A,sg,hs,B,C,E,K⟩

#print axioms grouped_recovery
#print axioms physical_recovery
end MagicSquareCenter.OneInteriorFourThree

