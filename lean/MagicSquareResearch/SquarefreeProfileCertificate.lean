import MagicSquareResearch.SquarefreeProfileCertificateTable
import MagicSquareResearch.CenterBoundedDepthRelation
import MagicSquareResearch.SquarefreeThreeCoefficients
import Mathlib.Data.Fin.Tuple.Sort

/-! The eight profiles for a physical squarefree center in the rank-three branch. -/
namespace SquarefreeProfileCertificate

def profile (c : Fin 4 → ℤ) : Profile :=
  let w (j : Fin 4) := (c j).natAbs
  let p := Tuple.sort w
  normalize (w (p 0)) (w (p 1)) (w (p 2)) (w (p 3))

private def sign (a : ℤ) : ℤ := if 0≤a then 1 else -1

private theorem abs_sign (a : ℤ) : |sign a|=1 := by unfold sign; split <;> decide

private theorem sign_ne_zero (a : ℤ) : sign a≠0 := by unfold sign; split <;> decide

private theorem signed_magnitude (a : ℤ) : (a.natAbs:ℤ)*sign a=a := by
  rw [Int.natCast_natAbs]
  by_cases h : 0≤a
  · simp [sign,h,abs_of_nonneg h]
  · simp [sign,h,abs_of_neg (lt_of_not_ge h)]

/-- A nonzero normal of height at most four has one of the eight profiles
if the ternary columns are active and distinct up to sign. -/
theorem profile_of_normal {ι : Type*} (R : ι → Fin 4 → ℤ) (c : Fin 4 → ℤ)
    (bounds : ∀ i j, |R i j|≤1) (sparse : ∀ i, Sparse (R i))
    (active : ∀ j, ∃ i, R i j≠0)
    (separate : ∀ j l : Fin 4, j≠l → ¬((∀ i, R i j=R i l) ∨ ∀ i, R i j= -R i l))
    (nonzero : c≠0) (height : ∀ j, |c j|≤4) (rel : ∀ i, (∑ j, R i j*c j)=0) :
    profile c ∈ profiles := by
  let w (j : Fin 4) := (c j).natAbs
  let p := Tuple.sort w
  let V (i : ι) (j : Fin 4) := sign (c (p j))*R i (p j)
  have Vbounds (i j) : |V i j|≤1 := by
    simpa [V,abs_mul,abs_sign] using bounds i (p j)
  have Vsparse (i) : Sparse (V i) := by
    obtain ⟨k,K⟩ := sparse i
    refine ⟨p.symm k,fun j hj => mul_ne_zero (sign_ne_zero _) (K _ ?_)⟩
    intro eq
    exact hj (by simpa using congrArg p.symm eq)
  have Vactive (j) : ∃ i, V i j≠0 := by
    obtain ⟨i,H⟩ := active (p j)
    exact ⟨i,mul_ne_zero (sign_ne_zero _) H⟩
  have Vseparate (j l : Fin 4) (ne : j≠l) :
      ¬((∀ i, V i j=V i l) ∨ ∀ i, V i j= -V i l) := by
    intro bad
    apply separate (p j) (p l) (p.injective.ne ne)
    rcases bad with H|H <;> by_cases hj : 0≤c (p j) <;> by_cases hl : 0≤c (p l)
    all_goals first
      | left; intro i; have E := H i; simp [V,sign,hj,hl] at E; omega
      | right; intro i; have E := H i; simp [V,sign,hj,hl] at E; omega
  have Vrel (i) : dot (w (p 0)) (w (p 1)) (w (p 2)) (w (p 3)) (V i)=0 := by
    have E : (∑ j, (w (p j):ℤ)*V i j)=0 := calc
      _ = ∑ j, (w j:ℤ)*(sign (c j)*R i j) := Equiv.sum_comp p _
      _ = ∑ j, R i j*c j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [←mul_assoc,show (w j:ℤ)*sign (c j)=c j from signed_magnitude _]
        ring
      _ = 0 := rel i
    simpa only [dot,Fin.sum_univ_four] using E
  have mono : Monotone (w ∘ p) := Tuple.monotone_sort w
  have W4 : w (p 3)≤4 := by
    have H := height (p 3)
    rw [←Int.natCast_natAbs] at H
    exact_mod_cast H
  have W0 : w (p 3)≠0 := by
    intro zero
    apply nonzero
    funext j
    obtain ⟨l,rfl⟩ := p.surjective j
    have H : w (p l)≤w (p 3) := mono (Fin.le_last l)
    rw [zero] at H
    exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero H)
  exact normalized_profile V Vbounds Vsparse Vactive Vseparate
    (mono (by decide : (0:Fin 4)≤1)) (mono (by decide : (1:Fin 4)≤2))
    (mono (by decide : (2:Fin 4)≤3)) W4 W0 Vrel

end SquarefreeProfileCertificate

namespace MagicSquareCenter.GaussianWords

open ThreePrimeResidual MagicSquares.Witness SquarefreeProfileCertificate

/-- A relation on all actual prime rows with its normalized absolute profile.
The rank-three condition is the sole premise beyond the squarefree physical
grid and its usual Gaussian word certificate. -/
theorem physical_squarefree_profiles {e : ℕ} {a b : ℤ} (he : 0<e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (∏ i, TwoPrimeCenter.block (π i) (e.factorization i) (idx i j))|=
      |directions a b j|)
    (rank : (valuationMatrix e idx).rank≤3) (free : Squarefree e) :
    ∃ c : Fin 4 → ℤ, c≠0 ∧
      (fun j => (c j:ℚ)) ∈ LinearMap.ker (valuationMatrix e idx).mulVecLin ∧
      (∀ i, ∑ j, clearedWeight e idx i j*c j=0) ∧ profile c∈profiles := by
  obtain ⟨c,cn,ker,rel,height⟩ := physical_kernel_squarefree he prim distinct sq π idx norm bound fit rank free
  let R := clearedWeight e idx
  have pos (i : e.primeFactors) : 0<e.factorization i := by
    obtain ⟨hp,dvd,_⟩ := Nat.mem_primeFactors.mp i.property
    exact hp.factorization_pos_of_dvd he.ne' dvd
  have one (i : e.primeFactors) : e.factorization i=1 :=
    le_antisymm (free.natFactorization_le_one i) (pos i)
  have cast (i j) : (R i j:ℚ)=weight (e.factorization i) (idx i j) := by
    simp [R,clearedWeight,weight,one]
  have bounded (i j) : |R i j|≤1 := by
    have B := bound i j
    rw [one i] at B
    change |(idx i j:ℤ)-e.factorization i|≤1
    rw [one i,abs_le]
    omega
  have sparse' (i) : Sparse (R i) := by
    obtain ⟨k,K⟩ := (row_extremal he prim sq π idx norm bound fit i).2
    refine ⟨k,fun j ne h => ?_⟩
    have N := K j ne
    change |weight (e.factorization i) (idx i j)|=1 at N
    rw [←cast i j,h,Int.cast_zero,abs_zero] at N
    norm_num at N
  have active (j) : ∃ i, R i j≠0 := by
    simpa [R,clearedWeight,one] using squarefree_active_column distinct π idx one fit j
  have apart (j l : Fin 4) (ne : j≠l) :
      ¬((∀ i, R i j=R i l) ∨ ∀ i, R i j= -R i l) := by
    intro bad
    apply columns_separated π (fun i => e.factorization i) pos idx bound distinct fit ne
    rcases bad with H|H
    · exact Or.inl (fun i => by rw [←cast i j,←cast i l,H i])
    · exact Or.inr (fun i => by rw [←cast i j,←cast i l,H i,Int.cast_neg])
  exact ⟨c,cn,ker,rel,profile_of_normal R c bounded sparse' active apart cn height rel⟩

/-- The factorization and fit are recovered from the primitive grid itself. -/
theorem primitive_grid_squarefree_profiles {e : ℕ} {a b : ℤ} (he : 0<e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j)) (free : Squarefree e) :
    ∃ (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ),
      (∀ i, normZ (π i)=(i:ℕ)) ∧ (∀ i j, idx i j≤2*e.factorization i) ∧
      (∀ j, |offset (∏ i, TwoPrimeCenter.block (π i) (e.factorization i) (idx i j))|=|directions a b j|) ∧
      ((valuationMatrix e idx).rank=4 ∨
        ∃ c : Fin 4 → ℤ, c≠0 ∧
          (fun j => (c j:ℚ)) ∈ LinearMap.ker (valuationMatrix e idx).mulVecLin ∧
          (∀ i, ∑ j, clearedWeight e idx i j*c j=0) ∧ profile c∈profiles) := by
  obtain ⟨π,idx,norm,bound,fit⟩ := physical_words he prim sq
  refine ⟨π,idx,norm,bound,fit,?_⟩
  rcases le_or_gt (valuationMatrix e idx).rank 3 with rank|rank
  · exact Or.inr (physical_squarefree_profiles he prim distinct sq π idx norm bound fit rank free)
  · have high := (valuationMatrix e idx).rank_le_card_width
    simp only [Fintype.card_fin] at high
    exact Or.inl (by omega)

#print axioms SquarefreeProfileCertificate.profile_of_normal
#print axioms physical_squarefree_profiles
#print axioms primitive_grid_squarefree_profiles
end MagicSquareCenter.GaussianWords
