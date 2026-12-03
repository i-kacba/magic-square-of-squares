import MagicSquareResearch.ThreeCompositeRowTypesBlocks
import MagicSquareResearch.SquarefreeDenseBlocksGroup
import MagicSquareResearch.CenterRankThree
import Mathlib.Data.Fintype.EquivFin

/-! Four projective exponent rows are required at every binary primitive center. -/
namespace MagicSquareCenter.GaussianWords

open ThreePrimeResidual MagicSquares.Witness
open ThreePrimeResidual.Physical (AtMostOne)
open ThreePrimeResidual.Physical.Binary
open MagicSquareCenter.SquarefreeDenseBlocks (digitWeight aggregate_three)

def rowSignSetoid : Setoid (Fin 4 → ℚ) where
  r a b := a=b ∨ a= -b
  iseqv := by
    refine ⟨fun _ => Or.inl rfl,?_,?_⟩
    · intro a b h
      rcases h with h|h
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h,neg_neg])
    · intro a b c h k
      rcases h with h|h <;> rcases k with k|k
      · exact Or.inl (h.trans k)
      · exact Or.inr (h.trans k)
      · exact Or.inr (by rw [h,k])
      · exact Or.inl (by rw [h,k,neg_neg])

/-- The projective row types actually present, identifying a row with its
negative and retaining all four physical column positions. -/
noncomputable def projectiveRowTypes {ι : Type*} [Fintype ι] (R : ι → Fin 4 → ℚ) :
    Finset (Quotient rowSignSetoid) := by
  classical
  exact Finset.univ.image (fun i => Quotient.mk rowSignSetoid (R i))

/-- If every index of the actual four Gaussian words is an endpoint or a
midpoint, the normalized exponent rows have at least four distinct types
up to a common sign on each row. Neither the depths nor the prime count
are bounded. -/
theorem four_projective_row_types {e : ℕ} {a b : ℤ} (he : 0<e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (∏ i, TwoPrimeCenter.block (π i) (e.factorization i) (idx i j))|=
      |directions a b j|)
    (binary : ∀ i j, idx i j=0 ∨ idx i j=e.factorization i ∨ idx i j=2*e.factorization i) :
    4≤(projectiveRowTypes (fun (i : e.primeFactors) j => weight (e.factorization i) (idx i j))).card := by
  classical
  have hp (i : e.primeFactors) := Nat.mem_primeFactors.mp i.property
  let R : RankTwoGroup.Rows e.primeFactors :=
    ⟨Subtype.val,π,fun i => e.factorization i,idx,fun i => (hp i).1,fun i => by
      have := primitive_center_prime_mod_four (hp i).1 (hp i).2.1 prim sq; omega,
      fun i => (hp i).1.factorization_pos_of_dvd he.ne' (hp i).2.1,norm,Subtype.val_injective,bound⟩
  have rk : 3≤(Matrix.of R.row).rank :=
    rank_of_physical_words he prim distinct sq π idx norm bound fit
  have ternary (i : e.primeFactors) (j : Fin 4) : ∃ t : Digit, R.row i j=digitWeight t := by
    have D : (e.factorization i:ℚ)≠0 := by exact_mod_cast (R.positive i).ne'
    change ∃ t : Digit, weight (e.factorization i) (idx i j)=digitWeight t
    rcases binary i j with Z|C|T
    · exact ⟨0,by rw [Z]; simp [weight,digitWeight,D]⟩
    · exact ⟨1,by rw [C]; simp [weight,digitWeight]⟩
    · refine ⟨2,?_⟩
      rw [T,weight,show digitWeight 2=1 by norm_num [digitWeight]]
      push_cast
      exact (div_eq_iff D).mpr (by ring)
  choose digit dig using ternary
  have single_row (i : e.primeFactors) : AtMostOne (fun j => digit i j=1) := by
    obtain ⟨o,O⟩ := (row_extremal he prim sq π idx norm bound fit i).2
    have atO (j) (H : digit i j=1) : j=o := by
      by_contra ne
      have U := O j ne
      change |R.row i j|=1 at U
      rw [dig i j,H,show digitWeight 1=0 by norm_num [digitWeight],abs_zero] at U
      norm_num at U
    exact fun j l J L => (atO j J).trans (atO l L).symm
  change 4≤(projectiveRowTypes R.row).card
  by_contra! small
  let Q : Type := ↥(projectiveRowTypes R.row)
  have size : Fintype.card Q≤Fintype.card (Fin 3) := by
    change Fintype.card (↥(projectiveRowTypes R.row))≤_
    rw [Fintype.card_coe,Fintype.card_fin]
    omega
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le size
  have repr (q : Q) : ∃ i : e.primeFactors, Quotient.mk rowSignSetoid (R.row i)=q.val := by
    have hit := q.property
    change q.val∈projectiveRowTypes R.row at hit
    unfold projectiveRowTypes at hit
    obtain ⟨i,_,I⟩ := Finset.mem_image.mp hit
    exact ⟨i,I⟩
  choose pick pick_eq using repr
  let cl (i : e.primeFactors) : Q := ⟨Quotient.mk rowSignSetoid (R.row i),by
    unfold projectiveRowTypes
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  let M : Matrix3 := fun j => Function.extend (fun q : Q => emb q) (fun q => digit (pick q) j) (fun _ => 2)
  have at_emb (q : Q) (j : Fin 4) : M j (emb q)=digit (pick q) j :=
    emb.injective.extend_apply _ _ _
  have classify (i : e.primeFactors) : ∃ t : Fin 3,
      R.row i=(fun j => digitWeight (M j t)) ∨ R.row i= -(fun j => digitWeight (M j t)) := by
    refine ⟨emb (cl i),?_⟩
    have E : Quotient.mk rowSignSetoid (R.row i)=Quotient.mk rowSignSetoid (R.row (pick (cl i))) :=
      (pick_eq (cl i)).symm
    have rel := Quotient.exact E
    change R.row i=R.row (pick (cl i)) ∨ R.row i= -R.row (pick (cl i)) at rel
    have eq : R.row (pick (cl i))=(fun j => digitWeight (M j (emb (cl i)))) := by
      funext j
      rw [at_emb]
      exact dig _ _
    rwa [eq] at rel
  have single (t : Fin 3) : AtMostOne (fun j => M j t=1) := by
    by_cases in_range : ∃ q : Q, emb q=t
    · obtain ⟨q,rfl⟩ := in_range
      intro j l J L
      exact single_row (pick q) j l ((at_emb q j).symm.trans J) ((at_emb q l).symm.trans L)
    · intro j _ J _
      have H : M j t=2 := Function.extend_apply' _ _ _ in_range
      exact ((by decide : (2:Digit)≠1) (H.symm.trans J)).elim
  obtain ⟨A,B,W⟩ := aggregate_three R M rk classify
  have aligned (j) : |offset (value A (M j))|=|directions a b j| :=
    (congrArg (fun z => |offset z|) (W j).symm).trans (fit j)
  exact ThreeCompositeRowTypes.blocks_excluded B distinct aligned single

#print axioms four_projective_row_types
end MagicSquareCenter.GaussianWords
