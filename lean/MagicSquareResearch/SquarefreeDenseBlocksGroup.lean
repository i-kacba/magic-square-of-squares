import MagicSquareResearch.RankTwoGroupProduct
import MagicSquareResearch.ThreePrimeBinaryPhysical

/-! Aggregate the three projective row types into composite Gaussian blocks. -/
namespace MagicSquareCenter.SquarefreeDenseBlocks

open ThreePrimeResidual ThreePrimeResidual.Physical.Binary
open scoped BigOperators

def digitWeight (d : Digit) : ℚ := (d.val:ℚ)-1

theorem digitWeight_complement (d : Digit) : digitWeight (complement d) = -digitWeight d := by
  fin_cases d <;> norm_num [digitWeight,complement]

private theorem factor_part {ι : Type*} (R : RankTwoGroup.Rows ι)
    {i : ι} {j : Fin 4} {w : Fin 4 → ℚ} (A : R.row i=w ∨ R.row i= -w)
    (d : Digit) (E : w j=digitWeight d) :
    TwoPrimeCenter.block (R.π i) (R.k i) (R.idx i j) =
      part (R.oriented w i ^ R.k i) d := by
  classical
  have K : (R.k i:ℚ)≠0 := by exact_mod_cast (R.positive i).ne'
  have direct (t : Digit) (H : R.row i j=digitWeight t) :
      TwoPrimeCenter.block (R.π i) (R.k i) (R.idx i j)=part (R.π i^R.k i) t := by
    unfold RankTwoGroup.Rows.row digitWeight at H
    rw [div_eq_iff K] at H
    have I : R.idx i j=t.val*R.k i := by
      exact_mod_cast (show (R.idx i j:ℚ)=(t.val:ℚ)*(R.k i:ℚ) by linarith only [H])
    rw [I]
    have diff : 2*R.k i-R.k i=R.k i := by omega
    fin_cases t <;> simp [TwoPrimeCenter.block,part,star_pow,←pow_mul,Nat.mul_comm,diff]
  by_cases same : R.row i=w
  · have H : R.row i j=digitWeight d := (congrFun same j).trans E
    simpa [RankTwoGroup.Rows.oriented,same] using direct d H
  · have H := congrFun (A.resolve_left same) j
    change R.row i j= -(w j) at H
    rw [E,←digitWeight_complement] at H
    rw [direct _ H]
    simp only [RankTwoGroup.Rows.oriented,if_neg same]
    fin_cases d <;> simp [part,complement,star_pow,mul_comm]

private theorem part_product {ι : Type*} (f : ι → G) (s : Finset ι) (d : Digit) :
    part (∏ i ∈ s, f i) d=∏ i ∈ s, part (f i) d := by
  fin_cases d <;> simp [part,star_prod,←Finset.prod_pow,Finset.prod_mul_distrib]

/-- If all rows have one of three shapes, rank at least three forces all
three to occur, even when some of the specified shapes could coincide. -/
private theorem uses_all {ι : Type*} [Fintype ι] (v : ι → Fin 4 → ℚ) (w : Fin 3 → Fin 4 → ℚ)
    (rank : 3≤(Matrix.of v).rank) (tag : ι → Fin 3)
    (row : ∀ i, v i=w (tag i) ∨ v i= -w (tag i)) : Function.Surjective tag := by
  classical
  intro t
  by_contra! absent
  let U := {u : Fin 3 // u≠t}
  have cap : Fintype.card U<3 := by
    simpa only [Fintype.card_fin] using
      (Fintype.card_subtype_lt (α:=Fin 3) (p:=fun u => u≠t) (x:=t) (by simp))
  let C : Matrix ι U ℚ := Matrix.of (fun i u =>
    if u.val=tag i then (if v i=w (tag i) then 1 else -1) else 0)
  let D : Matrix U (Fin 4) ℚ := Matrix.of (fun u j => w u.val j)
  have E : Matrix.of v=C*D := by
    ext i j
    rw [Matrix.mul_apply,Finset.sum_eq_single (⟨tag i,absent i⟩ : U)]
    · change v i j = (if tag i=tag i then (if v i=w (tag i) then 1 else -1) else 0)*w (tag i) j
      by_cases h : v i=w (tag i)
      · rw [if_pos rfl,if_pos h,one_mul,congrFun h j]
      · rw [if_pos rfl,if_neg h,neg_one_mul]
        exact congrFun ((row i).resolve_left h) j
    · intro u _ ne
      have N : u.val≠tag i := fun e => ne (Subtype.ext e)
      change (if u.val=tag i then (if v i=w (tag i) then 1 else -1) else 0)*w u.val j=0
      rw [if_neg N,zero_mul]
    · simp
  rw [E] at rank
  have H := rank.trans ((Matrix.rank_mul_le_left C D).trans C.rank_le_card_width)
  omega

/-- Each row group carries its own composite norm and exact Gaussian word.
The rank condition ensures that each block norm exceeds one. -/
theorem aggregate_three {ι : Type*} [Fintype ι] (R : RankTwoGroup.Rows ι) (M : Matrix3)
    (rank : 3≤(Matrix.of R.row).rank)
    (classify : ∀ i, ∃ t : Fin 3, R.row i=(fun j => digitWeight (M j t)) ∨
      R.row i= -(fun j => digitWeight (M j t))) :
    ∃ A : Fin 3 → G, Blocks A ∧ ∀ j, R.word Finset.univ j=value A (M j) := by
  classical
  let w (t : Fin 3) (j : Fin 4) := digitWeight (M j t)
  choose tag row using classify
  let s (t : Fin 3) := Finset.univ.filter (fun i => tag i=t)
  let A (t : Fin 3) := R.generator (s t) (w t)
  have hit := uses_all R.row w rank tag row
  have present (t : Fin 3) : (s t).Nonempty := by
    obtain ⟨i,hi⟩ := hit t
    exact ⟨i,by simp [s,hi]⟩
  have dj {t u : Fin 3} (ne : t≠u) : Disjoint (s t) (s u) := by
    rw [Finset.disjoint_left]
    intro i hi hu
    exact ne (((Finset.mem_filter.mp hi).2).symm.trans (Finset.mem_filter.mp hu).2)
  have B : Blocks A := ⟨fun t => R.primitive_generator (s t) (w t),
    fun t => R.odd_generator (s t) (w t),fun t => R.large_generator (w t) (present t),
    fun t u ne => R.coprime_generators (w t) (w u) (dj ne)⟩
  refine ⟨A,B,?_⟩
  intro j
  have block (t : Fin 3) : R.word (s t) j=part (A t) (M j t) := by
    unfold RankTwoGroup.Rows.word
    change (∏ i ∈ s t, TwoPrimeCenter.block (R.π i) (R.k i) (R.idx i j))=
      part (∏ i ∈ s t, R.oriented (w t) i ^ R.k i) (M j t)
    rw [part_product]
    apply Finset.prod_congr rfl
    intro i hi
    have H := row i
    change R.row i=w (tag i) ∨ R.row i= -w (tag i) at H
    rw [(Finset.mem_filter.mp hi).2] at H
    exact factor_part R H (M j t) rfl
  calc R.word Finset.univ j = ∏ t, R.word (s t) j :=
        (Finset.prod_fiberwise Finset.univ tag
          (fun i => TwoPrimeCenter.block (R.π i) (R.k i) (R.idx i j))).symm
       _ = value A (M j) := by simp only [block,Fin.prod_univ_three,value]

#print axioms aggregate_three
end MagicSquareCenter.SquarefreeDenseBlocks
