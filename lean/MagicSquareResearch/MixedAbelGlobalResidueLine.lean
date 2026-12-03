import MagicSquareResearch.MixedAbelGlobalResidue
import Mathlib.FieldTheory.SplittingField.Construction

/-! The global residue theorem for the rational line via partial fractions. -/
namespace MagicSquareCenter.MixedAbelGlobalResidue

open scoped LaurentSeries BigOperators Classical
open Polynomial

noncomputable section

variable {K : Type*} [Field K]

private theorem partial_fractions (p q : K[X]) (M : q.Monic) (S : q.Splits) :
    ∃ (P : K[X]) (c : (a : K) → Fin (q.roots.count a) → K),
      pRat p / pRat q = pRat P +
        ∑ a ∈ q.roots.toFinset, ∑ n : Fin (q.roots.count a), RatFunc.C (c a n)*pole a^(n.val+1) := by
  classical
  let s := q.roots.toFinset
  let m := q.roots.count
  let L : K → K[X] := fun a => X-C a
  have Q : q=∏ a ∈ s, L a ^ m a := by
    exact (S.eq_prod_roots_of_monic M).trans (Finset.prod_multiset_map_count _ _)
  have hc : Set.Pairwise s fun a b => IsCoprime (L a) (L b) :=
    fun a _ b _ ne => isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ne))
  have pL (a : K) : algebraMap K[X] (RatFunc K) (L a)=RatFunc.X-RatFunc.C a := by
    simp only [L,map_sub,RatFunc.algebraMap_X,RatFunc.algebraMap_C]
  have hi (a : K) (_ : a∈s) : pole a*pRat (L a)=1 := by
    have H := RatFunc.algebraMap_ne_zero (show L a≠0 from X_sub_C_ne_zero a)
    rw [pL] at H
    change pole a * algebraMap K[X] (RatFunc K) (L a)=1
    rw [pL,pole,inv_mul_cancel₀ H]
  obtain ⟨P,r,hr,E⟩ := mul_prod_pow_inverse_eq_quo_add_sum_rem_mul_pow_inverse
    (K:=RatFunc K) (s:=s) (g:=L) p (fun a _ => monic_X_sub_C a) hc m hi
  have E' : pRat p/pRat q=pRat P+∑ a∈s, ∑ n : Fin (m a), pRat (r a n)*pole a^(n.val+1) := by
    calc
      _ = pRat p * ∏ a ∈ s, pole a ^ m a := by
        change algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q = _
        rw [Q,map_prod,div_eq_mul_inv,←Finset.prod_inv_distrib]
        simp only [map_pow,inv_pow,pL,pole]
      _ = _ := E
  refine ⟨P,fun a n => (r a n).coeff 0,E'.trans ?_⟩
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro j _
  have C : r a j = Polynomial.C ((r a j).coeff 0) := by
    by_cases hz : r a j=0
    · simp [hz]
    apply eq_C_of_natDegree_eq_zero
    have D := hr a ha j
    rw [degree_eq_natDegree hz,show (L a).degree=1 from degree_X_sub_C a] at D
    have D' : (r a j).natDegree<1 := by exact_mod_cast D
    omega
  exact congrArg (· * pole a^(j.val+1)) ((congrArg pRat C).trans (RatFunc.algebraMap_C _))

/-- Every finite point outside the zeros of q has zero residue.
The sum over the zeros and infinity is zero, with arbitrary pole orders. -/
theorem line_residue_sum_of_split (p q : K[X]) (M : q.Monic) (S : q.Splits) :
    let f := pRat p/pRat q
    (∀ a ∉ q.roots.toFinset, resFinite a f=0) ∧
      (∑ a ∈ q.roots.toFinset, resFinite a f) + resInfinity f=0 := by
  classical
  let f := pRat p/pRat q
  let s := q.roots.toFinset
  let m := q.roots.count
  obtain ⟨P,c,E⟩ := partial_fractions p q M S
  change f=pRat P+∑ b∈s, ∑ n : Fin (m b), RatFunc.C (c b n)*pole b^(n.val+1) at E
  have fin (a : K) : resFinite a f =
      ∑ b ∈ s, ∑ n : Fin (m b), if a=b ∧ n.val=0 then c b n else 0 := by
    rw [E]
    simp only [map_add,map_sum,resFinite_poly,zero_add,finite_pole_residue]
  have inf : resInfinity f= -(∑ b∈s, ∑ n : Fin (m b), if n.val=0 then c b n else 0) := by
    rw [E]
    simp only [map_add,map_sum,resInfinity_poly,zero_add,infinity_pole_residue,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro b hb
    apply Finset.sum_congr rfl
    intro n hn
    split <;> simp_all
  change (∀ a ∉ s, resFinite a f=0) ∧ (∑ a∈s, resFinite a f)+resInfinity f=0
  constructor
  · intro a ha
    rw [fin]
    exact Finset.sum_eq_zero (fun b hb => Finset.sum_eq_zero (fun n _ => by
      have ne : a≠b := fun H => ha (H ▸ hb)
      simp [ne]))
  · rw [inf,←sub_eq_add_neg,sub_eq_zero]
    apply Finset.sum_congr rfl
    intro a ha
    rw [fin,Finset.sum_eq_single_of_mem a ha]
    · simp
    · intro b hb ne
      apply Finset.sum_eq_zero
      intro n hn
      simp [Ne.symm ne]

theorem line_residue_sum (f : RatFunc K) (S : f.denom.Splits) :
    (∀ a ∉ f.denom.roots.toFinset, resFinite a f=0) ∧
      (∑ a∈f.denom.roots.toFinset, resFinite a f)+resInfinity f=0 := by
  simpa only [RatFunc.num_div_denom] using line_residue_sum_of_split f.num f.denom (RatFunc.monic_denom f) S

/-- Base-change to the splitting field of the denominator. This presents
the same rational function by mapping its numerator and denominator. -/
theorem line_residue_sum_splittingField (f : RatFunc K) :
    let L := f.denom.SplittingField
    let p : L[X] := f.num.map (algebraMap K L)
    let q : L[X] := f.denom.map (algebraMap K L)
    let F : RatFunc L := pRat p / pRat q
    (∀ a ∉ q.roots.toFinset, resFinite a F=0) ∧
      (∑ a∈q.roots.toFinset, resFinite a F)+resInfinity F=0 := by
  exact line_residue_sum_of_split _ _ ((RatFunc.monic_denom f).map _)
    (Polynomial.SplittingField.splits f.denom)

#print axioms line_residue_sum_of_split
#print axioms line_residue_sum_splittingField

end
end MagicSquareCenter.MixedAbelGlobalResidue
