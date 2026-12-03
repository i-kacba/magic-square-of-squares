import MagicSquareResearch.Rank5544PlacesTable
import MagicSquareResearch.Rank5544PlacesReciprocity

/-! The finite and real products contradict rational reciprocity on A and AB. -/
namespace MagicSquareRank5544
open MagicSquareCorner5544

namespace Translated

theorem finite_negative (mul : HilbertMulLeft) (signs : HilbertSigns) {ab t z}
    (h : Chart ab t z) : (∏ p ∈ bad.toFinset, placeProduct ab p t z) = -1 := by
  have f : ∀ p ∈ bad.toFinset, placeProduct ab p t z=expected ab p := by
    intro p hp
    by_cases sm : p∈small
    · exact small_places mul signs h sm
    · have tab : ∀ p ∈ bad.toFinset, p∉small →
          p∈([13,17,41,61,73,113,769] : List ℕ) ∧ ∀ ab, expected ab p=1 := by decide +kernel
      obtain ⟨large,sign⟩ := tab p hp sm
      rw [trivial_bad large,sign ab]
  rw [Finset.prod_congr rfl f]
  exact (by decide +kernel : ∀ b, (∏ p∈bad.toFinset, expected b p) = -1) ab

theorem real_positive {ab t z} (h : Chart ab t z) :
    (∏ i : Fin 3, if L ab t z i<0 ∧ partner i<0 then (-1:ℤ) else 1)=1 := by
  rw [Fin.prod_univ_three]
  change ((if _ ∧ (77:ℤ)<0 then (-1:ℤ) else 1) *
    (if _ ∧ (-1:ℤ)<0 then -1 else 1) * (if _ ∧ (-77:ℤ)<0 then -1 else 1))=1
  rcases mul_pos_iff.mp (real_sign h) with hp|hn
  · simp [not_lt.mpr hp.1.le,not_lt.mpr hp.2.le]
  · simp [hn.1,hn.2]

theorem no_global_of_reciprocity (mul : HilbertMulLeft) (signs : HilbertSigns)
    (recip : HilbertReciprocityStatement) (ab : Bool) : ¬GlobalPoint (original ab) := by
  intro P
  obtain ⟨t,z,h⟩ := chart_of_global P
  have kn := (by decide +kernel : ∀ i, partner i≠0)
  have eq := finite_product_of_reciprocity recip (L ab t z) partner (tangent_ne h) kn
    (fun p hp hb => good h hp hb)
  change (∏ p∈bad.toFinset, placeProduct ab p t z)=_ at eq
  rw [finite_negative mul signs h,real_positive h] at eq
  norm_num at eq

#print axioms no_global_of_reciprocity
end Translated
end MagicSquareRank5544

