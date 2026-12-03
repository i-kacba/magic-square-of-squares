import MagicSquareResearch.Rank5544ClassBLarge
import MagicSquareResearch.Rank5544PlacesTwo
import MagicSquareResearch.Rank5544BridgeTriples
import MagicSquareResearch.Rank5544PlacesReciprocity
import MagicSquareResearch.HilbertReciprocity

/-! The reverse pairing excludes every global primitive point on class B. -/
namespace MagicSquareRank5544
open MagicSquareCorner5544

namespace ClassB

def finiteSign (p : ℕ) : ℤ := if p∈([5,13,17,61] : List ℕ) then -1 else 1

theorem bad_places {t : ℤ} {z : Fin 3 → ℤ} (h : coverEquations classB (t^2) z)
    (tn : t≠0) (cp : IsCoprime (z 0) t) {p : ℕ} (mem : p∈bad) :
    localProduct true p t z = finiteSign p := by
  have trivialPlace {q : ℕ} (hq : q∈[7,113,769]) : localProduct true q t z=1 :=
    square_unit_product (by rwa [square_unit_places.2]) _ _
  have candidates : p=2 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=41 ∨ p=61 ∨ p=73 ∨ p=113 ∨ p=769 := by
    simpa [bad] using mem
  rcases candidates with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact local_sign_B_two h tn cp
  · exact ClassB.small_places hilbertFormula_mul_left hilbertFormula_eq_one_or (p:=5) (Or.inl rfl) h tn cp
  · exact trivialPlace (by decide)
  · exact ClassB.small_places hilbertFormula_mul_left hilbertFormula_eq_one_or (p:=11) (Or.inr (Or.inl rfl)) h tn cp
  · apply local_sign_B_thirteen h tn
    exact (primitive_pair (by decide : Nat.Prime 13) cp).imp_right (fun hu => ⟨0,hu⟩)
  · exact ClassB.small_places hilbertFormula_mul_left hilbertFormula_eq_one_or (p:=17) (Or.inr (Or.inr rfl)) h tn cp
  · exact local_sign_mixed (p:=41) (r:=true) (by decide +kernel) h tn cp
  · exact ClassB.large_places hilbertFormula_mul_left hilbertFormula_eq_one_or (p:=61) (Or.inl rfl) h tn cp
  · exact ClassB.large_places hilbertFormula_mul_left hilbertFormula_eq_one_or (p:=73) (Or.inr rfl) h tn cp
  · exact trivialPlace (by decide)
  · exact trivialPlace (by decide)

theorem real_place {t : ℤ} {z : Fin 3 → ℤ} (h : coverEquations classB (t^2) z)
    (tn : t≠0) : (∏ i : Fin 3, (if tangent true t z i<0 ∧ classA i<0 then (-1:ℤ) else 1)) = -1 := by
  let L := tangent true t z
  have ne := tangent_nonzero (r:=true) tn h
  have neg := reverse_real_sign h (ne 1) (ne 2)
  change L 1 * L 2 < 0 at neg
  rw [Fin.prod_univ_three]
  change ((if L 0<0 ∧ (85:ℤ)<0 then (-1:ℤ) else 1) *
    (if L 1<0 ∧ (-671:ℤ)<0 then -1 else 1) *
    (if L 2<0 ∧ (-57035:ℤ)<0 then -1 else 1)) = -1
  rcases mul_neg_iff.mp neg with ⟨hp,hn⟩|⟨hn,hp⟩ <;> norm_num [hn,not_lt_of_ge hp.le]

end ClassB

/-- No primitive affine integral chart of the B cover satisfies the conic equations. -/
theorem no_primitive_classB {t : ℤ} {z : Fin 3 → ℤ} (tn : t≠0) (cp : IsCoprime (z 0) t) :
    ¬ coverEquations classB (t^2) z := by
  intro h
  have ne := tangent_nonzero (r:=true) tn h
  have product_eq := finite_product_of_reciprocity hilbert_reciprocity (tangent true t z) classA ne
    (by decide +kernel) (fun p hp out => good_prime_product hp out true h
      ((primitive_pair hp cp).imp_right (fun hu => ⟨0,hu⟩)) ne)
  change (∏ p ∈ bad.toFinset, localProduct true p t z) = _ at product_eq
  have finite : (∏ p ∈ bad.toFinset, localProduct true p t z) = 1 := by
    calc
      _ = ∏ p ∈ bad.toFinset, ClassB.finiteSign p := Finset.prod_congr rfl fun p hp =>
        ClassB.bad_places h tn cp (List.mem_toFinset.mp hp)
      _ = 1 := by decide +kernel
  rw [finite,ClassB.real_place h tn] at product_eq
  omega

/-- The B premise of `rankInput_iff_three`. -/
theorem no_global_classB : ¬ GlobalPoint classB := by
  rintro ⟨t,z,tn,cp,_,h⟩
  exact no_primitive_classB tn cp h

#print axioms no_primitive_classB
#print axioms ClassB.bad_places
#print axioms ClassB.real_place
#print axioms no_global_classB
end MagicSquareRank5544
