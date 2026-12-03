import Mathlib

/-! The two corners pair the four edge entries in two different ways. -/

namespace MagicSquareEdgeClass

theorem four_products_iff_common_class {a b c d : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (IsSquare (a*b) ∧ IsSquare (c*d) ∧ IsSquare (a*c) ∧ IsSquare (b*d)) ↔
      (IsSquare (b/a) ∧ IsSquare (c/a) ∧ IsSquare (d/a)) := by
  constructor
  · rintro ⟨⟨p,hp⟩,_,⟨q,hq⟩,⟨r,hr⟩⟩
    have hn : p ≠ 0 := by
      intro h
      rw [h,mul_zero] at hp
      exact mul_ne_zero ha hb hp
    refine ⟨⟨p/a,?_⟩,⟨q/a,?_⟩,⟨r/p,?_⟩⟩
    · field_simp [ha]; linear_combination hp
    · field_simp [ha]; linear_combination hq
    · rw [div_mul_div_comm]
      apply (div_eq_div_iff ha (mul_ne_zero hn hn)).mpr
      rw [← hp, ← hr]
      ring
  · rintro ⟨⟨p,hp⟩,⟨q,hq⟩,⟨r,hr⟩⟩
    have eb := (div_eq_iff ha).mp hp
    have ec := (div_eq_iff ha).mp hq
    have ed := (div_eq_iff ha).mp hr
    rw [eb,ec,ed]
    exact ⟨⟨a*p,by ring⟩,⟨a*q*r,by ring⟩,⟨a*q,by ring⟩,⟨a*p*r,by ring⟩⟩

theorem box_outer_products (u v : ℚ) :
    let a := 1-u-v
    let b := 1-u+v
    let c := 1+u-v
    let d := 1+u+v
    a*b = (1-u)^2-v^2 ∧ c*d = (1+u)^2-v^2 ∧
    a*c = (1-v)^2-u^2 ∧ b*d = (1+v)^2-u^2 ∧ a+d=2 := by
  dsimp only
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩

#print axioms four_products_iff_common_class
#print axioms box_outer_products

end MagicSquareEdgeClass
