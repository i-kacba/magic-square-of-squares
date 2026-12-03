import MagicSquareResearch.MixedDyadicIndexTorsion
import MagicSquareResearch.MixedDyadicSquareclassRows

/-! Four independent rows exhaust the image when the analytic lattice is supplied. -/
namespace MagicSquareCenter.MixedDyadicIndex

open Polynomial MixedDyadicDivisors MixedDyadicSquareclass
noncomputable section

abbrev LocalClasses (f : Factors) :=
  SquareClasses Q × SquareClasses (AdjoinRoot f.G) × SquareClasses (AdjoinRoot f.F)

private theorem squareclass_mul_self {E : Type*} [CommRing E] (x : SquareClasses E) :
    x*x = 1 := by
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (powMonoidHom (α := Eˣ) 2).range x
  rw [← map_mul]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨u,pow_two u⟩

private theorem localclass_mul_self {f : Factors} (x : LocalClasses f) : x*x = 1 := by
  exact Prod.ext (squareclass_mul_self x.1)
    (Prod.ext (squareclass_mul_self x.2.1) (squareclass_mul_self x.2.2))

private def xorMask (m n : Fin 16) : Fin 16 :=
  ⟨m.val ^^^ n.val, Nat.xor_lt_two_pow (n := 4) m.isLt n.isLt⟩

private theorem select_xor {A : Type*} [Monoid A] (a b : Bool) (x : A) (sq : x*x = 1) :
    (if a ^^ b then x else 1) = (if a then x else 1)*(if b then x else 1) := by
  cases a <;> cases b <;> simp [sq]

private theorem choose4_xor {A : Type*} [CommMonoid A] (row : Fin 4 → A)
    (sq : ∀ i, row i * row i = 1) (m n : Fin 16) :
    choose4 (xorMask m n) row = choose4 m row * choose4 n row := by
  simp only [choose4, xorMask, Nat.testBit_xor, select_xor _ _ _ (sq _)]
  ac_rfl

/-- Distinct products follow from the previously proved independence of the
four rows. This step uses only the exponent-two law of squareclasses. -/
theorem row_products_injective (f : Factors) :
    Function.Injective (fun l : Fin 16 => choose4 l f.localRows) := by
  intro i j eq
  change choose4 i f.localRows = choose4 j f.localRows at eq
  have P : choose4 (xorMask i j) f.localRows = 1 := by
    rw [choose4_xor f.localRows (fun k => localclass_mul_self (f.localRows k)) i j, eq]
    exact localclass_mul_self (choose4 j f.localRows)
  have Z : xorMask i j = 0 := (local_basis_independent f _).mp P
  have E : i.val ^^^ j.val = 0 := congrArg Fin.val Z
  apply Fin.ext
  calc
    i.val = (i.val ^^^ j.val) ^^^ j.val := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    _ = j.val := by rw [E, Nat.zero_xor]

/-- A Kummer map on the quotient needs only the realization of the four
individual rows. The quotient has order sixteen, and every image value is
one of their sixteen products. -/
theorem local_image_of_rows {J : Type*} [AddCommGroup J] (f : Factors)
    (H : AddSubgroup J) [H.FiniteIndex] (lattice : H ≃+ ℤ_[2] × ℤ_[2])
    (rep : J → Q[X] × Q[X]) (inj : Function.Injective rep)
    (reduced : ∀ x, Mumford (rep x).1 (rep x).2)
    (negation : ∀ x, (rep (-x)).2 = -(rep x).2)
    (kummer : Multiplicative (J ⧸ (double J).range) →* LocalClasses f)
    (rows : ∀ i : Fin 4, ∃ x, kummer x = f.localRows i) :
    (double J).range.index = 16 ∧ Nat.card (double J).ker = 4 ∧
      ∀ x, ∃ l, choose4 l f.localRows = kummer x := by
  classical
  let A := Multiplicative (J ⧸ (double J).range)
  have cardA : Nat.card A = (double J).range.index := rfl
  obtain ⟨indexEq,indexNe⟩ := doubling_index H lattice
  have t := (torsion_card_le_four f rep inj reduced negation).2
  have ub : Nat.card A ≤ 16 := by rw [cardA,indexEq]; omega
  let : Finite A := Nat.finite_of_card_ne_zero (fun hz => indexNe (cardA.symm.trans hz))
  choose lift realizes using rows
  let w (l : Fin 16) : A := choose4 l lift
  have eval (l : Fin 16) : kummer (w l) = choose4 l f.localRows := by
    simp only [w, choose4, map_mul, apply_ite kummer, map_one, realizes]
  have hw : Function.Injective w := by
    intro m n e
    exact row_products_injective f ((eval m).symm.trans ((congrArg kummer e).trans (eval n)))
  have lb : 16 ≤ Nat.card A := by simpa using Nat.card_le_card_of_injective w hw
  have size : Nat.card A = 16 := Nat.le_antisymm ub lb
  have surj : Function.Surjective w :=
    ((Nat.bijective_iff_injective_and_card w).mpr ⟨hw, by simp [size]⟩).2
  have index16 : (double J).range.index = 16 := cardA.symm.trans size
  have kernel4 : Nat.card (double J).ker = 4 := by
    rw [index16] at indexEq
    omega
  refine ⟨index16, kernel4, ?_⟩
  intro x
  obtain ⟨l,rfl⟩ := surj x
  exact ⟨l,(eval l).symm⟩

#print axioms row_products_injective
#print axioms local_image_of_rows

end
end MagicSquareCenter.MixedDyadicIndex

