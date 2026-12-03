import MagicSquareResearch.MixedInertOffsetsReduction

/-! The grid forces a transverse step divisible by 19.
All finite reductions are checked by the kernel. -/
namespace MagicSquareModNineteen

abbrev F := ZMod 19
private instance : Fact (Nat.Prime 19) := ⟨by decide⟩

open MagicSquareCenter MagicSquareCenter.MixedInertOffsets

private instance (u : F) : Decidable (Admissible u) := by unfold Admissible; infer_instance

private def offsets : List F := [0,3,-3,4,-4]

private theorem table : ∀ u : F, Admissible u ↔ u ∈ offsets := by decide

private theorem compatible : ∀ a ∈ offsets, ∀ b ∈ offsets,
    a+b ∈ offsets → a-b ∈ offsets → a=0 ∨ b=0 := by
  intro a ha b hb
  simp only [offsets, List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl|rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl|rfl <;> decide

theorem one_step_zero {a b : F} (h : Board a b) : a=0 ∨ b=0 :=
  compatible _ ((table _).mp h.1) _ ((table _).mp h.2.1)
    ((table _).mp h.2.2.1) ((table _).mp h.2.2.2)

/-- An integral grid of squares has a transverse step divisible by 19, at every scale. -/
theorem nineteen_dvd_step {e : ℕ} {a b : ℤ}
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j)) : 19 ∣ a ∨ 19 ∣ b := by
  by_cases unit : (e : F) ≠ 0
  · have hz := one_step_zero (board_of_grid unit sq)
    simpa [unit, ZMod.intCast_zmod_eq_zero_iff_dvd] using hz
  · have he := not_ne_iff.mp unit
    obtain ⟨_, x, hx⟩ := sq 0 0
    obtain ⟨_, y, hy⟩ := sq 2 2
    change (e:ℤ)^2+a=(x:ℤ)^2 at hx
    change (e:ℤ)^2-a=(y:ℤ)^2 at hy
    have Hx := congrArg (fun z : ℤ => (z:F)) hx
    have Hy := congrArg (fun z : ℤ => (z:F)) hy
    push_cast at Hx Hy
    rw [he] at Hx Hy
    simp at Hx Hy
    have inert : ∀ x y : F, x^2+y^2=0 → x=0 := by decide
    have xx : (x:F)=0 := inert _ (y:F) (by linear_combination -Hx-Hy)
    left
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 19).mp
    simpa [xx] using Hx

#print axioms one_step_zero
#print axioms nineteen_dvd_step
end MagicSquareModNineteen
