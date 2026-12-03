import MagicSquareResearch.CenterSmallPrimeDepth

/-! The exact equal-valuation square tests at 5, 13 and 17. -/

namespace MagicSquareCenter.PrimeSlopes

private def ModPair {p : ℕ} (u : ZMod p) : Prop :=
  IsSquare (1 + u) ∧ IsSquare (1 - u)

private theorem mod5 : ∀ u : ZMod 5, u ≠ 0 → ¬ ModPair u := by
  unfold ModPair IsSquare
  decide +kernel

private theorem mod13 : ∀ u : ZMod 13, u ≠ 0 → (ModPair u ↔ u = 2 ∨ u = -2) := by
  unfold ModPair IsSquare
  decide +kernel

private theorem mod17 : ∀ u : ZMod 17, u ≠ 0 →
    (ModPair u ↔ (u = 3 ∨ u = -3) ∨ u = 1 ∨ u = -1) := by
  unfold ModPair IsSquare
  decide +kernel

section General

variable {p : ℕ} [Fact p.Prime]

local notation "red" => PadicInt.toZMod (p := p)

/-- A square with zero residue is either zero, or has even valuation at
least two and square leading unit. The zero case is included for local models. -/
def VanishingSquare (x : ℤ_[p]) : Prop :=
  x = 0 ∨ ∃ hx : x ≠ 0, 2 ≤ x.valuation ∧ Even x.valuation ∧
    IsSquare (red (PadicInt.unitCoeff hx : ℤ_[p]))

theorem square_of_zero_residue_iff (h2 : (2 : ZMod p) ≠ 0) {x : ℤ_[p]} (h0 : red x = 0) :
    IsSquare x ↔ VanishingSquare x := by
  by_cases hx : x = 0
  · subst x
    exact ⟨fun _ => Or.inl rfl, fun _ => IsSquare.zero⟩
  have hval : x.valuation ≠ 0 := by
    intro hz
    have hc := PadicInt.unitCoeff_spec hx
    rw [hz, pow_zero, mul_one] at hc
    exact (((PadicInt.unitCoeff hx).isUnit.map red).ne_zero) (hc ▸ h0)
  rw [square_iff_unit_coeff h2 hx]
  constructor
  · rintro ⟨h, hs⟩
    refine Or.inr ⟨hx, ?_, h, hs⟩
    obtain ⟨k, hk⟩ := h
    omega
  · rintro (h | ⟨_, _, he, hs⟩)
    · exact (hx h).elim
    · exact ⟨he, hs⟩

private theorem pair_red {u : ℤ_[p]} (h : SquarePair 1 u) : ModPair (red u) := by
  exact ⟨by simpa only [map_add, map_one] using h.1.map red,
    by simpa only [map_sub, map_one] using h.2.map red⟩

private theorem pair_lift (h2 : (2 : ZMod p) ≠ 0) {u : ℤ_[p]}
    (h : ModPair (red u)) (hp : 1 + red u ≠ 0) (hm : 1 - red u ≠ 0) :
    SquarePair 1 u := by
  have hp0 : red (1+u) ≠ 0 := by simpa only [map_add, map_one] using hp
  have hm0 : red (1-u) ≠ 0 := by simpa only [map_sub, map_one] using hm
  exact ⟨(MagicSquares.Witness.EdgeSieve.edge_unit_square_iff h2 hp0).mpr
      (by simpa only [map_add, map_one] using h.1),
    (MagicSquares.Witness.EdgeSieve.edge_unit_square_iff h2 hm0).mpr
      (by simpa only [map_sub, map_one] using h.2)⟩

end General

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

theorem critical5 {u : ℤ_[5]} (hu : PadicInt.toZMod u ≠ 0) :
    ¬ SquarePair 1 u :=
  fun h => mod5 _ hu (pair_red h)

theorem critical13 {u : ℤ_[13]} (hu : PadicInt.toZMod u ≠ 0) :
    SquarePair 1 u ↔ PadicInt.toZMod u = 2 ∨ PadicInt.toZMod u = -2 := by
  have ht := mod13 _ hu
  refine ⟨fun h => ht.mp (pair_red h), ?_⟩
  intro h
  apply pair_lift (by decide : (2 : ZMod 13) ≠ 0) (ht.mpr h)
  all_goals rcases h with hz | hz <;> rw [hz] <;> decide

theorem critical17 {u : ℤ_[17]} (hu : PadicInt.toZMod u ≠ 0) :
    SquarePair 1 u ↔
      (PadicInt.toZMod u = 3 ∨ PadicInt.toZMod u = -3) ∨
      (PadicInt.toZMod u = 1 ∧ VanishingSquare (1-u)) ∨
      (PadicInt.toZMod u = -1 ∧ VanishingSquare (1+u)) := by
  let r := PadicInt.toZMod (p := 17)
  change SquarePair 1 u ↔
    (r u = 3 ∨ r u = -3) ∨ (r u = 1 ∧ VanishingSquare (1-u)) ∨
    (r u = -1 ∧ VanishingSquare (1+u))
  have h2 : (2 : ZMod 17) ≠ 0 := by decide
  have twoSq : IsSquare (2 : ZMod 17) := ⟨6, by decide⟩
  have plus {h : r u = -1} : IsSquare (1+u) ↔ VanishingSquare (1+u) :=
    square_of_zero_residue_iff h2 (by change r (1+u) = 0; rw [map_add, map_one, h]; decide)
  have minus {h : r u = 1} : IsSquare (1-u) ↔ VanishingSquare (1-u) :=
    square_of_zero_residue_iff h2 (by change r (1-u) = 0; rw [map_sub, map_one, h]; decide)
  have hplus (h : r u = 1) : IsSquare (1+u) := by
    have hred : r (1+u) = 2 := by rw [map_add, map_one, h]; decide
    exact (MagicSquares.Witness.EdgeSieve.edge_unit_square_iff h2 (hred ▸ h2)).mpr
      (hred ▸ twoSq)
  have hminus (h : r u = -1) : IsSquare (1-u) := by
    have hred : r (1-u) = 2 := by rw [map_sub, map_one, h]; decide
    exact (MagicSquares.Witness.EdgeSieve.edge_unit_square_iff h2 (hred ▸ h2)).mpr
      (hred ▸ twoSq)
  constructor
  · intro hs
    rcases (mod17 _ hu).mp (pair_red hs) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h, (minus (h := h)).mp hs.2⟩)
    · exact Or.inr (Or.inr ⟨h, (plus (h := h)).mp hs.1⟩)
  · rintro (h | ⟨h, hs⟩ | ⟨h, hs⟩)
    · apply pair_lift h2 ((mod17 _ hu).mpr (Or.inl h))
      all_goals rcases h with hz | hz <;> rw [hz] <;> decide
    · exact ⟨hplus h, (minus (h := h)).mpr hs⟩
    · exact ⟨(plus (h := h)).mpr hs, hminus h⟩

end MagicSquareCenter.PrimeSlopes
