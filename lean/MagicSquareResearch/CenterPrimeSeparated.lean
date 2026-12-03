import MagicSquareResearch.CenterPrimeDirections

/-! Distinct cells can be required already in the residue field at every
split center prime at least 29. -/
namespace MagicSquareCenter.PrimeSlopes
open Finset

private theorem small_primes {p : ℕ} [Fact p.Prime] (hp : p%4=1) (small : p<29) :
    p=5 ∨ p=13 ∨ p=17 := by
  have table : ∀ k : Fin 29, k.val.Prime → k.val%4=1 → k.val=5 ∨ k.val=13 ∨ k.val=17 := by decide +kernel
  exact table ⟨p,small⟩ Fact.out hp

private def ThreeSquares {p : ℕ} (t : ZMod p) : Prop :=
  (t≠0 ∧ IsSquare t) ∧ (t-1≠0 ∧ IsSquare (t-1)) ∧ (t+1≠0 ∧ IsSquare (t+1))

private theorem three_iff {p : ℕ} [Fact p.Prime] (t : ZMod p) :
    UnitDirection t ↔ ThreeSquares t := by simp only [UnitDirection,ThreeSquares,char_one_iff]

private theorem none5 : ¬∃ t : ZMod 5, ThreeSquares t := by
  unfold ThreeSquares IsSquare
  decide +kernel

private theorem none13 : ¬∃ t : ZMod 13, ThreeSquares t := by
  unfold ThreeSquares IsSquare
  decide +kernel

private theorem none17 : ¬∃ t : ZMod 17, ThreeSquares t := by
  unfold ThreeSquares IsSquare
  decide +kernel

theorem exists_unit_iff {p : ℕ} [Fact p.Prime] (hp : p%4=1) :
    (∃ t : ZMod p, UnitDirection t) ↔ 29≤p := by
  refine ⟨?_,exists_unit_direction hp⟩
  intro existsT
  by_contra! h
  obtain ⟨t,ht⟩ := existsT
  have H := (three_iff t).mp ht
  rcases small_primes hp h with rfl|rfl|rfl
  · exact none5 ⟨t,H⟩
  · exact none13 ⟨t,H⟩
  · exact none17 ⟨t,H⟩

/-- The extra ratios giving an entry collision away from t=0,±1. -/
def Separated {p : ℕ} (t : ZMod p) : Prop :=
  t≠2 ∧ t≠ -2 ∧ 2*t≠1 ∧ 2*t≠ -1

private theorem sep29 : ∃ t : ZMod 29, ThreeSquares t ∧ Separated t := by
  unfold ThreeSquares Separated IsSquare
  decide +kernel

private theorem sep37 : ∃ t : ZMod 37, ThreeSquares t ∧ Separated t := by
  unfold ThreeSquares Separated IsSquare
  decide +kernel

private theorem sep41 : ∃ t : ZMod 41, ThreeSquares t ∧ Separated t := by
  unfold ThreeSquares Separated IsSquare
  decide +kernel

private theorem sep53 : ∃ t : ZMod 53, ThreeSquares t ∧ Separated t := by
  unfold ThreeSquares Separated IsSquare
  decide +kernel

private theorem sep61 : ∃ t : ZMod 61, ThreeSquares t ∧ Separated t := by
  unfold ThreeSquares Separated IsSquare
  decide +kernel

private theorem many_directions {p : ℕ} [Fact p.Prime] (hp : p%4=1) (large : 65≤p) :
    4 < directionCount p := by
  have count := count_identity hp
  have bound := cubic_bound hp
  let S := ∑ t : ZMod p, char p (t*(t-1)*(t+1))
  change 8*(directionCount p:ℤ)=(p:ℤ)-11-4*char p 2+S at count
  change S^2≤4*(p:ℤ) at bound
  have two : (2:ZMod p)≠0 := by apply Ring.two_ne_zero; rw [ZMod.ringChar_zmod_n]; omega
  have le : char p 2≤1 := by rcases quadraticChar_dichotomy two with c|c <;> change char p 2=_ at c <;> omega
  by_contra! h
  have hle : (p:ℤ)-47 ≤ -S := by omega
  have sq := mul_self_le_mul_self (show (0:ℤ)≤p-47 by omega) hle
  have big : (65:ℤ)≤p := by exact_mod_cast large
  nlinarith only [sq,bound,big,sq_nonneg ((p:ℤ)-65)]

theorem exists_separated_direction {p : ℕ} [Fact p.Prime] (hp : p%4=1) (large : 29≤p) :
    ∃ t : ZMod p, UnitDirection t ∧ Separated t := by
  classical
  by_cases small : p<65
  · have table : ∀ k : Fin 65, k.val.Prime → k.val%4=1 → 29≤k.val →
        k.val=29 ∨ k.val=37 ∨ k.val=41 ∨ k.val=53 ∨ k.val=61 := by decide +kernel
    rcases table ⟨p,small⟩ Fact.out hp large with rfl|rfl|rfl|rfl|rfl
    all_goals simp only [three_iff]
    · exact sep29
    · exact sep37
    · exact sep41
    · exact sep53
    · exact sep61
  have two : (2:ZMod p)≠0 := by apply Ring.two_ne_zero; rw [ZMod.ringChar_zmod_n]; omega
  have lower := many_directions hp (by omega)
  by_contra! h
  let exceptions : Finset (ZMod p) := {2,-2,1/2,(-1)/2}
  have sub : (univ.filter (UnitDirection (p:=p)))⊆exceptions := by
    intro t ht
    have H := h t (mem_filter.mp ht).2
    simp only [Separated,not_and_or,not_not] at H
    rcases H with h|h|h|h
    · simp [exceptions,h]
    · simp [exceptions,h]
    · have eq : t=1/2 := (eq_div_iff two).mpr (mul_comm t 2 ▸ h)
      simp [exceptions,eq]
    · have eq : t=(-1)/2 := (eq_div_iff two).mpr (mul_comm t 2 ▸ h)
      simp [exceptions,eq]
  have upper : exceptions.card ≤ 4 := by
    have H (a : ZMod p) (s : Finset (ZMod p)) := card_insert_le a s
    dsimp [exceptions]
    grw [H, H, H,card_singleton]
  exact (not_lt_of_ge ((card_le_card sub).trans upper)) lower

#print axioms exists_unit_iff
#print axioms exists_separated_direction
end MagicSquareCenter.PrimeSlopes
