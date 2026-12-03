import MagicSquareResearch.Rank5544PlacesFinite

/-! Kernel residue certificates for the four exceptional places. -/
namespace MagicSquareRank5544.Translated
open MagicSquareCorner5544
open MagicSquareRank5544

private def allResidues (p : ℕ) (f : ZMod (placeMod p) → Bool) : Bool :=
  (List.range (placeMod p)).all fun a => f (a:ZMod (placeMod p))

private theorem allResidues_sound {p : ℕ} [NeZero (placeMod p)] {f : ZMod (placeMod p) → Bool}
    (h : allResidues p f=true) (v : ZMod (placeMod p)) : f v=true := by
  simpa only [ZMod.natCast_zmod_val] using
    (List.all_eq_true.mp h v.val (List.mem_range.mpr v.val_lt))

def checkCases (ab : Bool) (p : ℕ) := allResidues p fun t => allResidues p fun u =>
  if admissible p t u then allResidues p fun v =>
    if (delta ab 0:ZMod (placeMod p))*u^2=(delta ab 1:ZMod (placeMod p))*v^2+
        (root 1:ZMod (placeMod p))*t^2 then allResidues p fun w =>
      if (delta ab 0:ZMod (placeMod p))*u^2=(delta ab 2:ZMod (placeMod p))*w^2+
          (root 2:ZMod (placeMod p))*t^2 then
        residueSign ab p t ![u,v,w] 0 * residueSign ab p t ![u,v,w] 1 *
          residueSign ab p t ![u,v,w] 2 == expected ab p
      else true
    else true
  else true

private theorem tested {ab p} [NeZero (placeMod p)] (h : checkCases ab p=true) : Test ab p := by
  intro t u ad v e1 w e2
  have ht := allResidues_sound h t
  have hu := allResidues_sound ht u
  simp only [ad,if_true] at hu
  have hv := allResidues_sound hu v
  rw [if_pos e1] at hv
  have hw := allResidues_sound hv w
  simpa only [e2,if_true,beq_iff_eq] using hw

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem residue_table : ∀ b : Bool, checkCases b 2=true ∧ checkCases b 5=true ∧
    checkCases b 7=true ∧ checkCases b 11=true := by decide +kernel

theorem small_places (mul : HilbertMulLeft) (signs : HilbertSigns) {ab p t z}
    (h : Chart ab t z) (mem : p∈small) : placeProduct ab p t z=expected ab p := by
  apply small_of_test mul signs h mem
  have choices : p=2 ∨ p=5 ∨ p=7 ∨ p=11 := by simpa [small] using mem
  rcases choices with rfl|rfl|rfl|rfl
  · exact @tested ab 2 ⟨by decide⟩ (residue_table ab).1
  · exact @tested ab 5 ⟨by decide⟩ (residue_table ab).2.1
  · exact @tested ab 7 ⟨by decide⟩ (residue_table ab).2.2.1
  · exact @tested ab 11 ⟨by decide⟩ (residue_table ab).2.2.2

#print axioms small_places
end MagicSquareRank5544.Translated

