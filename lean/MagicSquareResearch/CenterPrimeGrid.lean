import MagicSquareResearch.CenterPrimeSeparated

/-! The split-prime direction test in the actual order of the nine magic cells. -/
namespace MagicSquareCenter.PrimeSlopes

/-- The four offsets in the ratio chart, evaluated at a square scale. -/
theorem offset_chars_iff {p : ℕ} [Fact p.Prime] (hp : p%4=1)
    {a : ZMod p} (ha : char p a=1) (t : ZMod p) :
    (char p (a*t)=1 ∧ char p (a-a*t)=1 ∧ char p (a+a*t)=1) ↔ UnitDirection t := by
  have neg : char p (-1)=1 := (char_one_iff _).mpr
    ⟨neg_ne_zero.mpr one_ne_zero,ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)⟩
  rw [show a-a*t = (-1)*a*(t-1) by ring, show a+a*t = a*(t+1) by ring]
  simp only [map_mul,neg,ha,one_mul,UnitDirection]

/-- Row-major entries of the reduced grid at corner offsets 1 and t. -/
def residueCells {p : ℕ} (t : ZMod p) : List (ZMod p) :=
  [1,-1-t,t,-1+t,0,1-t,-t,1+t,-1]

theorem residueCells_nodup {p : ℕ} [Fact p.Prime] (hp : p%4=1)
    {t : ZMod p} (unit : UnitDirection t) (sep : Separated t) : (residueCells t).Nodup := by
  obtain ⟨h0,h1,hn⟩ := unit
  have t0 := ((char_one_iff _).mp h0).1
  have tm := ((char_one_iff _).mp h1).1
  have tp := ((char_one_iff _).mp hn).1
  have two : (2:ZMod p) ≠ 0 := by apply Ring.two_ne_zero; rw [ZMod.ringChar_zmod_n]; omega
  obtain ⟨s1,s2,s3,s4⟩ := sep
  have dt0 := mul_ne_zero two t0
  have dtm := mul_ne_zero two tm
  have dtp := mul_ne_zero two tp
  simp only [residueCells,List.nodup_cons,List.not_mem_nil,List.nodup_nil,List.mem_cons,
    not_or,and_true]
  repeat' apply And.intro
  all_goals grind

/-- A residue grid with four unit-square offsets and pairwise distinct entries. -/
theorem exists_distinct_residue_grid {p : ℕ} [Fact p.Prime] (hp : p%4=1) :
    (∃ t : ZMod p, UnitDirection t ∧ (residueCells t).Nodup) ↔ 29≤p := by
  refine ⟨fun ⟨t,ht,_⟩ => (exists_unit_iff hp).mp ⟨t,ht⟩, ?_⟩
  intro large
  obtain ⟨t,ut,st⟩ := exists_separated_direction hp large
  exact ⟨t,ut,residueCells_nodup hp ut st⟩

#print axioms offset_chars_iff
#print axioms residueCells_nodup
#print axioms exists_distinct_residue_grid
end MagicSquareCenter.PrimeSlopes
