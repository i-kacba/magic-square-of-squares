import MagicSquareResearch.MixedInertOffsetsReduction

/-! Small finite-field tables and their application to every mixed placement. -/
namespace MagicSquareCenter.MixedInertOffsets

open SquarefreeDoublePair

private instance decAdmissible {p : ℕ} [NeZero p] (a : ZMod p) : Decidable (Admissible a) :=
  inferInstanceAs (Decidable ((∃ x : ZMod p, x^2=1+a) ∧ (∃ y : ZMod p, y^2=1-a)))

private instance decBoard {p : ℕ} [NeZero p] (a b : ZMod p) : Decidable (Board a b) :=
  inferInstanceAs (Decidable (Admissible a ∧ Admissible b ∧ Admissible (a+b) ∧ Admissible (a-b)))

private instance decHigh {p : ℕ} (a b r : ZMod p) : Decidable (High a b r) :=
  inferInstanceAs (Decidable (a^2+2*r*a*(a+b)+(a+b)^2+r^2=1))

private instance decLow {p : ℕ} (a b r : ZMod p) : Decidable (Low a b r) :=
  inferInstanceAs (Decidable (b^2+2*(2*r^2-1)*b*(a-b)+(a-b)^2=4*r^2*(1-r^2)))

theorem table_three : ∀ a : ZMod 3, Admissible a → a=0 := by decide +kernel

theorem table_seven : ∀ a b : ZMod 7, Board a b → ∀ r, High a b r → Low a b r →
    a=0 ∧ b=0 ∧ (r=1 ∨ r= -1) := by decide +kernel

theorem table_eleven : ∀ a b : ZMod 11, Board a b → ∀ r, High a b r → Low a b r →
    b=0 := by decide +kernel

set_option maxRecDepth 8192 in
theorem table_nineteen : ∀ a b : ZMod 19, Board a b → ∀ r, High a b r → Low a b r →
    b=0 := by decide +kernel

/-- Apply the same residue condition in the normalized coordinates for
all four mixed placements, including either order of the doubled pair. -/
def LayoutResidue {p : ℕ} (C : ZMod p → ZMod p → Prop) (a b : ZMod p) (i j : Fin 4) : Prop :=
  match (min i.val j.val,max i.val j.val) with
  | (0,2) => C a b
  | (0,3) => C a (-b)
  | (1,2) => C b a
  | (1,3) => C b (-a)
  | _ => False

theorem layout_residue {p e : ℕ} [Fact p.Prime] (he : 0<e) (unit : (e:ZMod p)≠0)
    {a b : ℤ} {i j : Fin 4} (sq : ∀ u v, PositiveSquare (grid ((e:ℤ)^2) a b u v))
    (M : MixedLayoutTest ((a:ℚ)/(e:ℚ)^2) ((b:ℚ)/(e:ℚ)^2) i j)
    (C : ZMod p → ZMod p → Prop)
    (cert : ∀ x y, Board x y → ∀ r, High x y r → Low x y r → C x y) :
    LayoutResidue C ((a:ZMod p)/(e:ZMod p)^2) ((b:ZMod p)/(e:ZMod p)^2) i j := by
  let x := (a:ZMod p)/(e:ZMod p)^2
  let y := (b:ZMod p)/(e:ZMod p)^2
  let A := (a:ℚ)/(e:ℚ)^2
  let B := (b:ℚ)/(e:ℚ)^2
  have H : Board x y := board_of_grid unit sq
  have reduce {u v : ℤ} (T : PositiveMixedTest ((u:ℚ)/(e:ℚ)^2) ((v:ℚ)/(e:ℚ)^2))
      (W : Board ((u:ZMod p)/(e:ZMod p)^2) ((v:ZMod p)/(e:ZMod p)^2)) :
      C ((u:ZMod p)/(e:ZMod p)^2) ((v:ZMod p)/(e:ZMod p)^2) := by
    obtain ⟨r,h,l⟩ := reduce_pair he unit T
    exact cert _ _ W r h l
  have direct : PositiveMixedTest A B → C x y := fun T => reduce T H
  have swapped : PositiveMixedTest B A → C y x := fun T => reduce T (board_swap H)
  have changeSign {u v : ℤ} (T : PositiveMixedTest ((u:ℚ)/(e:ℚ)^2) (-((v:ℚ)/(e:ℚ)^2)))
      (W : Board ((u:ZMod p)/(e:ZMod p)^2) ((v:ZMod p)/(e:ZMod p)^2)) :
      C ((u:ZMod p)/(e:ZMod p)^2) (-((v:ZMod p)/(e:ZMod p)^2)) := by
    have H := reduce (u:=u) (v:= -v)
      (by simpa only [Int.cast_neg,neg_div] using T)
      (by simpa only [Int.cast_neg,neg_div] using board_neg_right W)
    simpa only [Int.cast_neg,neg_div] using H
  have negated : PositiveMixedTest A (-B) → C x (-y) := fun T => changeSign T H
  have swappedNegated : PositiveMixedTest B (-A) → C y (-x) := fun T => changeSign T (board_swap H)
  fin_cases i <;> fin_cases j
  all_goals first | exact direct M | exact negated M | exact swapped M | exact swappedNegated M | contradiction

theorem inert_unit {p e : ℕ} [Fact p.Prime] (hp : p%4=3) {a b : ℤ}
    (prim : Primitive (grid ((e:ℤ)^2) a b))
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j)) : (e:ZMod p)≠0 := by
  intro z
  have h := primitive_center_prime_mod_four (show p.Prime from Fact.out)
    ((ZMod.natCast_eq_zero_iff e p).mp z) prim sq
  omega

private theorem residue_zero {a b : ZMod 7} {i j : Fin 4}
    (H : LayoutResidue (fun x y => x=0 ∧ y=0) a b i j) : a=0 ∧ b=0 := by
  fin_cases i <;> fin_cases j
  all_goals first
    | exact H
    | exact ⟨H.1,neg_eq_zero.mp H.2⟩
    | exact ⟨H.2,H.1⟩
    | exact ⟨neg_eq_zero.mp H.2,H.1⟩
    | contradiction

/-- All four unscaled offsets vanish modulo seven, for every mixed placement. -/
theorem layout_mod_seven {e : ℕ} (he : 0<e) {a b : ℤ} {i j : Fin 4}
    (prim : Primitive (grid ((e:ℤ)^2) a b))
    (sq : ∀ u v, PositiveSquare (grid ((e:ℤ)^2) a b u v))
    (M : MixedLayoutTest ((a:ℚ)/(e:ℚ)^2) ((b:ℚ)/(e:ℚ)^2) i j) :
    (7:ℤ)∣a ∧ (7:ℤ)∣b := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have unit : (e:ZMod 7)≠0 := inert_unit (by decide) prim sq
  have H := layout_residue he unit sq M (fun x y => x=0 ∧ y=0)
    (fun x y B r h l => ⟨(table_seven x y B r h l).1,(table_seven x y B r h l).2.1⟩)
  obtain ⟨A,B⟩ := residue_zero H
  have en : (e:ZMod 7)^2≠0 := pow_ne_zero 2 unit
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 7).mp ((div_eq_zero_iff.mp A).resolve_right en),
    (ZMod.intCast_zmod_eq_zero_iff_dvd b 7).mp ((div_eq_zero_iff.mp B).resolve_right en)⟩

#print axioms table_three
#print axioms table_seven
#print axioms table_eleven
#print axioms table_nineteen
#print axioms layout_residue
#print axioms layout_mod_seven
end MagicSquareCenter.MixedInertOffsets
