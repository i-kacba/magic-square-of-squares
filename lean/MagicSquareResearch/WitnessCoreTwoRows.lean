import MagicSquareResearch.CubeCoreBoard

/-! Concrete reconstruction and rejection controls for the two-row search. -/
namespace MagicSquareCenter.Witness.CoreTwoRows

open MagicSquareCenter.CubeCore

def first : Fin 3 → ℕ := ![47,353,71]
def second : Fin 3 → ℕ := ![127,145,23]
def colFactor : Fin 3 → ℕ := ![1,1,7]
def firstRoots : Fin 3 → ℕ := ![47,353,497]
def secondRoots : Fin 3 → ℕ := ![635,725,805]

def cross (x y : Fin 3 → ℕ) : Fin 3 → ℤ :=
  let f := fun j => (x j:ℤ)^2
  let g := fun j => (y j:ℤ)^2
  ![f 1*g 2-f 2*g 1,f 2*g 0-f 0*g 2,f 0*g 1-f 1*g 0]

theorem column_vector_control :
    (∀ i, cross first second i = -40068864 * (![1,-2,49] : Fin 3 → ℤ) i) ∧
    Int.gcd (cross first second 0) (Int.gcd (cross first second 1) (cross first second 2)) =
      40068864 := by
  decide +kernel

theorem horizontal_step_control :
    353^2-47^2=(25:ℤ)*(145^2-127^2) := by
  decide +kernel

theorem contents_control :
    content firstRoots = 1 ∧ content secondRoots = 5 ∧
    (∀ j, (firstRoots j).gcd (secondRoots j) = colFactor j) ∧
    (∀ j, firstRoots j = colFactor j * first j ∧ secondRoots j = 5 * colFactor j * second j) := by
  decide +kernel

def controlGrid := grid 525625 401016 122400

theorem first_six_control :
    (∀ j, (firstRoots j:ℤ)^2 = value controlGrid 0 j ∧
      (secondRoots j:ℤ)^2 = value controlGrid 1 j) ∧
    Lines controlGrid 1576875 := by
  constructor
  · decide +kernel
  · exact grid_lines _ _ _

theorem third_row_control :
    (∀ j, value controlGrid 2 j = 2*value controlGrid 1 j-value controlGrid 0 j) ∧
    ∀ j, let n := (value controlGrid 2 j).toNat
         0<n ∧ n.sqrt^2≠n := by
  decide +kernel

theorem rank_zero_control : ∀ j, cross first first j = 0 := by
  decide +kernel

theorem final_guard_control : ¬ (grid 169 120 0).Injective2 := by
  intro h
  have E := h (show grid 169 120 0 0 2 = grid 169 120 0 1 1 by decide)
  exact (by decide : (0:Fin 3)≠1) E.1

#print axioms column_vector_control
#print axioms horizontal_step_control
#print axioms contents_control
#print axioms first_six_control
#print axioms third_row_control
#print axioms rank_zero_control
#print axioms final_guard_control

end MagicSquareCenter.Witness.CoreTwoRows
