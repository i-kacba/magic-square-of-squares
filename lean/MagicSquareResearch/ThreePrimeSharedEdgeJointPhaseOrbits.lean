import MagicSquareResearch.ThreePrimeSharedEdgeJointInterior

/-! Side assignments, corrected signs and the seven physical orbits. -/
namespace ThreePrimeResidual.SharedEdge.JointPhase

/-- Two side rows followed by the three corrected signs, with true for +1. -/
abbrev Orientation := (Fin 3 → Bool) × (Fin 3 → Bool) × (Fin 3 → Bool)

/-- Exchange prime rows, conjugate the two prime generators independently,
exchange the retained corners and change all signs. -/
abbrev Move := Bool × Bool × Bool × Bool × Bool

def cornerSwap (j : Fin 3) : Fin 3 := ![1,0,2] j

def flip (g b : Bool) : Bool := if g then !b else b

def move (g : Move) (o : Orientation) : Orientation :=
  let j := fun i => if g.2.2.2.1 then cornerSwap i else i
  (fun i => flip g.2.1 (if g.1 then o.2.1 (j i) else o.1 (j i)),
   fun i => flip g.2.2.1 (if g.1 then o.1 (j i) else o.2.1 (j i)),
   fun i => flip g.2.2.2.2 (o.2.2 (j i)))

def separate (o : Orientation) : Prop := Function.Injective (fun i => (o.1 i,o.2.1 i))

instance (o : Orientation) : Decidable (separate o) :=
  inferInstanceAs (Decidable (Function.Injective _))

def pivotEdge (k : Fin 7) : Bool := decide (4≤k.val)

def firstSign (k : Fin 7) : Bool := decide (k=0 ∨ k=1 ∨ k=4 ∨ k=5)

def secondSign (k : Fin 7) : Bool := decide (k=0 ∨ k=2 ∨ k=4)

def canonical (k : Fin 7) : Orientation :=
  (if pivotEdge k then ![false,true,true] else ![true,false,true],
   if pivotEdge k then ![true,false,true] else ![true,true,false],
   ![firstSign k,secondSign k,true])

private def opposite (o : Orientation) (i j : Fin 3) : Bool :=
  decide (o.1 i≠o.1 j ∧ o.2.1 i≠o.2.1 j)

private def cornerLabel (a b : Bool) : Fin 7 :=
  if a then if b then 0 else 1 else if b then 2 else 3

def orbit (o : Orientation) : Fin 7 :=
  let a := decide (o.2.2 0=o.2.2 2)
  let b := decide (o.2.2 1=o.2.2 2)
  if opposite o 0 1 then
    if a=b then if a then 4 else 6 else 5
  else if opposite o 0 2 then cornerLabel b a
  else cornerLabel a b

set_option maxHeartbeats 800000 in
theorem orbit_complete :
    ∀ o : Orientation, separate o → ∃ g : Move, move g (canonical (orbit o))=o := by
  decide +kernel

theorem orbit_unique : ∀ (k : Fin 7) (g : Move), orbit (move g (canonical k))=k := by
  decide +kernel

theorem orientation_count :
    (Finset.univ.filter separate : Finset Orientation).card=192 := by
  decide +kernel

#print axioms orbit_complete
#print axioms orbit_unique
#print axioms orientation_count
end ThreePrimeResidual.SharedEdge.JointPhase

