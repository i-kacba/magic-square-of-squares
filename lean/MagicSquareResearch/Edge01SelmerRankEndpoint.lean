import MagicSquareResearch.Edge01SelmerRankQuotient
import MagicSquareResearch.Edge01SelmerRankModel
import MagicSquareResearch.Edge01AbelClosed43

/-! The exact Kummer input needed by the proven 43-adic edge theorem. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01SelmerRank

open Edge01Abel
noncomputable section

/-- Coordinates in the order of the audited descent: T_A, T_B, P, epsilon, eta. -/
abbrev SelmerCoordinates := Fin 5 → ZMod 2

/-- The expected alternating form in those coordinates. The one checked
off-diagonal entry on the residual plane is the Fisher–Yan value at 17. -/
def pairingModel (x y : SelmerCoordinates) : ZMod 2 :=
  x 3*y 4+x 4*y 3

def inPairingRadical (x : SelmerCoordinates) : Prop := ∀ y, pairingModel x y=0

theorem inPairingRadical_iff (x : SelmerCoordinates) :
    inPairingRadical x ↔ x 3=0 ∧ x 4=0 := by
  constructor
  · intro H
    constructor
    · simpa [pairingModel] using H (![0,0,0,0,1] : SelmerCoordinates)
    · simpa [pairingModel] using H (![0,0,0,1,0] : SelmerCoordinates)
  · rintro ⟨h₃,h₄⟩ y
    simp [pairingModel,h₃,h₄]

private def restrictRadical : {x : SelmerCoordinates // inPairingRadical x} ↪ (Fin 3 → ZMod 2) where
  toFun x i := x.val (Fin.castLE (by decide : 3≤5) i)
  inj' := by
    intro x y h
    obtain ⟨hx₃,hx₄⟩ := (inPairingRadical_iff x.val).mp x.prop
    obtain ⟨hy₃,hy₄⟩ := (inPairingRadical_iff y.val).mp y.prop
    apply Subtype.ext
    funext j
    fin_cases j
    · exact congrFun h 0
    · exact congrFun h 1
    · exact congrFun h 2
    · exact hx₃.trans hy₃.symm
    · exact hx₄.trans hy₄.symm

theorem rank_le_one_from_radical_embedding (fg : AddGroup.FG DivisorClass)
    (κ : (DivisorClass ⧸ doubles DivisorClass) ↪ {x : SelmerCoordinates // inPairingRadical x}) :
    Module.rank ℤ DivisorClass≤1 :=
  rank_le_one_from_three_coordinates fg (κ.trans restrictRadical)

/-- The geometric Kummer kernel and its image in the pairing radical are
explicit inputs on the same affine class group as the disk theorem. -/
theorem rank_of_kummer_radical (fg : AddGroup.FG DivisorClass)
    (κ : DivisorClass →+ SelmerCoordinates)
    (kernel : κ.ker=doubles DivisorClass)
    (image : ∀ a, inPairingRadical (κ a)) :
    Module.rank ℤ DivisorClass≤1 := by
  apply rank_le_one_from_radical_embedding fg
  have E : (DivisorClass ⧸ doubles DivisorClass) ≃+ κ.range := by
    rw [←kernel]
    exact QuotientAddGroup.quotientKerEquivRange κ
  let R : κ.range ↪ {x : SelmerCoordinates // inPairingRadical x} :=
    ⟨fun a => ⟨a.val,by
      obtain ⟨b,hb⟩ := a.prop
      exact hb ▸ image b⟩,fun _ _ h => Subtype.ext (congrArg (fun x : {x : SelmerCoordinates // inPairingRadical x} => x.val) h)⟩
  exact E.toEquiv.toEmbedding.trans R

/-- The affine rank follows from the Kummer map and its pairing image.
The analytic part uses the proven principal-divisor Abel identity. -/
theorem edge_collision_of_kummer_radical (fg : AddGroup.FG DivisorClass)
    (κ : DivisorClass →+ SelmerCoordinates)
    (kernel : κ.ker=doubles DivisorClass)
    (image : ∀ a, inPairingRadical (κ a))
    {v : ℚ} (hl : -25<v) (hu : v<25) (hs : SmoothEdge.SixSquares v) : v^2=576 := by
  have rank := rank_of_kummer_radical fg κ kernel image
  apply EdgeOtherJacobians.edge_collision_of_disk01 _ hl hu hs
  apply Edge01SquareDisk.disk_of_periods
  exact disk_periods_of_principal_abel rank exactAnchor43.ideal exactAnchor43.ordinary
    exactAnchor43.L₀ exactAnchor43.L₁ exactAnchor43.first_residue exactAnchor43.second_residue
    Fibre.Annular.principal_abel_exact43

#print axioms inPairingRadical_iff
#print axioms rank_of_kummer_radical
#print axioms edge_collision_of_kummer_radical

end
end MagicSquares.Witness.EdgeSieve.Edge01SelmerRank
