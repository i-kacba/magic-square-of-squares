import MagicSquareResearch.MixedCantorLogArithmetic

/-! The two endpoints modulo 49 and the induced direction modulo 7. -/
namespace MagicSquareCenter.MixedCantorLog

/-- A rational coefficient is 7-integral and has the specified residue modulo 49. -/
def CoefficientResidue (q : ℚ) (a : ZMod 49) : Prop :=
  Nat.Coprime 7 q.den ∧ (q.num : ZMod 49) = a * (q.den : ZMod 49)

theorem seed_coefficients :
    CoefficientResidue 1 1 ∧ CoefficientResidue (-6) 43 ∧
    CoefficientResidue (-2) 47 ∧ CoefficientResidue 22 22 := by
  unfold CoefficientResidue
  decide +kernel

theorem eleven_coefficients :
    CoefficientResidue elevenConstant 15 ∧ CoefficientResidue elevenLinear 36 ∧
    CoefficientResidue elevenValueConstant 12 ∧ CoefficientResidue elevenValueLinear 36 := by
  unfold CoefficientResidue
  decide +kernel

def model {R : Type*} [CommRing R] (x : R) : R :=
  x*(x^4-16*x^3+126*x^2+80*x+1)

def modelDerivative {R : Type*} [CommRing R] (x : R) : R :=
  5*x^4-64*x^3+378*x^2+160*x+1

def u0 (x : ZMod 49) : ZMod 49 := x^2+43*x+1
def u11 (x : ZMod 49) : ZMod 49 := x^2+36*x+15
def v0 (x : ZMod 49) : ZMod 49 := 22*x+47
def v11 (x : ZMod 49) : ZMod 49 := 36*x+12

private theorem residue_table :
    u0 32 = 0 ∧ u0 23 = 0 ∧ u11 39 = 0 ∧ u11 23 = 0 ∧
    v0 32 = 16 ∧ v0 23 = 14 ∧ v11 39 = 44 ∧ v11 23 = 7 := by
  unfold u0 u11 v0 v11
  decide +kernel

theorem endpoint_roots :
    u0 32 = 0 ∧ u0 23 = 0 ∧ u11 39 = 0 ∧ u11 23 = 0 :=
  ⟨residue_table.1, residue_table.2.1, residue_table.2.2.1, residue_table.2.2.2.1⟩

theorem endpoint_values :
    v0 32 = 16 ∧ v0 23 = 14 ∧ v11 39 = 44 ∧ v11 23 = 7 :=
  residue_table.2.2.2.2

theorem endpoint_equations :
    (16 : ZMod 49)^2 = model 32 ∧ (14 : ZMod 49)^2 = model 23 ∧
    (44 : ZMod 49)^2 = model 39 ∧ (7 : ZMod 49)^2 = model 23 := by
  unfold model
  decide +kernel

/-- Each of the two simple roots has a unique lift modulo 49. -/
theorem root_residues (x : ZMod 49) :
    (u0 x = 0 → (ZMod.cast x : ZMod 7) = 4 → x = 32) ∧
    (u0 x = 0 → (ZMod.cast x : ZMod 7) = 2 → x = 23) ∧
    (u11 x = 0 → (ZMod.cast x : ZMod 7) = 4 → x = 39) ∧
    (u11 x = 0 → (ZMod.cast x : ZMod 7) = 2 → x = 23) := by
  have H : ∀ a : Fin 49,
      (u0 (a.val : ZMod 49) = 0 → (ZMod.cast (a.val : ZMod 49) : ZMod 7) = 4 →
        (a.val : ZMod 49) = 32) ∧
      (u0 (a.val : ZMod 49) = 0 → (ZMod.cast (a.val : ZMod 49) : ZMod 7) = 2 →
        (a.val : ZMod 49) = 23) ∧
      (u11 (a.val : ZMod 49) = 0 → (ZMod.cast (a.val : ZMod 49) : ZMod 7) = 4 →
        (a.val : ZMod 49) = 39) ∧
      (u11 (a.val : ZMod 49) = 0 → (ZMod.cast (a.val : ZMod 49) : ZMod 7) = 2 →
        (a.val : ZMod 49) = 23) := by
    unfold u0 u11
    decide +kernel
  simpa only [ZMod.natCast_zmod_val] using H ⟨x.val, ZMod.val_lt x⟩

/-- The selected parameters are x at (4,2) and y at (2,0). -/
theorem ordinary_and_branch :
    (2 * 2 : ZMod 7) = 4 ∧ modelDerivative (2 : ZMod 7) = 1 := by
  unfold modelDerivative
  decide +kernel

theorem first_changes :
    (39 - 32 : ZMod 49) = 7 * 1 ∧ (7 - 14 : ZMod 49) = 7 * (-1) := by
  decide +kernel

/-- First-order contribution in the basis dx/(2y), x dx/(2y). -/
def directionTen : ZMod 7 × ZMod 7 :=
  let ordinary := (1 : ZMod 7)*((2:ZMod 7)*2)⁻¹
  let branch := (-1 : ZMod 7)*(modelDerivative (2 : ZMod 7))⁻¹
  (ordinary+branch, 4*ordinary+2*branch)

theorem direction_ten : directionTen = (1,6) := by
  unfold directionTen modelDerivative
  decide +kernel

theorem four_times_direction_ten : (4 : ℕ) • directionTen = (4,3) := by
  rw [direction_ten]
  decide +kernel

#print axioms seed_coefficients
#print axioms eleven_coefficients
#print axioms root_residues
#print axioms endpoint_equations
#print axioms direction_ten
#print axioms four_times_direction_ten

end MagicSquareCenter.MixedCantorLog

