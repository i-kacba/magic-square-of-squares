import MagicSquareResearch.Edge01AbelAnchorChart

/-! Rational coefficients integral at 43 and exact lifting of modular inverses. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel.Cantor

open Edge01Abel
noncomputable section

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local notation "O" => ℤ_[43]
local notation "K" => ℚ_[43]

def rationalOrder : Subring ℚ := (PadicInt.subring 43).comap (Rat.castHom K)
abbrev R := rationalOrder

abbrev rational : R →+* ℚ := rationalOrder.subtype

def integral : R →+* O where
  toFun x := ⟨((x:ℚ):K),x.property⟩
  map_zero' := by apply Subtype.ext; simp
  map_one' := by apply Subtype.ext; simp
  map_add' x y := by
    apply Subtype.ext
    change ((↑x + ↑y:ℚ):K)=((x:ℚ):K)+((y:ℚ):K)
    exact Rat.cast_add _ _
  map_mul' x y := by
    apply Subtype.ext
    change ((↑x * ↑y:ℚ):K)=((x:ℚ):K)*((y:ℚ):K)
    exact Rat.cast_mul _ _

abbrev reduction : R →+* ZMod (43^2) := residue1849.comp integral

@[simp] theorem integral_exact (x : R) : (integral x:K)=((x:ℚ):K) := rfl

/-- A specified modular inverse uniquely determines the reduction of the
actual rational reciprocal. Both numerator and denominator stay in R. -/
theorem lift_inverse {x : R} {b : ZMod (43^2)} (h : reduction x*b=1) :
    ∃ y : R, x*y=1 ∧ reduction y=b := by
  let r : ZMod (43^2) →+* ZMod 43 := ZMod.castHom (by decide : 43 ∣ 43^2) (ZMod 43)
  have D := congrArg r h
  have E : r (reduction x)*r b=1 := by simpa only [map_mul,map_one] using D
  have nz : reduce43 (integral x) ≠ 0 := by
    have H : r (reduction x)=reduce43 (integral x) := residue_compatible _
    exact H ▸ (fun z => by rw [z,zero_mul] at E; exact zero_ne_one E)
  have norm1 : ‖((x:ℚ):K)‖=1 :=
    PadicInt.isUnit_iff.mp (unit_of_residue nz)
  let y : R := ⟨(x:ℚ)⁻¹,by
    change ‖(((x:ℚ)⁻¹:ℚ):K)‖≤1
    rw [Rat.cast_inv,norm_inv,norm1,inv_one]⟩
  have qn : (x:ℚ)≠0 := by
    intro z
    rw [z,Rat.cast_zero,norm_zero] at norm1
    exact zero_ne_one norm1
  have xy : x*y=1 := Subtype.ext (mul_inv_cancel₀ qn)
  have m : reduction x*reduction y=1 := by
    simpa only [map_mul,map_one] using congrArg reduction xy
  refine ⟨y,xy,?_⟩
  calc
    reduction y = reduction y*(reduction x*b) := by rw [h,mul_one]
    _ = (reduction x*reduction y)*b := by ring
    _ = b := by rw [m,one_mul]

#print axioms lift_inverse

end
end MagicSquares.Witness.EdgeSieve.Edge01Abel.Cantor

