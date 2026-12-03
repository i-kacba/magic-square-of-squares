import MagicSquareResearch.LocalSlope
import Mathlib.NumberTheory.Padics.Hensel

/-! Exact dyadic roots used by the local Mumford representatives on y²=xD(x). -/
namespace MagicSquareCenter.MixedDyadicDivisors
open Polynomial
noncomputable section

abbrev O := ℤ_[2]
abbrev Q := ℚ_[2]
abbrev red := PadicInt.toZMod (p:=2)

theorem lift_one (F : Polynomial O) (zero : red (F.eval 1)=0) (unit : red (F.derivative.eval 1)≠0) :
    ∃ t : O, F.eval t=0 ∧ red t=1 := by
  have vanish (x : O) : red x=0 ↔ ‖x‖<1 := by
    rw [←RingHom.mem_ker,PadicInt.ker_toZMod,IsLocalRing.mem_maximalIdeal,PadicInt.mem_nonunits]
  have V : ‖F.derivative.eval 1‖=1 := le_antisymm (PadicInt.norm_le_one _) (not_lt.mp (fun h => unit ((vanish _).mpr h)))
  have small : ‖F.aeval (1:O)‖<‖F.derivative.aeval (1:O)‖^2 := by
    change ‖F.eval 1‖ < ‖F.derivative.eval 1‖^2
    simpa only [V,one_pow] using (vanish _).mp zero
  obtain ⟨t,Z,T,_,_⟩ := hensels_lemma small
  have D : ‖t-1‖<1 := by simpa [V] using T
  have eq := (vanish _).mpr D
  exact ⟨t,by simpa using Z,by simpa only [map_sub,map_one,sub_eq_zero] using eq⟩

theorem square_one_eight (z : O) : ∃ t : O, t^2=1+8*z := by
  obtain ⟨t,T⟩ := (padic_square_near_one 2 z).exists_sq
  exact ⟨t,by linear_combination -T⟩

/-- k is lifted from 751456 with a correction of valuation precisely 21.
The derivative 2*751456 has valuation six. The unit test for Tr+2k
already stabilizes modulo eight after division by 256. -/
theorem norm_witness : ∃ k s : O, k^2= -236297216 ∧ s^2=16921152+2*k ∧ s≠0 ∧
    ∃ t : O, k=751456+2097152*t ∧ red t=1 := by
  let F : Polynomial O := 32768*X^2+23483*X+4209
  obtain ⟨t,H,T⟩ := lift_one F (by norm_num [F,map_ofNat]; decide) (by norm_num [F,derivative_mul,derivative_pow,map_ofNat]; decide)
  have E : 32768*t^2+23483*t+4209=0 := by simpa [F] using H
  obtain ⟨z,Z⟩ := square_one_eight (8996+2048*t)
  have zu : red z^2=1 := by
    have H₈ : red 8 = 0 := by rw [map_ofNat]; decide
    simpa only [map_pow,map_one,map_add,map_mul,H₈,zero_mul,add_zero] using congrArg red Z
  have nz : z≠0 := by rintro rfl; norm_num at zu
  refine ⟨751456+2097152*t,16*z,?_,?_,mul_ne_zero (by norm_num) nz,t,rfl,T⟩
  · linear_combination 134217728*E
  · linear_combination 256*Z

/-- The nonzero ordinate above -124 is twice a dyadic unit. -/
theorem rational_abscissa : ∃ y : Q, y^2= -33337997308 ∧ y≠0 := by
  obtain ⟨z,Z⟩ := square_one_eight (-1041812416)
  have E : (PadicInt.Coe.ringHom (p:=2) (2*z))^2= -33337997308 := by
    have P := congrArg (PadicInt.Coe.ringHom (p:=2)) (show (2*z)^2= -33337997308 by linear_combination 4*Z)
    simpa only [map_neg,map_ofNat,map_pow] using P
  exact ⟨_,E,fun h => by rw [h] at E; norm_num at E⟩

#print axioms norm_witness
#print axioms rational_abscissa
end
end MagicSquareCenter.MixedDyadicDivisors
