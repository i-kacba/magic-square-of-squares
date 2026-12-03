import Mathlib.RingTheory.PowerSeries.Derivative
import MagicSquareResearch.MixedAbelGlobalResidue
import Mathlib.Tactic

/-! Invariance of a meromorphic residue under a change of uniformizer
s = t u(t), for any formal unit u in characteristic zero. -/
namespace MagicSquareCenter.MixedAbelResidueParameter
open scoped PowerSeries LaurentSeries
open PowerSeries
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- Regular numerator after pulling back ds/s^(d+1) and removing
t^(-d-1). -/
def pulled (u : K⟦X⟧ˣ) (d : ℕ) : K⟦X⟧ :=
  (↑u⁻¹:K⟦X⟧)^(d+1)*((u:K⟦X⟧)+X*derivative K u)

private theorem pulled_eq (u : K⟦X⟧ˣ) (d : ℕ) :
    pulled u d = (↑u⁻¹:K⟦X⟧)^d+X*((↑u⁻¹:K⟦X⟧)^(d+1)*derivative K u) := by
  dsimp only [pulled]
  rw [mul_add,show (↑u⁻¹:K⟦X⟧)^(d+1)*(u:K⟦X⟧)=(↑u⁻¹:K⟦X⟧)^d by
    rw [pow_succ,mul_assoc,Units.inv_mul,mul_one]]
  ring

theorem pulled_coeff (u : K⟦X⟧ˣ) (d : ℕ) :
    (pulled u d).coeff d=if d=0 then 1 else 0 := by
  rw [pulled_eq]
  cases d with
  | zero => simp
  | succ n =>
    simp only [map_add,coeff_succ_X_mul,Nat.succ_ne_zero,if_false]
    let V : K⟦X⟧ := ↑u⁻¹
    have H : derivative K (V^(n+1)) =
        -(C ((n+1:ℕ):K))*(V^(n+1+1)*derivative K u) := by
      rw [derivative_pow,Nat.add_sub_cancel]
      dsimp only [V]
      rw [derivative_inv,map_natCast]
      ring
    have E := congrArg (coeff (R:=K) n) H
    rw [coeff_derivative,neg_mul,map_neg,coeff_C_mul] at E
    have nz : ((n+1:ℕ):K)≠0 := by exact_mod_cast Nat.succ_ne_zero n
    change (V^(n+1)).coeff (n+1)+(V^(n+1+1)*derivative K u).coeff n=0
    push_cast at E nz
    apply (mul_eq_zero.mp (show ((V^(n+1)).coeff (n+1)+(V^(n+1+1)*derivative K u).coeff n)*
      ((n:K)+1)=0 by linear_combination E)).resolve_right nz

private abbrev ps (f : K⟦X⟧) : K⸨X⸩ := MixedAbelGlobalResidue.ps f

/-- A differential with regular remainder and a finite principal part
has the same residue in t as in s. The pole orders can be arbitrary. -/
theorem finite_principal_part (u : K⟦X⟧ˣ) (reg : K⟦X⟧) (c : ℕ → K) (N : ℕ) :
    (ps reg + ∑ d ∈ Finset.range N, HahnSeries.single (-((d:ℤ)+1)) (c d)*ps (pulled u d)).coeff (-1)
      = if N=0 then 0 else c 0 := by
  have term (d : ℕ) :
      (HahnSeries.single (-((d:ℤ)+1)) (c d)*ps (pulled u d)).coeff (-1) =
      if d=0 then c d else 0 := by
    rw [HahnSeries.coeff_single_mul,show (-1:ℤ)-(-((d:ℤ)+1))=(d:ℤ) by omega,
      ps,HahnSeries.ofPowerSeries_apply_coeff,pulled_coeff]
    split_ifs <;> simp
  rw [HahnSeries.coeff_add,MixedAbelGlobalResidue.ps_coeff_neg reg (by decide : (-1:ℤ)<0),zero_add]
  change (HahnSeries.coeff.addMonoidHom (-1:ℤ)) (∑ d ∈ Finset.range N, _)=_
  rw [map_sum]
  change (∑ d ∈ Finset.range N, (HahnSeries.single (-((d:ℤ)+1)) (c d)*ps (pulled u d)).coeff (-1))=_
  simp only [term]
  cases N <;> simp

#print axioms pulled_coeff
#print axioms finite_principal_part
end
end MagicSquareCenter.MixedAbelResidueParameter
