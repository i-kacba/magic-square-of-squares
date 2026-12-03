import MagicSquareResearch.MixedAbelPolar
import MagicSquareResearch.MixedAbelBoundary

/-! Each finite logarithm has one possible pole on a disk with opposite
multiplicities. Clearing it preserves a bounded analytic numerator. -/
namespace MagicSquareCenter.MixedAbelPolar
open MixedAbelDiskDivisor MixedAbelBoundary
open Polynomial hiding factor
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "F" => FunctionField
local instance : Algebra ℚ F := ((algebraMap Disk F).comp rationalScalar).toAlgebra

private theorem factor_nonzero (q : O) : frac (factor q)≠0 := by
  simpa only [frac,map_zero] using (IsFractionRing.injective Disk F).ne (factor_ne_zero q)

private theorem fraction_scalar (r : ℚ) : frac (rationalScalar r)=algebraMap ℚ F r :=
  rfl

/-- Polynomial truncation of the rational logarithm of 1+v/z^e.
The numerator belongs to the same ring as v and z. -/
private theorem log_numerator (v z : Disk) (hz : frac z≠0) (e N : ℕ) :
    ∃ b : Disk, aeval (frac v/(frac z)^e) (logPartial N)=frac b/(frac z)^(e*N) := by
  induction N with
  | zero =>
    exact ⟨0,by simp [logPartial,frac]⟩
  | succ N ih =>
    obtain ⟨b,hb⟩ := ih
    let r : ℚ := (-1:ℚ)^N/((N+1:ℕ):ℚ)
    refine ⟨b*z^e+rationalScalar r*v^(N+1),?_⟩
    rw [logPartial,map_add,map_mul,aeval_C,aeval_X_pow,hb]
    change frac b/frac z^(e*N)+(algebraMap ℚ F r)*(frac v/frac z^e)^(N+1)=_
    simp only [frac,map_add,map_mul,map_pow,fraction_scalar,div_pow,←pow_mul]
    try rw [show (algebraMap Disk F) (rationalScalar r)=algebraMap ℚ F r from fraction_scalar r]
    rw [Nat.mul_succ,pow_add]
    field_simp [hz]
    ring

private theorem one_pole (u : Diskˣ) (q : O) (m : ℤ) :
    ∃ (a : O) (v : Disk), (a=0 ∨ a=q) ∧
      frac (u:Disk)*((frac (factor q))^m/(frac (factor 0))^m)-1=
        frac v/(frac (factor a))^m.natAbs := by
  cases m with
  | ofNat k =>
    refine ⟨0,(u:Disk)*(factor q)^k-(factor 0)^k,Or.inl rfl,?_⟩
    change frac (u:Disk)*((frac (factor q))^(k:ℤ)/(frac (factor 0))^(k:ℤ))-1= _ / (frac (factor 0))^k
    simp only [zpow_natCast,frac,map_sub,map_mul,map_pow]
    field_simp [factor_nonzero 0]
  | negSucc k =>
    refine ⟨q,(u:Disk)*(factor 0)^(k+1)-(factor q)^(k+1),Or.inr rfl,?_⟩
    simp only [Int.natAbs_negSucc,zpow_negSucc,div_inv_eq_mul,frac,map_sub,map_mul,map_pow]
    field_simp [factor_nonzero q, factor_nonzero 0]

/-- For every truncation, multiplying the regular form into the numerator
leaves a pole at one of the two known points, of order at most |m|N.
One extra denominator factor puts even the regular case in the same chart. -/
theorem finite_log_one_pole (u : Diskˣ) (q : O) (m : ℤ) (f : F)
    (fac : f=frac (u:Disk)*((frac (factor q))^m/(frac (factor 0))^m)) :
    ∃ a : O, (a=0 ∨ a=q) ∧ ∀ (N : ℕ) (W : Disk), ∃ b : Disk,
      aeval (f-1) (logPartial N)*frac W=frac b/(frac (factor a))^(m.natAbs*N+1) := by
  obtain ⟨a,v,ha,hv⟩ := one_pole u q m
  refine ⟨a,ha,?_⟩
  intro N W
  obtain ⟨b,hb⟩ := log_numerator v (factor a) (factor_nonzero a) m.natAbs N
  refine ⟨b*W*factor a,?_⟩
  rw [fac,hv,hb,pow_succ]
  simp only [frac,map_mul]
  field_simp [factor_nonzero a]

#print axioms finite_log_one_pole
end
end MagicSquareCenter.MixedAbelPolar
