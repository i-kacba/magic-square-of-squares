import MagicSquareResearch.Edge01AbelDiskLog
import MagicSquareResearch.MixedAbelBoundary

/-! Exact derivative of the finite rational logarithm in the 43-adic disk field. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel

open MagicSquareCenter.MixedAbelBoundary (logPartial differential_logPartial)
open scoped PowerSeries nonZeroDivisors
noncomputable section

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local notation "O" => ℤ_[43]
local notation "K" => ℚ_[43]
local notation "F" => DiskField43

local instance : Algebra ℚ F := (diskFrac43.comp rationalScalar43).toAlgebra

private theorem diskDerivative_scalar (s : K) : diskDerivative43 (diskScalar43 s)=0 := by
  obtain ⟨⟨a,b⟩,E⟩ := IsLocalization.surj (nonZeroDivisors O) s
  change s*(b.val:K)=(a:K) at E
  have H := congrArg diskScalar43 E
  simp only [map_mul,diskScalar43_integral] at H
  have J := congrArg diskDerivative43 H
  simp only [diskDerivative43.leibniz,diskDerivative43_series,PowerSeries.derivative_C,
    map_zero,smul_eq_mul,mul_zero,zero_add] at J
  have nz : includeSeries43 (PowerSeries.C b.val)≠0 := by
    apply (map_ne_zero_iff includeSeries43 includeSeries43_injective).mpr
    exact (map_ne_zero_iff PowerSeries.C PowerSeries.C_injective).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp b.property)
  exact (mul_eq_zero.mp J).resolve_left nz

private theorem fieldDerivative_rational (c : ℚ) :
    fieldDerivative43 (diskFrac43 (rationalScalar43 c))=0 := by
  rw [fieldDerivative43_disk]
  change diskFrac43 (diskDerivative43 (diskScalar43 (c:K)))=0
  rw [diskDerivative_scalar,map_zero]

private def rationalDerivative : Derivation ℚ F F where
  toLinearMap :=
    { toFun := fieldDerivative43
      map_add' := fieldDerivative43.map_add
      map_smul' := fun c a => by
        change fieldDerivative43 (diskFrac43 (rationalScalar43 c)*a)=
          diskFrac43 (rationalScalar43 c)*fieldDerivative43 a
        simp only [fieldDerivative43.leibniz,fieldDerivative_rational,
          smul_eq_mul,mul_zero,add_zero] }
  map_one_eq_zero' := fieldDerivative43.map_one_eq_zero
  leibniz' := fieldDerivative43.leibniz

theorem finite_log_derivative43 (g : F) (n : ℕ) :
    g*fieldDerivative43 (Polynomial.aeval (g-1) (logPartial n)) =
      (1-(-(g-1))^n)*fieldDerivative43 g :=
  differential_logPartial rationalDerivative g n

#print axioms finite_log_derivative43

/-- Dividing the actual function by the common constant does not affect its polar differential. -/
theorem logDerivative43_div_scalar (g : F) (c : Kˣ) :
    logDerivative43 (g/diskFrac43 (diskScalar43 (c:K)))=logDerivative43 g := by
  let s := diskFrac43 (diskScalar43 (c:K))
  have sn : s≠0 := ((c.isUnit.map diskScalar43).map diskFrac43).ne_zero
  have ds : fieldDerivative43 s=0 := by
    change fieldDerivative43 (diskFrac43 (diskScalar43 (c:K)))=0
    rw [fieldDerivative43_disk,diskDerivative_scalar,map_zero]
  change fieldDerivative43 (g/s)/(g/s)=fieldDerivative43 g/g
  rw [fieldDerivative43.leibniz_div_const _ _ ds,smul_eq_mul]
  by_cases gn : g=0
  · simp [gn]
  · field_simp [sn,gn]

#print axioms logDerivative43_div_scalar

end
end MagicSquares.Witness.EdgeSieve.Edge01Abel
