import MagicSquareResearch.MixedHalvingConicBranch
import MagicSquareResearch.MixedHalvingRepeated
import MagicSquareResearch.MixedKummerBranchRoots

/-! Quadratic halving in the affine ideal class group. -/
namespace MagicSquareCenter.MixedHalvingConic

open Polynomial
open MixedCantorLog (Chart Valid)
open MixedCantorGeometry (classOf affine_cantor)
open MixedKummerReal (mumfordValue)
open MixedQuarticOrder (K theta)
noncomputable section

/-- The trivial quartic Kummer coordinate gives a half for any valid
quadratic chart, including a repeated rational abscissa. -/
theorem quadratic_chart_double {out : Chart} (valid : Valid out)
    (deg : out.u.natDegree=2) (sq : IsSquare (mumfordValue out.u)) :
    ∃ B : Chart, Valid B ∧ classOf out=2 • classOf B := by
  let b := out.u.coeff 1/2
  let c := b^2-out.u.coeff 0
  have leading : out.u.coeff 2=1 := by rw [←deg,coeff_natDegree,valid.1.leadingCoeff]
  have hu : out.u=u b c := by
    calc
      out.u=X^2+C (out.u.coeff 1)*X+C (out.u.coeff 0) := by
        conv_lhs => rw [out.u.as_sum_range_C_mul_X_pow,deg]
        simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,
          Nat.reduceAdd,leading,C_1,one_mul,mul_one]
        ring
      _ = u b c := by
        apply Polynomial.funext
        intro x
        simp [u,w,b,c]
        ring
  by_cases cn : c=0
  · apply MixedKummerHalving.repeated_abscissa valid (-b)
    simpa [u,w,cn] using hu
  have fit : out.u∣MixedKummerReal.curve ℚ-out.v^2 := by
    rw [curve_eq_cantor]
    exact valid.2.2.2.2
  obtain ⟨r₀,r,h₀,hθ⟩ := MixedKummerNorm.branch_roots valid.1 (by omega) fit sq
  have E₀ : r₀^2=b^2-c := by simpa [deg,hu,u,w] using h₀
  have Eθ : r^2=(theta+algebraMap ℚ K b)^2-algebraMap ℚ K c := by
    simpa [deg,hu,u,w] using hθ
  exact doubles_of_conic affine_cantor valid hu cn E₀ Eθ

#print axioms quadratic_chart_double
end
end MagicSquareCenter.MixedHalvingConic
