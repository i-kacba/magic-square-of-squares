import MagicSquareResearch.MixedAbelAnnulusProductPrepared
import MagicSquareResearch.MixedAbelAnnulusProductPolar

/-! Actual prepared functions, logarithmic differentials and finite logarithms on an annulus. -/
namespace MagicSquareCenter.MixedAbelAnnulusProduct
open MixedAbelDiskDivisor (Disk FunctionField includeSeries frac factor)
open MixedAbelBoundary
open MixedAbelPolar (splitCoefficients fieldDerivative)
open Filter Topology
open scoped PowerSeries
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "K" => ℚ_[7]
local notation "F" => FunctionField

/-- Choose the radius after preparation, so it encloses both the poles and
the inner boundary of convergence of the reversed inverse. -/
theorem small_prepared_rep (f : F) (A b N : O⟦X⟧) (hA : A=PowerSeries.C (7:O)*N)
    (hb : b.map (IsLocalRing.residue O)≠0)
    (eq : (f-1)*frac (includeSeries b)=frac (includeSeries A)) (lower : ℝ) (low : lower<1) :
    ∃ (r : Radius) (rs : r.val<1) (h : Series r) (P : Polynomial O) (G v : O⟦X⟧),
      lower<r.val ∧ Rep rs (f-1) h ∧ h.coeff=MixedAbelPrepared.quotientCoeff P.natDegree G v ∧
      gaussBound h.coeff r.val (1/2) ∧ Tendsto (fun k : ℤ => ‖h.coeff k‖*r.val^k) cofinite (𝓝 0) := by
  obtain ⟨P,u,v,ρ,hP,E,I,rp,ro,decay⟩ := MixedAbelPrepared.prepared_inverse b hb
  let G := PowerSeries.C (7:O)*(N*(↑u⁻¹:O⟦X⟧))
  have small (i : ℕ) : ‖G.coeff i‖≤(1:ℝ)/7 := by
    change ‖PowerSeries.coeff i (PowerSeries.C (7:O)*_)‖≤_
    rw [PowerSeries.coeff_C_mul,norm_mul,show ‖(7:O)‖=(1:ℝ)/7 from by simpa [one_div] using PadicInt.norm_p (p:=7)]
    exact mul_le_of_le_one_right (by norm_num) (PadicInt.norm_le_one _)
  obtain ⟨R,Rg,Rs,bound,tail⟩ := MixedAbelPrepared.quotient_circle_after P.natDegree G v rp ro small decay
    (max ρ lower) (max_lt ro low)
  have rg : ρ<R := (le_max_left ..).trans_lt Rg
  let r : Radius := ⟨R,rp.trans rg⟩
  let inv : Series r := inverseSeries P.natDegree v rp.le rg decay
  let h : Series r := disk Rs (includeSeries G)*inv
  have H : h.coeff=MixedAbelPrepared.quotientCoeff P.natDegree G v :=
    funext (prepared_coeff (r:=r) Rs P.natDegree G v rp.le rg decay)
  have U : disk (r:=r) Rs (includeSeries (P:O⟦X⟧))*inv=1 := prepared_inverse_mul Rs P v I rp.le rg decay
  let mapI := (algebraMap Disk F).comp includeSeries
  have un : mapI (u:O⟦X⟧)*mapI (↑u⁻¹:O⟦X⟧)=1 := by rw [←map_mul,Units.mul_inv,map_one]
  have Ge : mapI G=mapI A*mapI (↑u⁻¹:O⟦X⟧) := by simp only [G,hA,map_mul]; ring
  have X : (f-1)*mapI (P:O⟦X⟧)=mapI G := by
    change (f-1)*mapI b=mapI A at eq
    rw [E,map_mul] at eq
    rw [Ge,←eq]
    linear_combination -((f-1)*mapI (P:O⟦X⟧))*un
  have pn : includeSeries (P:O⟦X⟧)≠0 := by
    apply (map_ne_zero_iff _ MixedAbelDiskDivisor.includeSeries_injective).mpr
    exact mt Polynomial.coe_eq_zero_iff.mp hP.monic.ne_zero
  refine ⟨r,Rs,h,P,G,v,(le_max_right ..).trans_lt Rg,⟨includeSeries G,includeSeries (P:O⟦X⟧),pn,
    IsUnit.of_mul_eq_one _ U,X,?_⟩,H,H ▸ bound,H ▸ tail⟩
  change (disk Rs (includeSeries G)*inv)*disk Rs (includeSeries (P:O⟦X⟧))=_
  rw [mul_assoc,mul_comm inv,U,mul_one]

/-- The derivative hypothesis for finite_log_residue_limit, with the actual
polar coefficients and the polynomial logarithm in the annular ring. -/
theorem actual_finite_log {r : Radius} {rs : r.val<1} {f : F} {h : Series r}
    (H : Rep rs (f-1) h) (w : Disk) (m : ℤ) (q : O) (small : ‖(q:K)‖<r.val)
    (polar : fieldDerivative f/f=frac w+((m:F)/frac (factor q)-(m:F)/frac (factor 0)))
    (j n : ℕ) :
    -((n+1:ℕ):K)*(finiteLog h j).coeff (-((n:ℤ)+1)) =
      splitCoefficients w m (q:K) (-((n:ℤ)+2)) -
      iterated (-h).coeff (splitCoefficients w m (q:K)) j (-((n:ℤ)+2)) := by
  have B := split_rep (rs:=rs) w m q small
  rw [←polar] at B
  simpa only [split_coeff] using finiteLog_negative h _ (log_relation H B) j n

#print axioms small_prepared_rep
#print axioms actual_finite_log
end
end MagicSquareCenter.MixedAbelAnnulusProduct
