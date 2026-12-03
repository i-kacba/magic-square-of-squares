import MagicSquareResearch.MixedAbelPolar
import MagicSquareResearch.MixedAbelLaurent

/-! Outer Laurent coefficients of the logarithmic derivative on a disk.
The regular unit term has bounded coefficients in nonnegative degrees. -/
namespace MagicSquareCenter.MixedAbelPolar
open MixedAbelDiskDivisor MixedAbelBoundary
open scoped PowerSeries
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "K" => ℚ_[7]
local notation "F" => FunctionField

def regularSeries : Disk →+* K⟦X⟧ :=
  IsLocalization.Away.lift uniformizer (g:=PowerSeries.map PadicInt.Coe.ringHom)
    (by rw [uniformizer,PowerSeries.map_C]; apply IsUnit.map PowerSeries.C; rw [map_ofNat]; norm_num)

theorem regularSeries_apply (w : Series) :
    regularSeries (includeSeries w)=w.map PadicInt.Coe.ringHom :=
  IsLocalization.Away.lift_eq _ _ _

theorem regular_bounded (w : Disk) : ∃ B : ℝ, 0≤B ∧ ∀ n, ‖(regularSeries w).coeff n‖≤B := by
  obtain ⟨e,g,hg⟩ := IsLocalization.Away.surj uniformizer w
  have E := congrArg regularSeries hg
  change regularSeries (w*(includeSeries uniformizer)^e)=regularSeries (includeSeries g) at E
  simp only [map_mul,map_pow,regularSeries_apply,MixedAbelDiskDivisor.uniformizer,
    map_ofNat] at E
  rw [show (7:K⟦X⟧)=PowerSeries.C (7:K) from (map_ofNat PowerSeries.C 7).symm, ←map_pow] at E
  let c : K := (7:K)^e
  have cp : 0<‖c‖ := norm_pos_iff.mpr (pow_ne_zero _ (by norm_num))
  refine ⟨1/‖c‖,by positivity,?_⟩
  intro n
  apply (le_div_iff₀ cp).mpr
  have C := congrArg (PowerSeries.coeff (R:=K) n) E
  rw [PowerSeries.coeff_mul_C,PowerSeries.coeff_map] at C
  have N := congrArg norm C
  rw [norm_mul] at N
  exact N.trans_le (g.coeff n).property

/-- Coefficients of 1/(z-q) in the exterior coordinate 1/z. -/
def simplePole (q : K) : LaurentCoefficients
  | .ofNat _ => 0
  | .negSucc n => q^n

theorem simplePole_inverse (q : K) (i : ℤ) :
    simplePole q (i-1)-q*simplePole q i=if i=0 then 1 else 0 := by
  cases i with
  | ofNat n =>
    cases n with
    | zero => change q^0-q*0=1; simp
    | succ n =>
      change simplePole q ((n+1:ℕ)-1:ℤ)-q*0=(if ((n+1:ℕ):ℤ)=0 then 1 else 0)
      rw [Nat.cast_add_one,add_sub_cancel_right,if_neg (by omega)]
      simp [simplePole]
  | negSucc n =>
    change q^(n+1)-q*q^n=0
    rw [pow_succ',sub_self]

def splitCoefficients (w : Disk) (m : ℤ) (q : K) : LaurentCoefficients
  | .ofNat n => (regularSeries w).coeff n
  | .negSucc n => (m:K)*(q^n-(0:K)^n)

theorem split_polar (w : Disk) (m : ℤ) (q : K) (n : ℕ) :
    splitCoefficients w m q (-((n:ℤ)+2))=MixedAbelResidue.moment [(m,q),(-m,0)] (n+1) := by
  change (m:K)*(q^(n+1)-(0:K)^(n+1))=_
  simp [MixedAbelResidue.moment]

theorem split_bounded (w : Disk) (m : ℤ) (q : K) {R : ℝ} (rp : 0<R) (rs : R<1)
    (small : ‖q‖≤R) : ∃ B : ℝ, 0≤B ∧ gaussBound (splitCoefficients w m q) R B := by
  obtain ⟨C,c0,bc⟩ := regular_bounded w
  let B := max C R⁻¹
  have b0 : 0≤B := c0.trans (le_max_left ..)
  refine ⟨B,b0,?_⟩
  intro i
  cases i with
  | ofNat n =>
    change ‖(regularSeries w).coeff n‖≤B*R^(-(n:ℤ))
    rw [zpow_neg,zpow_natCast]
    exact (bc n).trans ((le_max_left ..).trans (le_mul_of_one_le_right b0
      ((one_le_inv₀ (pow_pos rp n)).mpr (pow_le_one₀ rp.le rs.le))))
  | negSucc n =>
    change ‖(m:K)*(q^n-(0:K)^n)‖≤B*R^((n+1:ℕ):ℤ)
    rw [zpow_natCast]
    cases n with
    | zero => simpa only [pow_zero,sub_self,mul_zero,norm_zero,zero_add,pow_one] using mul_nonneg b0 rp.le
    | succ n =>
      rw [zero_pow (Nat.succ_ne_zero _),sub_zero,norm_mul,norm_pow]
      calc
        ‖(m:K)‖*‖q‖^(n+1) ≤ R^(n+1) := by
          exact (mul_le_mul (Padic.norm_int_le_one m)
            (pow_le_pow_left₀ (norm_nonneg _) small _) (by positivity) zero_le_one).trans_eq (one_mul _)
        _ = R⁻¹*R^(n+1+1) := by rw [pow_succ R (n+1),mul_left_comm,inv_mul_cancel₀ rp.ne',mul_one]
        _ ≤ B*R^(n+1+1) := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

/-- The given factorization of the function supplies the actual regular
term of df/f and the bounded expansion of its two opposite simple poles. -/
theorem logarithmic_polar_data (f : F) (u : Diskˣ) (q : O) (m : ℤ)
    (fac : f=frac (u:Disk)*((frac (factor q))^m/(frac (factor 0))^m))
    {R : ℝ} (rp : 0<R) (rs : R<1) (small : ‖(q:K)‖≤R) :
    ∃ (w : Disk) (B : ℝ), fieldDerivative f/f=frac w+
      ((m:F)/frac (factor q)-(m:F)/frac (factor 0)) ∧ 0≤B ∧
      gaussBound (splitCoefficients w m q) R B ∧ ∀ n : ℕ,
      splitCoefficients w m q (-((n:ℤ)+2))=MixedAbelResidue.moment [(m,(q:K)),(-m,0)] (n+1) := by
  let w := diskDerivative (u:Disk)*(↑u⁻¹:Disk)
  obtain ⟨B,b0,hB⟩ := split_bounded w m (q:K) rp rs small
  exact ⟨w,B,logarithmic_derivative_of_factorization f u q m fac,b0,hB,split_polar w m _⟩

#print axioms simplePole_inverse
#print axioms logarithmic_polar_data
end
end MagicSquareCenter.MixedAbelPolar
