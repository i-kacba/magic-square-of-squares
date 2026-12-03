import MagicSquareResearch.MixedAbelActualExpansions
import MagicSquareResearch.MixedAbelDiskDivisorComplete

/-! The three actual finite logarithms for the principal Abel relation. -/
namespace MagicSquareCenter.MixedAbelActualExpansions

open MixedAbelDiskDivisor MixedAbelIdenticalFraction MixedAbelSpecialization
open MixedAbelRelation MixedAbelKernel
open MixedCantorLog (LocalPair seed eleven)
open MixedCantorGeometry (Affine)
open MixedChabautyDisk (affine_parameter infinity_parameter)
open scoped PowerSeries
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "K" => ℚ_[7]
local notation "F" => FunctionField
local notation "T" => (PowerSeries.X : Series)

abbrev OrdinaryForm (P : LocalPair seed 32 16 23 14) (a b : O) : Series :=
  combination a b (ordForm (seriesAt (seedCenter P)) 0) (ordForm (seriesAt (seedCenter P)) 1)

abbrev RamifiedForm (P : LocalPair seed 32 16 23 14) (a b : O) : Series :=
  combination a b (branchForm (seriesAt (seedCenter P)) 0) (branchForm (seriesAt (seedCenter P)) 1)

def anchorFunction (P : LocalPair seed 32 16 23 14) (ordinary : Bool) :
    FractionRing Affine →+* F :=
  restrictFunction (anchorChart P ordinary) (anchor_has_parameter P ordinary)

def targetFunction {a b : O} {t W : Series} (z : Bool) (form : differential z a b t W) :
    FractionRing Affine →+* F := by
  cases z with
  | false => exact infinityFunction ⟨t, form.1, by simpa using form.2.1⟩
  | true =>
    have eq : Polynomial.aeval t (MixedChabautyDisk.zeroPolynomial O) = T^2 := by
      simpa using form.2.1
    exact restrictFunction (zeroChart t eq) (zero_param t eq)

private abbrev scalarUnit (s : Kˣ) (c : Oˣ) : Kˣ :=
  s * Units.map (PadicInt.Coe.ringHom : O →+* K).toMonoidHom c

private theorem reverse_anchor_factorization (q : O) (n : ℤ) :
    frac (factor 0) ^ n / frac (factor q) ^ n =
      frac (factor q) ^ (-n) / frac (factor 0) ^ (-n) := by
  rw [zpow_neg, zpow_neg, div_inv_eq_mul, div_eq_mul_inv, mul_comm]

/-- Restrict one principal multiple to its three disks. All finite logs
use one scalar chosen before restricting the function. -/
theorem actual_expansions
    (P : LocalPair seed 32 16 23 14) (Q : LocalPair eleven 39 44 23 7)
    (z : Bool) (a b : O) (t W : Series) (form : differential z a b t W)
    (x y : ℚ) (h : y^2 = x * MixedPairHalf.D x) (hx : inDisk z x)
    (m n : ℤ) (f : (FractionRing Affine)ˣ)
    (rel : anchor^n * toPrincipalIdeal Affine (FractionRing Affine) f = (diskDivisor h z)^m) :
    ∃ c : Kˣ,
      Nonempty (ActualExpansion (normalize c (targetFunction z form f)) W m (parameter z x y)) ∧
      Nonempty (ActualExpansion (normalize c (anchorFunction P true f)) (OrdinaryForm P a b)
        (-n) (ordParameter P Q)) ∧
      Nonempty (ActualExpansion (normalize c (anchorFunction P false f)) (RamifiedForm P a b)
        (-n) (ramParameter P Q)) := by
  have loc : if z then 7 ∣ x.num.natAbs else 7 ∣ x.den := by cases z <;> exact hx
  obtain ⟨s, A, B, D, c, repr, _, _, zero, infinity, anchors⟩ :=
    specialize_abel_for_disk_charts h z loc m n f rel
  let scale := scalarUnit s c
  have buildAnchor (ordinary : Bool) (V : Series) :
      Nonempty (ActualExpansion (normalize scale (anchorFunction P ordinary f)) V (-n)
        ((anchorParameter P Q ordinary : O) : K)) := by
    let S := anchorChart P ordinary
    have I : PreparedAt c (evaluateCoordinates (finite_equation S) A)
        (evaluateCoordinates (finite_equation S) B) (evaluateCoordinates (finite_equation S) D) := by
      cases ordinary
      · exact (anchors (seriesAt (seedCenter P))).2
      · exact (anchors (seriesAt (seedCenter P))).1
    have p := anchor_prepared_fraction P ordinary repr (anchors (seriesAt (seedCenter P)))
    obtain ⟨u, fac⟩ := anchor_relation P Q ordinary h z hx m n f rel
    rw [reverse_anchor_factorization] at fac
    obtain ⟨v, fac'⟩ := normalize_factorization scale (anchorFunction P ordinary f)
      u (anchorParameter P Q ordinary) (-n) fac
    have small : ‖((anchorParameter P Q ordinary : O) : K)‖ < 1 := by
      apply lt_of_le_of_lt _ (show (1 : ℝ) / 7 < 1 by norm_num)
      cases ordinary
      · exact (parameter_bounds P Q).2
      · exact (parameter_bounds P Q).1
    exact of_prepared p I.1 I.2 _ rfl small v fac'
  refine ⟨scale, ?_, buildAnchor true _, buildAnchor false _⟩
  cases z with
  | true =>
    have eq : Polynomial.aeval t (MixedChabautyDisk.zeroPolynomial O) = T^2 := by
      simpa using form.2.1
    have I := zero eq
    have p := zero_prepared_fraction t eq repr I
    obtain ⟨q, u, rq, _, fac⟩ := zero_relation P Q h hx t form.1 eq m n f rel
    obtain ⟨v, fac'⟩ := normalize_factorization scale (targetFunction true form f) u q m fac
    have small := (affine_parameter h hx).1.trans_lt (show (1 : ℝ) / 7 < 1 by norm_num)
    exact of_prepared p I.1 I.2 q rq small v fac'
  | false =>
    let S : InfinityChart := ⟨t, form.1, by simpa using form.2.1⟩
    let N := max (max A.re.natDegree A.im.natDegree) (max B.re.natDegree B.im.natDegree)
    have Ar : A.re.natDegree ≤ N + 3 :=
      (le_max_left ..).trans ((le_max_left ..).trans (Nat.le_add_right ..))
    have Ai : A.im.natDegree ≤ N := (le_max_right ..).trans (le_max_left ..)
    have Br : B.re.natDegree ≤ N + 3 :=
      (le_max_left ..).trans ((le_max_right ..).trans (Nat.le_add_right ..))
    have Bi : B.im.natDegree ≤ N := (le_max_right ..).trans (le_max_right ..)
    have I := infinity S.equation N
    have p := infinity_prepared_fraction S N Ar Ai Br Bi repr I
    rw [reciprocalFunction_unique S (infinityFunction S) (infinityFunction_apply S)] at p
    obtain ⟨q, u, rq, _, _, fac⟩ := infinity_relation S P Q h hx m n f rel
    obtain ⟨v, fac'⟩ := normalize_factorization scale (targetFunction false form f) u q m fac
    have small := (infinity_parameter h hx).1.trans_lt (show (1 : ℝ) / 7 < 1 by norm_num)
    exact of_prepared p I.1 I.2 q rq small v fac'

#print axioms actual_expansions

end
end MagicSquareCenter.MixedAbelActualExpansions
