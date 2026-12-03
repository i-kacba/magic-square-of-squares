import MagicSquareResearch.MixedAbelRelation
import MagicSquareResearch.MixedKummerPicardDescent

/-! A Chabauty criterion involving just principal divisors and the periods
of eleven minus seed on its two residue disks. -/
namespace MagicSquareCenter.MixedAbelRelation
open MixedCantorLog MixedCantorGeometry MixedDescentImage MixedChabautyDisk
open scoped PowerSeries
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "Z₇" => ℤ_[7]
local notation "Q₇" => ℚ_[7]

def inDisk : Bool → ℚ → Prop
  | true, x => 7∣x.num.natAbs
  | false, x => 7∣x.den

def parameter : Bool → ℚ → ℚ → Q₇
  | true, _, w => (w:Q₇)
  | false, x, w => (w:Q₇)/(x:Q₇)^3

/-- In the reciprocal coordinate the two regular differentials exchange
roles and both acquire a minus sign. -/
def differential (atZero : Bool) (a b : Z₇) (t W : Z₇⟦X⟧) : Prop :=
  t.constantCoeff=0 ∧
  Polynomial.aeval t (if atZero then zeroPolynomial Z₇ else infinityPolynomial Z₇)=PowerSeries.X^2 ∧
  W*(2*PowerSeries.X)=
    (PowerSeries.C (if atZero then a else -b)+PowerSeries.C (if atZero then b else -a)*t)*
      PowerSeries.derivative Z₇ t

/-- For either disk the powers of just two explicitly specified fractional
ideals suffice. The anchor vector consists of the two periods divided by seven. -/
theorem disk_uniqueness_of_principal_periods [Module.Finite ℤ AffinePicard]
    (v : Z₇×Z₇)
    (u₁ : IsUnit v.1) (u₂ : IsUnit v.2)
    (periods : ∀ (z : Bool) (a b : Z₇) (t W : Z₇⟦X⟧), differential z a b t W →
      ∀ (x w : ℚ) (h : w^2=x*MixedPairHalf.D x), inDisk z x →
      ∀ (m n : ℤ) (f : (FractionRing Affine)ˣ),
      anchor^n*toPrincipalIdeal Affine (FractionRing Affine) f=(diskDivisor h z)^m →
      (m:Q₇)*primitive (coefficients W) (parameter z x w)=
        (n:Q₇)*7*((a*v.1+b*v.2 : Z₇) : Q₇)) : MixedGenusTwo.DiskUniqueness := by
  let a := v.2
  let b := -v.1
  have zero : a*v.1+b*v.2=0 := by dsimp [a,b]; ring
  have van (z : Bool) (t W : Z₇⟦X⟧) (d : differential z a b t W)
      (x w : ℚ) (h : w^2=x*MixedPairHalf.D x) (hx : inDisk z x) :
      primitive (coefficients W) (parameter z x w)=0 := by
    obtain ⟨m,n,f,hm,E⟩ := principal_multiple MixedKummerPicard.affineKummer (diskDivisor h z)
    have H := periods z a b t W d x w h hx m n f E
    rw [zero,PadicInt.coe_zero,mul_zero] at H
    exact (mul_eq_zero.mp H).resolve_left (Int.cast_ne_zero.mpr hm)
  obtain ⟨t,W,ht,hg,hw,heq⟩ := zero_chart a b
  obtain ⟨s,V,hs,hf,hV,hVe⟩ := infinity_chart a b
  apply disk_uniqueness_of_primitive_vanishing W V
  · rw [hw]; exact u₂
  · rw [hV]; simpa [b] using u₁
  · exact van true t W ⟨ht,hg,heq⟩
  · exact van false s V ⟨hs,hf,hVe⟩

#print axioms disk_uniqueness_of_principal_periods
end
end MagicSquareCenter.MixedAbelRelation
