import MagicSquareResearch.MixedAbelPolarCoefficients
import MagicSquareResearch.MixedAbelDiskDivisorFinite
import MagicSquareResearch.MixedAbelThreeDisks

/-! The principal ideal relation supplies the logarithmic polar data on
the actual finite disks. The same data work at every scalar normalization. -/
namespace MagicSquareCenter.MixedAbelPolar
open MixedAbelDiskDivisor MixedAbelBoundary MixedCantorLog MixedAbelRelation MixedCantorGeometry
open scoped PowerSeries
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "K" => ℚ_[7]
local notation "F" => FunctionField

def PolarData (f : F) (q : O) (m : ℤ) (R : ℝ) : Prop :=
  ∃ (w : Disk) (B : ℝ),
    (∀ s : Kˣ, fieldDerivative (f/frac (scalar s))/(f/frac (scalar s)) =
      frac w+((m:F)/frac (factor q)-(m:F)/frac (factor 0))) ∧
    0≤B ∧ gaussBound (splitCoefficients w m q) R B ∧
    ∀ j : ℕ, splitCoefficients w m q (-((j:ℤ)+2))=
      MixedAbelResidue.moment [(m,(q:K)),(-m,0)] (j+1)

theorem polar_of_factor (f : F) (u : Diskˣ) (q : O) (m : ℤ)
    (fac : f=frac (u:Disk)*((frac (factor q))^m/(frac (factor 0))^m))
    {R : ℝ} (rp : 0<R) (rs : R<1) (small : ‖(q:K)‖≤R) : PolarData f q m R := by
  obtain ⟨w,B,D,b0,hB,mom⟩ := logarithmic_polar_data f u q m fac rp rs small
  exact ⟨w,B,fun s => (normalized_logarithmic_derivative f s).trans D,b0,hB,mom⟩

theorem zero_polar_data (P : LocalPair seed 32 16 23 14) (Q : LocalPair eleven 39 44 23 7)
    {x y : ℚ} (h : y^2=x*MixedPairHalf.D x) (loc : 7∣x.num.natAbs)
    (t : Series) (t0 : t.constantCoeff=0)
    (eq : Polynomial.aeval t (MixedChabautyDisk.zeroPolynomial O)=PowerSeries.X^2)
    (m n : ℤ) (f : (FractionRing Affine)ˣ)
    (rel : anchor^n*toPrincipalIdeal Affine (FractionRing Affine) f=(diskDivisor h true)^m)
    {R : ℝ} (rp : (1:ℝ)/7<R) (rs : R<1) :
    ∃ q : O, (q:K)=(y:K) ∧
      PolarData (restrictFunction (zeroChart t eq) (zero_param t eq) f) q m R := by
  obtain ⟨q,u,hy,_,fac⟩ := zero_relation P Q h loc t t0 eq m n f rel
  refine ⟨q,hy,polar_of_factor _ u q m fac (lt_trans (by norm_num) rp) rs ?_⟩
  rw [hy]
  exact (MixedChabautyDisk.affine_parameter h loc).1.trans rp.le

theorem anchor_polar_data (P : LocalPair seed 32 16 23 14) (Q : LocalPair eleven 39 44 23 7)
    (ord : Bool) {x y : ℚ} (h : y^2=x*MixedPairHalf.D x) (z : Bool) (loc : inDisk z x)
    (m n : ℤ) (f : (FractionRing Affine)ˣ)
    (rel : anchor^n*toPrincipalIdeal Affine (FractionRing Affine) f=(diskDivisor h z)^m)
    {R : ℝ} (rp : (1:ℝ)/7<R) (rs : R<1) :
    PolarData (restrictFunction (anchorChart P ord) (anchor_has_parameter P ord) f)
      (anchorParameter P Q ord) (-n) R := by
  obtain ⟨u,fac⟩ := anchor_relation P Q ord h z loc m n f rel
  have swap (a b : F) : a^n/b^n=b^(-n)/a^(-n) := by
    rw [zpow_neg,zpow_neg,inv_div_inv]
  refine polar_of_factor _ u _ _ (fac.trans (congrArg (frac (u:Disk)*·) (swap _ _)))
    (lt_trans (by norm_num) rp) rs ?_
  have lim := parameter_bounds P Q
  cases ord with
  | false => exact lim.2.trans rp.le
  | true => exact lim.1.trans rp.le

#print axioms zero_polar_data
#print axioms anchor_polar_data
end
end MagicSquareCenter.MixedAbelPolar
