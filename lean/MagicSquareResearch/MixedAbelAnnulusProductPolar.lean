import MagicSquareResearch.MixedAbelAnnulusProductRepresentation

/-! The two simple poles and the regular term represent the logarithmic derivative. -/
namespace MagicSquareCenter.MixedAbelAnnulusProduct
open MixedAbelDiskDivisor (Disk FunctionField frac factor includeSeries)
open MixedAbelPolar (fieldDerivative simplePole simplePole_inverse splitCoefficients regularSeries)
open scoped PowerSeries
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "K" => ℚ_[7]
local notation "O" => ℤ_[7]
local notation "F" => FunctionField
variable {r : Radius} {rs : r.val<1}

def pole (q : K) (small : ‖q‖<r.val) : Series r where
  coeff := simplePole q
  good := by
    let j (n : ℕ) : ℤ := -((n:ℤ)+1)
    have J : Function.Injective j := by intro n m h; dsimp [j] at h; omega
    apply (J.summable_iff _).mp
    · have S := (summable_geometric_of_lt_one (div_nonneg (norm_nonneg q) r.property.le)
        ((div_lt_one r.property).mpr small)).mul_right r.val⁻¹
      apply S.congr; intro n
      change (‖q‖/r.val)^n*r.val⁻¹=‖q^n‖*r.val^(-((n:ℤ)+1))
      rw [norm_pow,div_pow,zpow_neg,zpow_add_one₀ r.property.ne',zpow_natCast]
      field_simp [r.property.ne']
    · intro k hk
      have h : 0 ≤ k := by by_contra! h; exact hk ⟨(-k-1).toNat,by dsimp [j]; omega⟩
      lift k to ℕ using h
      simp [mass,simplePole]

theorem pole_mul (q : O) (small : ‖(q:K)‖<r.val) :
    disk rs (factor q)*pole (q:K) small=1 := by
  rw [factor,map_sub,map_sub,disk_X,disk_C,sub_mul]
  ext k
  change (mono 1 1*pole (q:K) small - mono 0 (q:K)*pole (q:K) small).coeff k=_
  rw [sub_coeff,mono_mul,mono_mul,one_mul,sub_zero]
  exact simplePole_inverse _ _

theorem pole_rep (q : O) (small : ‖(q:K)‖<r.val) :
    Rep rs ((frac (factor q))⁻¹) (pole (q:K) small) := by
  have P := pole_mul (rs:=rs) q small
  have nz : frac (factor q)≠0 := (map_ne_zero_iff _ (IsFractionRing.injective Disk F)).mpr
    (MixedAbelDiskDivisor.factor_ne_zero q)
  exact ⟨1,factor q,MixedAbelDiskDivisor.factor_ne_zero q,IsUnit.of_mul_eq_one _ P,
    by simp [frac,nz] at *,by rw [mul_comm,P,map_one]⟩

def split (w : Disk) (m : ℤ) (q : O) (small : ‖(q:K)‖<r.val) : Series r :=
  disk rs w + scalar (m:K)*(pole (q:K) small-pole 0 (by simpa using r.property))

theorem split_coeff (w : Disk) (m : ℤ) (q : O) (small : ‖(q:K)‖<r.val) :
    (split (rs:=rs) w m q small).coeff=splitCoefficients w m (q:K) := by
  funext k
  simp only [split,add_coeff,disk_coeff]
  change up (regularSeries w) k+(mono 0 (m:K)*_).coeff k=_
  rw [mono_mul,sub_zero,sub_coeff]
  cases k with
  | ofNat n => simp [pole,simplePole,splitCoefficients,up]
  | negSucc n => simp [pole,simplePole,splitCoefficients,up]

theorem split_rep (w : Disk) (m : ℤ) (q : O) (small : ‖(q:K)‖<r.val) :
    Rep rs (frac w+((m:F)/frac (factor q)-(m:F)/frac (factor 0))) (split (rs:=rs) w m q small) := by
  have I : Rep rs (m:F) (scalar (m:K)) := by
    simpa only [frac,map_intCast] using (Rep.regular (rs:=rs) (m:Disk))
  have Z := pole_rep (rs:=rs) (0:O) (by simpa using r.property)
  simpa only [split,div_eq_mul_inv,mul_sub,PadicInt.coe_zero] using
    (Rep.regular (rs:=rs) w).add (I.mul ((pole_rep (rs:=rs) q small).sub Z))

theorem log_relation {f : F} {h b : Series r} (H : Rep rs (f-1) h)
    (B : Rep rs (fieldDerivative f/f) b) : D h=(1+h)*b := by
  have U : Rep rs f (1+h) := by
    convert (Rep.one (rs:=rs)).add H using 1 <;> ring
  have E : f*(fieldDerivative f/f)=fieldDerivative f := by
    by_cases z : f=0
    · simp [z]
    · field_simp
  have J := U.mul B
  rw [E] at J
  apply Rep.unique _ J
  simpa only [map_sub,fieldDerivative.map_one_eq_zero,sub_zero] using H.derivative

#print axioms split_rep
#print axioms log_relation
end
end MagicSquareCenter.MixedAbelAnnulusProduct
