import MagicSquareResearch.MixedAbelDiskDivisorPoint

/-! Localizing at the center introduces only integral powers of its parameter. -/
namespace MagicSquareCenter.MixedAbelDiskDivisor

open scoped PowerSeries nonZeroDivisors
noncomputable section

local instance primeSevenAtDivisorPuncture : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "K" => ℚ_[7]
local notation "T" => (PowerSeries.X : Series)

abbrev Punctured := Localization.Away (factor 0)

instance : IsDomain Punctured := IsLocalization.Away.isDomain Punctured (factor_ne_zero 0)

def puncture : Disk →+* Punctured := algebraMap Disk Punctured

def atCenter : Disk →+* K :=
  IsLocalization.Away.lift uniformizer
    (g := PadicInt.Coe.ringHom.comp PowerSeries.constantCoeff) (by
      change IsUnit ((7:O):K)
      norm_num)

@[simp] theorem center_include (w : Series) :
    atCenter (includeSeries w)=(w.constantCoeff:K) :=
  IsLocalization.Away.lift_eq _ _ _

private theorem factor_center : atCenter (factor 0)=0 := by
  simp [factor]

private theorem span_center : RingHom.ker atCenter=Ideal.span {factor 0} := by
  ext a
  rw [RingHom.mem_ker,Ideal.mem_span_singleton]
  constructor
  · intro az
    obtain ⟨⟨f,s⟩,eq⟩ := IsLocalization.surj (Submonoid.powers uniformizer) a
    change a*includeSeries (s:Series)=includeSeries f at eq
    have H := congrArg atCenter eq
    rw [map_mul,az,zero_mul,center_include] at H
    have f0 : f.constantCoeff=0 := by
      apply Subtype.ext
      exact H.symm
    obtain ⟨p,hp⟩ := PowerSeries.X_dvd_iff.mpr f0
    have I : IsUnit (includeSeries (s:Series)) := IsLocalization.map_units Disk s
    obtain ⟨u,hu⟩ := I
    refine ⟨includeSeries p*↑u⁻¹,?_⟩
    calc
      a = (a*includeSeries (s:Series))*↑u⁻¹ := by rw [←hu,mul_assoc,Units.mul_inv,mul_one]
      _ = factor 0*(includeSeries p*↑u⁻¹) := by
        rw [eq,hp,map_mul,mul_assoc]
        simp only [factor,map_zero,sub_zero]
  · rintro ⟨b,rfl⟩
    rw [map_mul,factor_center,zero_mul]

theorem prime_center : Prime (factor 0) := by
  apply (Ideal.span_singleton_prime (factor_ne_zero 0)).mp
  rw [←span_center]
  exact RingHom.ker_isPrime atCenter

private abbrev F := FractionRing Disk
private abbrev j := algebraMap Disk F

def puncturedFunction : Punctured →+* F :=
  IsLocalization.Away.lift (factor 0)
    (isUnit_iff_ne_zero.mpr (by simpa only [map_zero] using
      (IsFractionRing.injective Disk F).ne (factor_ne_zero 0)))

@[simp] theorem punctured_function_include (a : Disk) :
    puncturedFunction (puncture a)=j a := IsLocalization.Away.lift_eq _ _ _

/-- After localizing at the center, any unit is a bounded disk unit times
an integral power of the center parameter, with no other factors. -/
theorem punctured_unit (U : Puncturedˣ) :
    ∃ (u : Diskˣ) (k : ℤ),
      puncturedFunction (U:Punctured)=j (u:Disk)*(j (factor 0))^k := by
  obtain ⟨⟨a,s⟩,eq⟩ := IsLocalization.surj (Submonoid.powers (factor 0)) (U:Punctured)
  change (U:Punctured)*puncture (s:Disk)=puncture a at eq
  have au : IsUnit (puncture a) := eq ▸ U.isUnit.mul (IsLocalization.map_units Punctured s)
  obtain ⟨n,dvd⟩ := (IsLocalization.Away.algebraMap_isUnit_iff (S:=Punctured) (factor 0)).mp au
  obtain ⟨i,_,h⟩ := (dvd_prime_pow prime_center n).mp dvd
  obtain ⟨u,hu⟩ := h.symm
  obtain ⟨d,hd⟩ := s.property
  have E := congrArg puncturedFunction eq
  rw [map_mul,punctured_function_include,punctured_function_include,←hd,←hu,map_mul,map_pow,map_pow] at E
  have nonzero : j (factor 0)≠0 := by
    simpa only [map_zero] using (IsFractionRing.injective Disk F).ne (factor_ne_zero 0)
  refine ⟨u,(i:ℤ)-(d:ℤ),?_⟩
  rw [zpow_sub₀ nonzero,zpow_natCast,zpow_natCast]
  rw [←mul_div_assoc,mul_comm (j (u:Disk)),eq_div_iff (pow_ne_zero _ nonzero)]
  exact E

#print axioms prime_center
#print axioms punctured_unit
end
end MagicSquareCenter.MixedAbelDiskDivisor
