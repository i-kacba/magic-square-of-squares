import MagicSquareResearch.Edge01AbelDiskMap

/-! Units on the bounded 43-adic disk and their integral coefficients. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel

open scoped PowerSeries nonZeroDivisors
noncomputable section

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local notation "O" => ℤ_[43]
local notation "K" => ℚ_[43]

private abbrev red43 := PowerSeries.map (reduce43 : O →+* ZMod 43)

private theorem red_uniformizer : red43 uniformizer43=0 := by
  rw [uniformizer43,PowerSeries.map_C,map_ofNat,show (43:ZMod 43)=0 by decide,map_zero]

theorem redSeries43_zero_iff {v : Series} : red43 v=0 ↔ uniformizer43∣v := by
  constructor
  · intro h
    have coeff_div (n : ℕ) : (43:O)∣PowerSeries.coeff n v := by
      have E := congrArg (PowerSeries.coeff (R:=ZMod 43) n) h
      rw [PowerSeries.coeff_map,map_zero] at E
      rw [←RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
        Ideal.mem_span_singleton] at E
      exact E
    choose w hw using coeff_div
    refine ⟨PowerSeries.mk w,?_⟩
    ext n
    rw [uniformizer43,PowerSeries.coeff_C_mul,PowerSeries.coeff_mk,hw]
  · rintro ⟨u,rfl⟩
    rw [map_mul,red_uniformizer,zero_mul]

private theorem uniformizer_dvd_mul {v w : Series} (h : uniformizer43∣v*w) :
    uniformizer43∣v ∨ uniformizer43∣w := by
  have E := redSeries43_zero_iff.mpr h
  rw [map_mul,mul_eq_zero] at E
  exact E.imp redSeries43_zero_iff.mp redSeries43_zero_iff.mp

private theorem uniformizer_ne_zero : uniformizer43≠0 := by
  intro h
  have E := congrArg PowerSeries.constantCoeff h
  simpa [uniformizer43] using E

private theorem factor_of_uniformizer_power (n : ℕ) {v w : Series} (eq : v*w=uniformizer43^n) :
    ∃ (j : ℕ) (U : Seriesˣ), v=(U:Series)*uniformizer43^j := by
  induction n generalizing v w with
  | zero =>
    rw [pow_zero] at eq
    refine ⟨0,(IsUnit.of_mul_eq_one _ eq).unit,?_⟩
    rw [pow_zero,mul_one,IsUnit.unit_spec]
  | succ n ih =>
    have H : uniformizer43∣v*w := by
      refine ⟨uniformizer43^n,?_⟩
      rw [eq,pow_succ']
    rw [pow_succ'] at eq
    rcases uniformizer_dvd_mul H with ⟨a,ha⟩|⟨b,hb⟩
    · rw [ha,mul_assoc] at eq
      obtain ⟨j,U,hU⟩ := ih (mul_left_cancel₀ uniformizer_ne_zero eq)
      refine ⟨j+1,U,?_⟩
      rw [ha,hU,pow_succ']
      ring
    · rw [hb,show v*(uniformizer43*b)=uniformizer43*(v*b) by ring] at eq
      exact ih (mul_left_cancel₀ uniformizer_ne_zero eq)

/-- A bounded unit differs from an integral power-series unit by a power
of the scalar uniformizer. The identity clears the scalar denominator. -/
theorem bounded_unit_integral (u : BoundedDisk43ˣ) :
    ∃ (i j : ℕ) (U : Seriesˣ), (u:BoundedDisk43)*(includeSeries43 uniformizer43)^i =
      includeSeries43 (U:Series)*(includeSeries43 uniformizer43)^j := by
  obtain ⟨i,a,ha⟩ := IsLocalization.Away.surj uniformizer43 (u:BoundedDisk43)
  obtain ⟨k,b,hb⟩ := IsLocalization.Away.surj uniformizer43 (↑u⁻¹:BoundedDisk43)
  change (u:BoundedDisk43)*(includeSeries43 uniformizer43)^i=includeSeries43 a at ha
  change (↑u⁻¹:BoundedDisk43)*(includeSeries43 uniformizer43)^k=includeSeries43 b at hb
  have E : a*b=uniformizer43^(i+k) := by
    apply includeSeries43_injective
    rw [map_mul,←ha,←hb,map_pow,pow_add]
    calc
      _ = ((u:BoundedDisk43)*(↑u⁻¹:BoundedDisk43))*
          ((includeSeries43 uniformizer43)^i*(includeSeries43 uniformizer43)^k) := by ac_rfl
      _ = _ := by rw [Units.mul_inv,one_mul]
  obtain ⟨j,U,hu⟩ := factor_of_uniformizer_power _ E
  refine ⟨i,j,U,?_⟩
  rw [ha,hu,map_mul,map_pow]

#print axioms redSeries43_zero_iff
#print axioms bounded_unit_integral

end
end MagicSquares.Witness.EdgeSieve.Edge01Abel
