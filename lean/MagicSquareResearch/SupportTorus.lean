import Mathlib

/-! Arithmetic and Laurent coefficient identities for SupportTorus.md. -/

namespace MagicSquareSupportTorus

/-- An opposite pair gives a norm-one point with the normalized offset as
its imaginary coordinate. -/
theorem normalized_pair_norm {e d rplus rminus : ℚ} (he : e ≠ 0)
    (hplus : rplus^2 = e^2 + d) (hminus : rminus^2 = e^2 - d) :
    (rplus * rminus / e^2)^2 + (d / e^2)^2 = 1 := by
  have h : (rplus * rminus)^2 + d^2 = e^4 := by
    calc
      _ = rplus^2 * rminus^2 + d^2 := by ring
      _ = e^4 := by rw [hplus, hminus]; ring
  field_simp [he]
  linear_combination h

/-- A pair of opposite nonzero Laurent frequencies has coefficient vectors
`(A,B,C,D)` and its componentwise negative inverse, with zero used for
absent terms. The two layout relations force one of the corner coefficients
to vanish. -/
theorem frequency_coefficients {K : Type*} [Field K] [CharZero K] {A B C D : K}
    (hs : A + B = C) (hd : A - B = D)
    (his : A⁻¹ + B⁻¹ = C⁻¹) (hid : A⁻¹ - B⁻¹ = D⁻¹) :
    (A = 0 ∧ C = B ∧ D = -B) ∨ (B = 0 ∧ C = A ∧ D = A) := by
  by_cases ha : A = 0
  · exact Or.inl ⟨ha, by simpa [ha] using hs.symm, by simpa [ha] using hd.symm⟩
  by_cases hb : B = 0
  · exact Or.inr ⟨hb, by simpa [hb] using hs.symm, by simpa [hb] using hd.symm⟩
  have h : C * C⁻¹ + D * D⁻¹ = (4 : K) := by
    rw [← congrArg₂ (· * ·) hs his, ← congrArg₂ (· * ·) hd hid]
    calc
      _ = 2 * (A * A⁻¹ + B * B⁻¹) := by ring
      _ = 4 := by norm_num [ha, hb]
  by_cases hc : C = 0 <;> by_cases hd' : D = 0 <;> norm_num [hc, hd'] at h

#print axioms normalized_pair_norm
#print axioms frequency_coefficients

end MagicSquareSupportTorus
