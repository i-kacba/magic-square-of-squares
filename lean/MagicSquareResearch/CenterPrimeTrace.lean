import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace MagicSquareCenter.PrimeSlopes

-- The square of a quartic character agrees with the quadratic character.
private theorem quartic_sq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (ψ : MulChar F ℂ) (hψ : orderOf ψ = 4) :
    ψ ^ 2 = (quadraticChar F).ringHomComp (Int.castRingHom ℂ) := by
  have hfour : ψ ^ 4 = 1 := hψ ▸ pow_orderOf_eq_one ψ
  have htwo : ψ ^ 2 ≠ 1 := by
    intro h
    have hd := orderOf_dvd_of_pow_eq_one h
    rw [hψ] at hd
    norm_num at hd
  have hsquare {x : F} (hx : x ≠ 0) (hs : IsSquare x) : (ψ ^ 2) x = 1 := by
    obtain ⟨y, rfl⟩ := hs
    have hy : y ≠ 0 := by
      intro hz
      simp [hz] at hx
    rw [MulChar.pow_apply' _ two_ne_zero, map_mul, ← pow_two, ← pow_mul]
    change ψ y ^ 4 = 1
    rw [← MulChar.pow_apply' _ (by decide : (4 : ℕ) ≠ 0), hfour,
      MulChar.one_apply (isUnit_iff_ne_zero.mpr hy)]
  obtain ⟨a, ha⟩ := MulChar.ne_one_iff.mp htwo
  have han : quadraticChar F (a : F) = -1 := by
    refine (quadraticChar_neg_one_iff_not_isSquare).mpr fun h ↦ ha (hsquare a.ne_zero h)
  have haq : (ψ ^ 2) (a : F) = -1 := by
    have hq : (ψ ^ 2).IsQuadratic :=
      MulChar.isQuadratic_iff_sq_eq_one.mpr (by rw [← pow_mul]; exact hfour)
    rcases hq (a : F) with h | h | h
    · exact (MulChar.apply_eq_zero_iff.mp h a.isUnit).elim
    · exact (ha h).elim
    · exact h
  apply MulChar.ext
  intro x
  rw [MulChar.ringHomComp_apply]
  by_cases hx : IsSquare (x : F)
  · rw [hsquare x.ne_zero hx, (quadraticChar_one_iff_isSquare x.ne_zero).mpr hx, map_one]
  · have hxn := (quadraticChar_neg_one_iff_not_isSquare).mpr hx
    have hxa : IsSquare ((x : F) * a) := by
      apply (quadraticChar_one_iff_isSquare (mul_ne_zero x.ne_zero a.ne_zero)).mp
      rw [map_mul, hxn, han]
      norm_num
    have hmul := hsquare (mul_ne_zero x.ne_zero a.ne_zero) hxa
    rw [map_mul, haq] at hmul
    rw [hxn, map_neg, map_one]
    linear_combination -hmul

/-- The cubic character sum for `y² = x³ - x` has squared absolute value at most `4p`. -/
theorem cubic_bound {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    (∑ x : ZMod p, quadraticChar (ZMod p) (x * (x - 1) * (x + 1))) ^ 2 ≤ 4 * (p : ℤ) := by
  classical
  let F := ZMod p
  let q := quadraticChar F
  let χ : MulChar F ℂ := q.ringHomComp (Int.castRingHom ℂ)
  have hchar : ringChar F ≠ 2 := by
    change ringChar (ZMod p) ≠ 2
    rw [ZMod.ringChar_zmod_n]
    omega
  have hcard : Fintype.card F = p := ZMod.card p
  have hd : 4 ∣ Fintype.card F - 1 := by
    rw [hcard]
    omega
  obtain ⟨ψ, hψ⟩ := MulChar.exists_mulChar_orderOf F hd Complex.isPrimitiveRoot_I
  have hfour : ψ ^ 4 = 1 := hψ ▸ pow_orderOf_eq_one ψ
  have hsq : ψ ^ 2 = χ := quartic_sq ψ hψ
  have hmul : ψ * χ = ψ⁻¹ := by
    apply eq_inv_iff_mul_eq_one.mpr
    rw [← hsq]
    calc
      ψ * ψ ^ 2 * ψ = ψ ^ 4 := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = 1 := hfour
  have hψ₁ : ψ ≠ 1 := by
    intro h
    simp [h] at hψ
  have hχ₁ : χ ≠ 1 := by
    exact (MulChar.ringHomComp_ne_one_iff (Int.cast_injective (α := ℂ))).mpr
      (quadraticChar_ne_one hchar)
  have hχinv : χ⁻¹ = χ :=
    ((quadraticChar_isQuadratic (F := F)).comp (Int.castRingHom ℂ)).inv
  have hχneg : χ (-1) = 1 := by
    change (q (-1) : ℂ) = 1
    rw [(quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
      (FiniteField.isSquare_neg_one_iff.mpr (by rw [hcard, hp]; decide))]
    norm_num
  have hψsq (x : F) : ψ (x ^ 2) = χ x := by
    rw [map_pow, ← MulChar.pow_apply' _ two_ne_zero, hsq]
  have hχcast (x : F) : (q x : ℂ) = χ x := rfl
  have hfiber (u : F) :
      ((univ.filter fun x : F ↦ x ^ 2 = u).card : ℂ) = χ u + 1 := by
    have hu := quadraticChar_card_sqrts hchar u
    rw [Set.toFinset_ofPred] at hu
    rw [← hχcast]
    exact_mod_cast hu
  let S : ℤ := ∑ x : F, q (x * (x - 1) * (x + 1))
  -- Group the terms by x² and use the exact cardinality of each fiber.
  have hsum : (S : ℂ) = jacobiSum ψ χ + jacobiSum ψ⁻¹ χ := by
    calc
      (S : ℂ) = ∑ x : F, ψ (x ^ 2) * χ (1 - x ^ 2) := by
        dsimp only [S]
        rw [Int.cast_sum]
        apply sum_congr rfl
        intro x _
        rw [hχcast, hψsq, show x * (x - 1) * (x + 1) = x * (-1 * (1 - x ^ 2)) by ring,
          map_mul, map_mul, hχneg, one_mul]
      _ = ∑ u : F, ((χ u + 1) * (ψ u * χ (1 - u))) := by
        rw [← Finset.sum_fiberwise' univ (fun x : F ↦ x ^ 2)
          (fun u ↦ ψ u * χ (1 - u))]
        simp only [Finset.sum_const, nsmul_eq_mul, hfiber]
      _ = jacobiSum ψ χ + jacobiSum ψ⁻¹ χ := by
        rw [jacobiSum, jacobiSum, ← Finset.sum_add_distrib]
        apply sum_congr rfl
        intro u _
        rw [← hmul, MulChar.mul_apply]
        ring
  let J := jacobiSum ψ χ
  have hconj : star J = jacobiSum ψ⁻¹ χ := by
    change (starRingEnd ℂ) (jacobiSum ψ χ) = _
    rw [← jacobiSum_ringHomComp]
    change jacobiSum (star ψ) (star χ) = _
    rw [MulChar.star_eq_inv, MulChar.star_eq_inv, hχinv]
  have hnorm : J * star J = (p : ℂ) := by
    have hchar' : ringChar ℂ ≠ ringChar F := by
      change ringChar ℂ ≠ ringChar (ZMod p)
      simpa only [ringChar.eq_zero, ZMod.ringChar_zmod_n] using
        (Fact.out : p.Prime).ne_zero.symm
    rw [hconj]
    simpa only [hχinv, hcard, J] using
      jacobiSum_mul_jacobiSum_inv hchar' hψ₁ hχ₁ (hmul ▸ inv_ne_one.mpr hψ₁)
  have hJ : Complex.normSq J = (p : ℝ) := by
    have h := congrArg Complex.re hnorm
    simpa only [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.natCast_re] using h
  have hS : (S : ℝ) = J.re + J.re := by
    rw [← hconj] at hsum
    simpa only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.intCast_re, J] using
      congrArg Complex.re hsum
  have hreal : (S : ℝ) ^ 2 ≤ 4 * (p : ℝ) := by
    rw [hS]
    nlinarith [Complex.re_sq_le_normSq J, hJ]
  exact_mod_cast hreal

end MagicSquareCenter.PrimeSlopes
