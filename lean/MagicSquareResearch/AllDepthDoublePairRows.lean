import MagicSquareResearch.BinaryDepthPhaseRows

/-! Arithmetic integrality of a normalized row with at most one non-endpoint. -/
namespace MagicSquareCenter.AllDepthDoublePair

open GaussianWords
open MagicSquareSupportTorus (ExtremalRow)

private theorem signs {x : ℚ} (h : |x| = 1) : x = 1 ∨ x = -1 := by
  apply abs_eq_abs.mp
  simpa only [abs_one] using h

/-- The coefficient of the possible interior entry divides the signed sum
of the other coefficients if it divides their sum and every sign change. -/
def ClearsSigns (c : Fin 4 → ℤ) (t : Fin 4) : Prop :=
  (c t ∣ ∑ j, c j) ∧ ∀ j, j ≠ t → c t ∣ 2 * c j

private theorem signs_dvd (c s : Fin 4 → ℤ) (t : Fin 4)
    (st : s t = 0) (ends : ∀ j, j ≠ t → s j = 1 ∨ s j = -1)
    (clear : ClearsSigns c t) : c t ∣ ∑ j, s j * c j := by
  have E : c t ∣ ∑ j, (s j * c j - c j) := by
    apply Finset.dvd_sum
    intro j _
    by_cases same : j = t
    · subst j
      simpa only [st, zero_mul, zero_sub, dvd_neg] using (dvd_refl (c t))
    · rcases ends j same with p | n
      · simp [p]
      · have d : s j * c j - c j = -(2 * c j) := by rw [n]; ring
        rw [d, dvd_neg]
        exact clear.2 j same
  rw [Finset.sum_sub_distrib] at E
  simpa only [sub_add_cancel] using dvd_add E clear.1

private theorem index_of_integral {k i : ℕ} (hk : 0 < k)
    (B : |weight k i| ≤ 1) (v : ℤ) (V : weight k i = (v : ℚ)) :
    i = 0 ∨ i = k ∨ i = 2 * k := by
  have vk : |v| ≤ 1 := by
    rw [V, ←Int.cast_abs] at B
    exact_mod_cast B
  rw [abs_le] at vk
  have I : v = -1 ∨ v = 0 ∨ v = 1 := by omega
  have K : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  have E : (i : ℚ) - k = (v : ℚ) * k := (div_eq_iff K).mp V
  rcases I with rfl | rfl | rfl
  · left
    norm_num at E
    exact E
  · right; left
    norm_num at E
    exact_mod_cast (show (i : ℚ) = (k : ℚ) by linarith)
  · right; right
    norm_num at E
    exact_mod_cast (show (i : ℚ) = 2 * (k : ℚ) by linarith)

/-- A possible interior entry is integral by the coefficient divisibilities,
or by coprimality of its coefficient with the row depth. -/
theorem binary_row {k : ℕ} (hk : 0 < k) (idx : Fin 4 → ℕ) (c : Fin 4 → ℤ)
    (extreme : ExtremalRow (fun j => weight k (idx j)))
    (row : (∑ j, weight k (idx j) * (c j : ℚ)) = 0)
    (clear : ∀ t, |weight k (idx t)| ≠ 1 →
      c t ≠ 0 ∧ (ClearsSigns c t ∨ IsCoprime (c t) (k : ℤ))) :
    ∀ j, idx j = 0 ∨ idx j = k ∨ idx j = 2 * k := by
  classical
  obtain ⟨B, t, ends⟩ := extreme
  intro j
  by_cases endpoint : |weight k (idx j)| = 1
  · rcases signs endpoint with p | n
    · exact index_of_integral hk (B j) 1 (by simpa using p)
    · exact index_of_integral hk (B j) (-1) (by simpa using n)
  have jt : j = t := by
    by_contra opposite
    exact endpoint (ends j opposite)
  subst j
  let r (j : Fin 4) := weight k (idx j)
  let s (j : Fin 4) : ℤ := if j = t then 0 else if r j = 1 then 1 else -1
  have st : s t = 0 := by simp [s]
  have sr (j) (ne : j ≠ t) : (s j : ℚ) = r j := by
    rcases signs (ends j ne) with p | n
    · simp [s, ne, show r j = 1 from p]
    · norm_num [s, ne, show r j = -1 from n]
  let T : ℤ := ∑ j, s j * c j
  have castT : (T : ℚ) = ∑ j, (s j : ℚ) * (c j : ℚ) := by
    simp only [T, Int.cast_sum, Int.cast_mul]
  have split : (∑ j, r j * (c j : ℚ)) = (T : ℚ) + r t * (c t : ℚ) := by
    have single : (∑ j : Fin 4, if j = t then r t * (c t : ℚ) else 0) = r t * (c t : ℚ) := by
      simp
    rw [castT, ←single, ←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases same : j = t
    · subst j
      simp [st]
    · simp [same, sr j same]
  have E : r t * (c t : ℚ) = -(T : ℚ) := by
    change (∑ j, r j * (c j : ℚ)) = 0 at row
    rw [split] at row
    linear_combination row
  obtain ⟨cn, C⟩ := clear t endpoint
  have D : c t ∣ T := by
    rcases C with C | C
    · exact signs_dvd c s t st (fun j ne => by
        dsimp [s]
        rw [if_neg ne]
        split <;> simp) C
    · have hK : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
      have qeq : ((idx t : ℚ) - k) * (c t : ℚ) = -((k : ℚ) * (T : ℚ)) := by
        change (((idx t : ℚ) - k) / k) * (c t : ℚ) = -(T : ℚ) at E
        calc
          _ = (k : ℚ) * ((((idx t : ℚ) - k) / k) * (c t : ℚ)) := by field_simp [hK]
          _ = _ := by rw [E, mul_neg]
      have zeq : ((idx t : ℤ) - k) * c t = -((k : ℤ) * T) := by exact_mod_cast qeq
      have dm : c t ∣ (k : ℤ) * T := ⟨-((idx t : ℤ) - k), by linear_combination zeq⟩
      exact C.dvd_of_dvd_mul_left dm
  obtain ⟨v, hV⟩ := D
  have ev : r t = ((-v : ℤ) : ℚ) := by
    have nonzero : (c t : ℚ) ≠ 0 := by exact_mod_cast cn
    apply mul_right_cancel₀ nonzero
    rw [E, hV, Int.cast_mul, Int.cast_neg]
    ring
  exact index_of_integral hk (B t) (-v) ev

#print axioms binary_row

end MagicSquareCenter.AllDepthDoublePair
