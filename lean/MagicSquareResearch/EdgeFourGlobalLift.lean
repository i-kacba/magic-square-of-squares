import MagicSquareResearch.EdgeFourGlobal

/-! The strict interval from the rational lift is preserved through the sieve. -/

namespace MagicSquares.Witness.EdgeSieve

open SmoothEdge

/-- In the open edge interval, every six-square lift is on one of the two covers
with known repeated-cell points. -/
theorem two_classes_cover_every_lift {v : ℚ} (hl : -25<v) (hu : v<25)
    (hs : SixSquares v) :
    ∃ (d k : Tuple) (m y : ℤ) (n : ℕ),
      (values d = [15,42,2,35] ∨ values d = [935,238,22,35]) ∧
      m.natAbs.Coprime n ∧ 0 < n ∧ 49*(n : ℤ) < m ∧ m < 5049*(n : ℤ) ∧
      (∀ i, factors m (n : ℤ) i = (d i : ℤ)*(k i : ℤ)^2) ∧ Residual m (n : ℤ) y ∧
      quartic ((m : ℚ)/(n : ℚ)) = (2*((y : ℚ)/(n : ℚ)^2)*v)^2 := by
  have hzero : v ≠ 0 := by
    intro e
    subst v
    exact seed_and_orbit_certificate.2.2.2.2.1 (hs 2)
  obtain ⟨t, y, d, k, ht, ht', he, hv, hd, hm, hf, hp⟩ :=
    lift_to_squareclass_covers hl hu hzero hs
  obtain ⟨hnz, _⟩ := clear_denominator ht ht' ⟨2*y*v, by simpa [pow_two] using hv⟩
  have hdpos (i : Fin 4) : d i ≠ 0 := by
    intro h
    exact hnz i (by rw [hd, h, zero_mul])
  obtain ⟨z, hz⟩ := lifted_ordinates hl hu hzero hs ht he hv
  have hinit := tuple_from_factorization hdpos hf hp hm
  have hn : 0 < (t.den : ℚ) := by exact_mod_cast t.den_pos
  have hnum : (t.num : ℚ) = (t.den : ℚ)*t := by
    rw [mul_comm]
    exact (div_eq_iff hn.ne').mp (Rat.num_div_den t)
  have hlo : 49*(t.den : ℤ) < t.num := by
    exact_mod_cast (show (49 : ℚ)*(t.den : ℚ) < (t.num : ℚ) by
      rw [hnum, mul_comm (t.den : ℚ)]
      exact mul_lt_mul_of_pos_right ht hn)
  have hhi : t.num < 5049*(t.den : ℤ) := by
    exact_mod_cast (show (t.num : ℚ) < (5049 : ℚ)*(t.den : ℚ) by
      rw [hnum, mul_comm (t.den : ℚ)]
      exact mul_lt_mul_of_pos_right ht' hn)
  have hfac (i : Fin 4) : factors t.num (t.den : ℤ) i = (d i : ℤ)*(k i : ℤ)^2 := by
    have hmatch : factors t.num (t.den : ℤ) i = (integralFactor t.num t.den i : ℤ) := by
      fin_cases i <;> simp [factors, integralFactor, branch]
      · rw [abs_of_neg (sub_neg.mpr hhi)]; ring
      · exact (abs_of_pos (by linarith : 0 < t.num+2499*(t.den : ℤ))).symm
      · exact (abs_of_pos (by linarith : 0 < t.num+99*(t.den : ℤ))).symm
      · exact (abs_of_pos (sub_pos.mpr hlo)).symm
    rw [hmatch, hd]
    push_cast
    rfl
  have cp := t.reduced
  have hpasses : [table64,table9,table5,table169,table1369,table23].all (fun s => keeps s d) = true := by
    simp [necessary64 cp hfac hz, necessary9 cp hfac hz, necessary5 cp hfac hz,
      necessary169 cp hfac hz, necessary1369 cp hfac hz, necessary23 cp hfac hz]
  have hsurvives : values d ∈ survivors := by
    refine of_decide_eq_true (List.all_eq_true.mp finite_sieve_certificate.2.2 (values d) ?_)
    exact List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨hinit,hpasses⟩, rfl⟩
  have hzSquare : ((z : ℚ)/(t.den : ℚ)^2)^2 = y^2 := by
    have hc := hz.1
    unfold cubic at hc
    have hc' : (z : ℚ)^2 = (t.den : ℚ)*(t.num : ℚ)*
        ((t.num : ℚ)+51*(t.den : ℚ))*((t.num : ℚ)+4851*(t.den : ℚ)) := by
      exact_mod_cast hc
    rw [hnum] at hc'
    rw [he]
    field_simp [hn.ne']
    linear_combination hc'
  have hv' : quartic ((t.num : ℚ)/(t.den : ℚ)) =
      (2*((z : ℚ)/(t.den : ℚ)^2)*v)^2 := by
    rw [Rat.num_div_den, hv]
    simp only [mul_pow, hzSquare]
  exact ⟨d, k, t.num, z, t.den,
    open_cover_has_one_of_two_classes hsurvives cp t.den_pos hlo hhi hfac hz,
    cp, t.den_pos, hlo, hhi, hfac, hz, hv'⟩

#print axioms two_classes_cover_every_lift

end MagicSquares.Witness.EdgeSieve
