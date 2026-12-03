import MagicSquareResearch.OffsetProductOverlapFive
import MagicSquareResearch.AllDepthTripleLightTypes

/-! Locating both half-heavy primes of a signed 1112 relation. -/

namespace MagicSquareCenter.OffsetProductOverlap

open PhaseRelations AllDepthTripleLight ThreePrimeResidual GaussianWords GlobalQuartet

private theorem fixed_content_direction {e p : ℕ} {a b : ℤ} {j : Fin 4} (he : 0 < e)
    (hp : p.Prime) (pe : p ∣ e)
    (prim : Primitive (grid ((e : ℤ)^2) a b))
    (distinct : (grid ((e : ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j))
    (positive : 0 < (directions a b j).natAbs.factorization p) :
    (offsetContent e a b).factorization p =
      min (2 * e.factorization p) ((directions a b j).natAbs.factorization p) ∧
    OtherColumns e a b p j (2 * e.factorization p) := by
  obtain ⟨l, content, other⟩ := content_direction he hp pe prim distinct sq
  have eq : j = l := by
    by_contra ne
    rw [other j ne] at positive
    omega
  subst l
  exact ⟨content.symm, fun t ne =>
    ⟨other t ne, by rw [denominator_exponent he distinct, other t ne, Nat.sub_zero]⟩⟩

/-- On the original five-factor board, a signed 1112 normal forces both repeated
primes into the same heavy direction. The simple prime is in one light direction. -/
theorem five_factor_triple_light_offsets {g : Fin 3 → Fin 3 → ℤ} {s : ℤ}
    (lines : Lines g s) (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    {e p q r : ℕ} (center : g 1 1 = (e : ℤ)^2) (root : e = p^2 * q^2 * r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (w : Fin 4 → G) (wn : ∀ j, (w j).norm.natAbs = e^2)
    (fit : ∀ j, |offset (w j)| = |directions (g 0 0 - g 1 1) (g 0 2 - g 1 1) j|)
    (heavy : Fin 4) (sg : Fin 4 → Bool)
    (normal : (fun j => (coefficient heavy sg j : ℚ)) ∈ torsionRelations w) :
    let a := g 0 0 - g 1 1
    let b := g 0 2 - g 1 1
    let H := offsetContent e a b
    let C := denominatorOverlap (offsetDens e a b)
    H = (p*q*r)^2 ∧ C = (p*q)^2 ∧
    (∀ t, t = p ∨ t = q →
      (directions a b heavy).natAbs.factorization t = 2 ∧
      (offsetDens e a b heavy).factorization t = 2 ∧ OtherColumns e a b t heavy 4) ∧
    ∃ light : Fin 4, light ≠ heavy ∧
      2 ≤ (directions a b light).natAbs.factorization r ∧
      (offsetDens e a b light).factorization r = 0 ∧ OtherColumns e a b r light 2 := by
  intro a b H C
  obtain ⟨he, eq⟩ := AllScalesPhase.centered_of_lines lines center (sq 1 1).1
  have prim : Primitive (grid ((e : ℤ)^2) a b) := eq ▸
    primitive_three_prime_powers_of_total_five lines distinct sq center
      (show e = p^2 * q^2 * r^1 by simpa using root) hp hq hr (by decide)
  have D : (grid ((e : ℤ)^2) a b).Injective2 := eq ▸ distinct
  have S : ∀ u v, PositiveSquare (grid ((e : ℤ)^2) a b u v) := eq ▸ sq
  obtain ⟨π, idx, u, N, B, U, F, sub, _⟩ := physical_word_phase_relations he prim D S w wn fit
  have cols (j : Fin 4) : |offset (columnWords π (fun i => e.factorization i) idx j)| = |directions a b j| := by
    rw [← abs_offset_unit_mul (U j), ← F, fit]
  have K : (fun j => (coefficient heavy sg j : ℚ)) ∈ LinearMap.ker (valuationMatrix e idx).mulVecLin :=
    sub normal
  obtain ⟨tag, half, orient, light, rows, depths⟩ :=
    physical_rows he prim S π idx N B cols heavy sg K
  obtain ⟨i, j, hi, hj, tags⟩ :=
    two_half_tags he prim D S π idx N B cols heavy sg tag half orient rows
  have depth := three_prime_depths root hp hq hr
  have dp : e.factorization p = 2 := by simp [depth, pq, pr]
  have dq : e.factorization q = 2 := by simp [depth, pq.symm, qr]
  have dr : e.factorization r = 1 := by simp [depth, pr.symm, qr.symm]
  have repeated (l : e.primeFactors) (hl : half l = true) : (l : ℕ) = p ∨ (l : ℕ) = q := by
    obtain ⟨d, dpos, dep, _⟩ := depths l hl
    have E := depth (l : ℕ)
    by_contra! h
    rw [if_neg h.1, if_neg h.2] at E
    split at E <;> omega
  have locate (t : ℕ) (ht : t = p ∨ t = q) : ∃ l : e.primeFactors, (l : ℕ) = t ∧ half l = true := by
    rcases repeated i hi with P | Q <;> rcases repeated j hj with P' | Q'
    · exact (tags (congrArg tag (Subtype.val_injective (P.trans P'.symm)))).elim
    · rcases ht with rfl | rfl
      · exact ⟨i, P, hi⟩
      · exact ⟨j, Q', hj⟩
    · rcases ht with rfl | rfl
      · exact ⟨j, P', hj⟩
      · exact ⟨i, Q, hi⟩
    · exact (tags (congrArg tag (Subtype.val_injective (Q.trans Q'.symm)))).elim
  have heavy_at (t : ℕ) (ht : t = p ∨ t = q) :
      H.factorization t = 2 ∧
      (directions a b heavy).natAbs.factorization t = 2 ∧
      (offsetDens e a b heavy).factorization t = 2 ∧ OtherColumns e a b t heavy 4 := by
    obtain ⟨l, lt, hl⟩ := locate t ht
    obtain ⟨d, pos, dep, loc⟩ := depths l hl
    have dl : e.factorization l = 2 := by rw [lt]; rcases ht with rfl | rfl <;> assumption
    have V := OffsetDenominator.physical_offset_valuations he prim S π idx N B cols l heavy
    dsimp only at V
    have val := V.2.1 (by omega)
    have v : (directions a b heavy).natAbs.factorization l = 2 := by
      rcases loc with L | L <;> rw [L, dl] at val <;> omega
    obtain ⟨prime, dvd, _⟩ := Nat.mem_primeFactors.mp l.property
    obtain ⟨hc, other⟩ := fixed_content_direction he prime dvd prim D S (show
      0 < (directions a b heavy).natAbs.factorization l by omega)
    have hd := denominator_exponent he D (l : ℕ) heavy
    rw [dl, v] at hc hd
    rw [dl] at other
    rw [← lt]
    exact ⟨by simpa using hc, v, by simpa using hd, by simpa using other⟩
  have rdvd : r ∣ e := root ▸ dvd_mul_left _ _
  let ri : e.primeFactors := ⟨r, Nat.mem_primeFactors.mpr ⟨hr, rdvd, he.ne'⟩⟩
  have dri : e.factorization ri = 1 := dr
  have rh : half ri = false := by
    cases h : half ri
    · rfl
    · obtain ⟨d, pos, dep, _⟩ := depths ri h
      omega
  let l := tag ri
  have hl : l ≠ heavy := light ri
  have row := rows ri l
  have zero : weight (e.factorization ri) (idx ri l) = 0 := by
    rw [pattern, if_neg hl, if_pos (show l = tag ri from rfl), rh] at row
    exact (mul_eq_zero.mp row).resolve_left (mul_ne_zero
      (by cases orient ri <;> norm_num [signInt])
      (by cases columnSign heavy sg l <;> norm_num [signInt]))
  have balance : idx ri l = e.factorization ri := by
    have nz : (e.factorization ri : ℚ) ≠ 0 := by
      have zn : e.factorization ri ≠ 0 := by omega
      exact_mod_cast zn
    exact_mod_cast sub_eq_zero.mp ((div_eq_zero_iff.mp zero).resolve_right nz)
  have d0 := (OffsetDenominator.physical_offset_valuations he prim S π idx N B cols ri l).1
  have den0 : (offsetDens e a b l).factorization r = 0 := by
    change (normalizedCorner e (directions a b l)).den.factorization (ri : ℕ) = 0
    rw [d0, balance]
    simp
  have large : 2 ≤ (directions a b l).natAbs.factorization r := by
    have h := denominator_exponent he D r l
    rw [den0, dr] at h
    omega
  obtain ⟨hc, other⟩ := fixed_content_direction he hr rdvd prim D S (show
    0 < (directions a b l).natAbs.factorization r by omega)
  have HvR : H.factorization r = 2 := by
    refine hc.trans ?_
    rw [dr]
    exact Nat.min_eq_left large
  have HvP := (heavy_at p (Or.inl rfl)).1
  have HvQ := (heavy_at q (Or.inr rfl)).1
  have Hval : H = (p*q*r)^2 := by
    have cd : H ∣ e^2 := Nat.gcd_dvd_left _ _
    have ep : 0 < e^2 := pow_pos he _
    apply Nat.factorization_inj (Nat.gcd_pos_of_pos_left _ ep).ne'
      (pow_ne_zero _ (mul_ne_zero (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero))
    ext t
    change H.factorization t = ((p*q*r)^2).factorization t
    have R : ((p*q*r)^2).factorization t =
        2 * ((if t = p then 1 else 0) + (if t = q then 1 else 0) + (if t = r then 1 else 0)) := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      exact congrArg (2 * ·) (three_prime_depths (show p*q*r = p^1*q^1*r by simp) hp hq hr t)
    rw [R]
    by_cases tp : t = p
    · subst t
      exact HvP.trans (by simp [pq, pr])
    by_cases tq : t = q
    · subst t
      exact HvQ.trans (by simp [pq.symm, qr])
    by_cases tr : t = r
    · subst t
      exact HvR.trans (by simp [pr.symm, qr.symm])
    have zero := (Nat.factorization_le_iff_dvd (Nat.gcd_pos_of_pos_left _ ep).ne' ep.ne').mpr cd t
    simp [Nat.factorization_pow, Finsupp.smul_apply, depth, tp, tq, tr] at zero ⊢
    exact zero
  have Cval : C = (p*q)^2 := by
    change denominatorOverlap (offsetDens e a b) = _
    rw [denominator_overlap_eq he prim S]
    change H.gcd (e^2 / H) = _
    have numerator : e^2 = (p*q)^2 * (p*q*r)^2 := by rw [root]; ring
    have Hpos : 0 < (p*q*r)^2 := pow_pos (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos) _
    rw [Hval, numerator, Nat.mul_div_cancel _ Hpos]
    apply Nat.gcd_eq_right
    rw [show (p*q*r)^2 = (p*q)^2*r^2 from mul_pow _ _ _]
    exact dvd_mul_right _ _
  exact ⟨Hval, Cval, fun t ht => (heavy_at t ht).2, l, hl, large, den0, by simpa [dr] using other⟩

#print axioms five_factor_triple_light_offsets

end MagicSquareCenter.OffsetProductOverlap
