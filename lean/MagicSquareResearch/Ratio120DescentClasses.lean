import MagicSquareResearch.WitnessOffsetRatioFixed
import MagicSquareResearch.Descent195Classes

/-! Complete signed class lists for the two fixed-offset isogeny models. -/
namespace MagicSquares.Witness.OffsetRatio.Fixed120
open MagicSquareDescent195

private def baseBad (i : Fin 7) : ℤ := ![3,5,13,15,39,65,195] i
private def dualBad (i : Fin 3) : ℤ := ![7,17,119] i

private theorem base_list :
    ∀ i : Fin 391, let d : ℤ := i.val
      d ∣ 390 → d = 1 ∨ d = 2 ∨ (∃ j, d = baseBad j) ∨ ∃ j, d = 2*baseBad j := by
  unfold baseBad
  decide +kernel

private theorem dual_list :
    ∀ i : Fin 239, let d : ℤ := (i.val:ℤ)-119
      d ∣ 119 → d = 1 ∨ d = -1 ∨ (∃ j, d = dualBad j) ∨ ∃ j, d = -dualBad j := by
  unfold dualBad
  decide +kernel

private theorem base_odd (i : Fin 7) :
    ¬ Quartic (baseBad i) (-42961) ((14400*28561)/baseBad i) := by
  rintro ⟨r,s,n,cp,eq⟩
  have he := descent_base (m := r) (n := s) (y := n) (Int.isCoprime_iff_nat_coprime.mp cp) i
  fin_cases i <;> exact he eq

private theorem dual_positive (i : Fin 3) :
    ¬ Quartic (dualBad i) 85922 (14161^2/dualBad i) := by
  rintro ⟨r,s,n,cp,eq⟩
  have he := descent_dual (m := r) (n := s) (y := n) (Int.isCoprime_iff_nat_coprime.mp cp) i
  fin_cases i <;> exact he eq

private def NoPrimitive (N p : ℕ) (d a e : ℤ) : Prop :=
  ∀ r s n : ZMod N, r.val % p ≠ 0 ∨ s.val % p ≠ 0 →
    n^2 ≠ form (a:ZMod N) e d r s

private theorem no_mod {N p : ℕ} [NeZero N] (hp : 1 < p) (hd : p ∣ N)
    {d a e : ℤ} (h : NoPrimitive N p d a e) : ¬ Quartic d a e := by
  rintro ⟨r,s,n,cp,eq⟩
  have hdiv (z : ℤ) (hz : (z : ZMod N).val % p = 0) : (p:ℤ) ∣ z := by
    apply Int.dvd_of_emod_eq_zero
    rw [← Int.emod_emod_of_dvd z (Int.natCast_dvd_natCast.mpr hd), ← ZMod.val_intCast (n := N) z]
    exact_mod_cast hz
  have prim : (r:ZMod N).val % p ≠ 0 ∨ (s:ZMod N).val % p ≠ 0 := by
    by_contra! h
    have hu := cp.isUnit_of_dvd' (hdiv r h.1) (hdiv s h.2)
    have hle := Int.le_of_dvd (by decide : (0:ℤ) < 1) (isUnit_iff_dvd_one.mp hu)
    omega
  apply h r s n prim
  have hz := congrArg (fun w : ℤ => (w:ZMod N)) eq
  change ((n^2:ℤ):ZMod N) = ((d*r^4+a*r^2*s^2+e*s^4:ℤ):ZMod N) at hz
  push_cast at hz
  exact hz

private theorem base_even (i : Fin 7) :
    ¬ Quartic (2*baseBad i) (-42961) ((14400*28561)/(2*baseBad i)) := by
  fin_cases i
  · exact no_mod (N := 9) (p := 3) (by decide) (by decide) (by unfold NoPrimitive; decide +kernel)
  · exact no_mod (N := 7) (p := 7) (by decide) (by decide) (by unfold NoPrimitive; decide +kernel)
  · exact no_mod (N := 7) (p := 7) (by decide) (by decide) (by unfold NoPrimitive; decide +kernel)
  · exact no_mod (N := 9) (p := 3) (by decide) (by decide) (by unfold NoPrimitive; decide +kernel)
  · exact no_mod (N := 9) (p := 3) (by decide) (by decide) (by unfold NoPrimitive; decide +kernel)
  · exact no_mod (N := 17) (p := 17) (by decide) (by decide) (by unfold NoPrimitive; decide +kernel)
  · exact no_mod (N := 9) (p := 3) (by decide) (by decide) (by unfold NoPrimitive; decide +kernel)

private theorem dual_negative (i : Fin 3) :
    ¬ Quartic (-dualBad i) 85922 (14161^2/(-dualBad i)) := by
  fin_cases i
  · exact no_mod (N := 5) (p := 5) (by decide) (by decide) (by unfold NoPrimitive; decide +kernel)
  · exact no_mod (N := 5) (p := 5) (by decide) (by decide) (by unfold NoPrimitive; decide +kernel)
  · exact no_mod (N := 13) (p := 13) (by decide) (by decide) (by unfold NoPrimitive; decide +kernel)

private theorem base_class {d : ℤ} (dp : 0 < d) (hs : Squarefree d) (hd : d ∣ 14400*28561)
    (hq : Quartic d (-42961) ((14400*28561)/d)) : d = 1 ∨ d = 2 := by
  have hd' : d ∣ 390 := (hs.dvd_pow_iff_dvd (by decide : (6:ℕ) ≠ 0)).mp
    (hd.trans (by decide : (14400*28561:ℤ) ∣ 390^6))
  have hb := Int.le_of_dvd (by decide : (0:ℤ) < 390) hd'
  let i : Fin 391 := ⟨d.toNat,by omega⟩
  have hi : (i.val:ℤ) = d := by dsimp [i]; omega
  have hl := base_list i
  dsimp only at hl
  rw [hi] at hl
  rcases hl hd' with h | h | ⟨j,rfl⟩ | ⟨j,rfl⟩
  · exact Or.inl h
  · exact Or.inr h
  · exact (base_odd j hq).elim
  · exact (base_even j hq).elim

private theorem dual_class {d : ℤ} (hs : Squarefree d) (hd : d ∣ 14161^2)
    (hq : Quartic d 85922 (14161^2/d)) : d = 1 ∨ d = -1 := by
  have hd' : d ∣ 119 := (hs.dvd_pow_iff_dvd (by decide : (4:ℕ) ≠ 0)).mp
    (hd.trans (by decide : (14161^2:ℤ) ∣ 119^4))
  have hnat : d.natAbs ∣ 119 := by simpa using Int.natAbs_dvd_natAbs.mpr hd'
  have hb := Nat.le_of_dvd (by decide : 0 < 119) hnat
  let i : Fin 239 := ⟨(d+119).toNat,by omega⟩
  have hi : (i.val:ℤ)-119 = d := by dsimp [i]; omega
  have hl := dual_list i
  dsimp only at hl
  rw [hi] at hl
  rcases hl hd' with h | h | ⟨j,rfl⟩ | ⟨j,rfl⟩
  · exact Or.inl h
  · exact Or.inr h
  · exact (dual_positive j hq).elim
  · exact (dual_negative j hq).elim

/-- On the fixed-offset model, a positive abscissa has square class 1 or 2. -/
theorem base_classes {x y : ℚ} (xp : 0 < x) (hy : fixedE x y) :
    IsSquare x ∨ ∃ t : ℚ, x = 2*t^2 := by
  unfold fixedE at hy
  obtain ⟨d,hs,hd,hq,t,ht⟩ :=
    quartic_of_point (a := -42961) (b := 14400*28561) xp.ne' (y := y)
      (by push_cast; linear_combination hy)
  have dp : 0 < d := by
    have dp' : 0 < (d:ℚ) := by
      by_contra! h
      rw [ht] at xp
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg t))) xp
    exact_mod_cast dp'
  rcases base_class dp hs hd hq with h | h
  · exact Or.inl ((isSquare_iff_exists_sq _).mpr ⟨t,by simpa [h] using ht⟩)
  · exact Or.inr ⟨t,by simpa [h] using ht⟩

/-- A nonzero abscissa on the companion model has square class 1 or minus 1. -/
theorem dual_classes {z w : ℚ} (hz : z ≠ 0) (hw : w^2=z*(z+2401)*(z+83521)) :
    ∃ t : ℚ, t ≠ 0 ∧ (z=t^2 ∨ z= -t^2) := by
  obtain ⟨d,hs,hd,hq,t,ht⟩ :=
    quartic_of_point (a := 85922) (b := 14161^2) hz (y := w)
      (by push_cast; linear_combination hw)
  refine ⟨t,fun h => hz (by simp [ht,h]),?_⟩
  rcases dual_class hs hd hq with h | h
  · exact Or.inl (by simpa [h] using ht)
  · exact Or.inr (by simpa [h] using ht)

#print axioms base_classes
#print axioms dual_classes

end MagicSquares.Witness.OffsetRatio.Fixed120
