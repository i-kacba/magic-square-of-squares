import MagicSquareResearch.OffsetBound
import MagicSquareResearch.LocalSlope

/-! Any fixed collection of local square tests admits primitive grids whose
four normalized offset numerators all contain a prescribed prime. -/

namespace MagicSquareOffsetBound

open MagicSquareCenter

private theorem prime_persists {p e : ℕ} {d : ℤ} (he : 0<e) (hp : p.Prime)
    (pe : ¬p ∣ e) (pd : (p:ℤ) ∣ d) :
    p ∣ |normalizedCorner e d|.num.natAbs := by
  let w := normalizedCorner e d
  have eq : w.num*(e:ℤ)^2 = d*(w.den:ℤ) := by
    have h : (w.num:ℚ)/w.den = (d:ℚ)/(e:ℚ)^2 := w.num_div_den
    exact_mod_cast (div_eq_div_iff (by exact_mod_cast w.den_nz) (by positivity)).mp h
  have k := pd.trans (dvd_mul_right d (w.den:ℤ))
  rw [← eq] at k
  have pn : (p:ℤ) ∣ w.num := ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd k).resolve_right (by
    intro h
    apply pe
    apply hp.dvd_of_dvd_pow (n:=2)
    exact_mod_cast h)
  have dn : p ∣ w.num.natAbs := by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr pn
  change p ∣ |w|.num.natAbs
  rcases le_total 0 w with h | h
  · simpa only [abs_of_nonneg h] using dn
  · simpa [abs_of_nonpos h] using dn

theorem arbitrary_common_numerator_prime {p N : ℕ} (hp : p.Prime) (hN : 0<N) (B : ℕ) :
    ∃ e : ℕ, B<e ∧
      let k : ℤ := 4*((N*p:ℕ):ℤ)
      let g := grid ((e:ℤ)^2) k (k*11)
      g.Injective2 ∧ Lines g (3*(e:ℤ)^2) ∧ (∀ i j, 0<g i j) ∧ Primitive g ∧
      (∀ (q : ℕ) [_hq : Fact q.Prime], q ∣ N*p → ∀ i j, IsSquare ((g i j:ℤ):ℤ_[q])) ∧
      ∀ i : Fin 4, p ∣ |normalizedCorner e (directions k (k*11) i)|.num.natAbs := by
  have shape : (grid 0 1 11).Injective2 := by
    unfold Function.Injective2
    decide
  obtain ⟨e,he,inj,lines,pos,prim,loc⟩ :=
    fixed_slope_local_models shape (Nat.mul_pos hN hp.pos) B
  let k : ℤ := 4*((N*p:ℕ):ℤ)
  have pr : Primitive (grid ((e:ℤ)^2) k (k*11)) := by
    simpa only [mul_one] using prim ⟨1,0,by ring⟩
  have dk : (p:ℤ) ∣ k := by
    dsimp [k]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have dk' := dvd_mul_of_dvd_left dk (11:ℤ)
  have pe : ¬p ∣ e := fun h => primitive_center_prime_not_dvd_both_offsets pr hp h ⟨dk,dk'⟩
  refine ⟨e,he,by simpa only [mul_one] using inj,by simpa only [mul_one] using lines,
    by simpa only [mul_one] using pos,pr,by simpa only [mul_one] using loc,?_⟩
  intro i
  apply prime_persists (by omega) hp pe
  change (p:ℤ) ∣ directions k (k*11) i
  fin_cases i
  exacts [dk,dk',dvd_add dk dk',dvd_sub dk dk']

#print axioms arbitrary_common_numerator_prime

end MagicSquareOffsetBound
