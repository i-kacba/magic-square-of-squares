import MagicSquareResearch.SlopeCurves
import MagicSquareResearch.LocalSlope

/-! Prime support and height of a slope extracted from an admissible center. -/

namespace MagicSquareSlope

open MagicSquareCenter

theorem odd_dvd_first_den_iff {p A C : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (ha : 0 < A) (hc : 0 < C) (cop : A.Coprime C) :
    p ∣ (jOne A C).den ↔ p ∣ A*C*(A+C) := by
  let D := A*C*(A+C)
  have f := slope_den_formula ha hc cop
  change (jOne A C).den = D^2 / Nat.gcd 256 (D^2) at f
  have eq : (jOne A C).den * Nat.gcd 256 (D^2) = D^2 := by
    rw [f,Nat.div_mul_cancel (Nat.gcd_dvd_right ..)]
  have not_gcd : ¬p ∣ Nat.gcd 256 (D^2) := by
    intro k
    have r : p ∣ 2^8 := k.trans (Nat.gcd_dvd_left 256 (D^2))
    exact ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow r)).elim
      hp.ne_one ho
  constructor
  · intro h
    apply hp.dvd_of_dvd_pow (n := 2)
    change p ∣ D^2
    rw [← eq]
    exact h.trans (dvd_mul_right ..)
  · intro h
    have r := h.trans (dvd_pow_self _ (by decide : 2 ≠ 0))
    change p ∣ D^2 at r
    rw [← eq] at r
    exact (hp.dvd_mul.mp r).resolve_right not_gcd

private theorem complementary_den_coprime (x y : ℚ)
    (h : (x-1728)*(y-1728) = 1728^2) : x.den.Coprime y.den := by
  have eq : x*y = 1728*(x+y) := by linear_combination h
  have nums : x.num*y.num = 1728*(x.num*(y.den:ℤ)+y.num*(x.den:ℤ)) := by
    have ex : (x.num:ℚ) = x*x.den := (div_eq_iff (by exact_mod_cast x.den_nz)).mp x.num_div_den
    have ey : (y.num:ℚ) = y*y.den := (div_eq_iff (by exact_mod_cast y.den_nz)).mp y.num_div_den
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [ex,ey]
    linear_combination (x.den:ℚ)*y.den*eq
  apply Nat.coprime_of_dvd'
  intro p hp hx hy
  let _ : Fact p.Prime := ⟨hp⟩
  have nonzero (v : ℚ) (dv : p ∣ v.den) : (v.num:ZMod p) ≠ 0 := by
    intro z
    have r := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp z
    have d : p ∣ v.num.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr r
    exact hp.not_dvd_one (v.reduced.gcd_eq_one ▸ Nat.dvd_gcd d dv)
  have eqp := congrArg (fun z : ℤ => (z:ZMod p)) nums
  push_cast at eqp
  rw [(ZMod.natCast_eq_zero_iff ..).mpr hx,(ZMod.natCast_eq_zero_iff ..).mpr hy] at eqp
  exact False.elim ((mul_ne_zero (nonzero x hx) (nonzero y hy)) (by simpa using eqp))

theorem admissible_slope_profile {e : ℕ} (ad : AdmissibleCenter e) :
    ∃ (g A C : ℕ), 0 < g ∧ 0 < A ∧ 0 < C ∧ A.Coprime C ∧ A ≠ C ∧
      let a : ℤ := (g:ℤ)*A
      let b : ℤ := (g:ℤ)*(A+C)
      let m : ℤ := (e:ℤ)^2
      squareTriple a b m ∧ squareTriple (a+b) (2*a-b) (m-a) ∧
      (jOne A C).den.Coprime (jTwo A C).den ∧
      (A+C)^2*(A+C-1)^2 ≤ 256*(jOne A C).den ∧
      ∃ p, p.Prime ∧ p ≠ 2 ∧ p ∣ (jOne A C).den ∧ ¬p ∣ (jTwo A C).den := by
  obtain ⟨g,A,C,hg,ha,hc,cop,ne,first,second⟩ := normalized_slope_points ad
  have h₁ : dOne (A:ℚ) C ≠ 0 := by unfold dOne; positivity
  have h₂ : dTwo (A:ℚ) C ≠ 0 := by
    unfold dTwo
    exact mul_ne_zero (mul_ne_zero (by positivity) (sub_ne_zero.mpr (by exact_mod_cast ne)))
      (by positivity)
  have j := (slope_j_invariants 1 A C one_ne_zero h₁ h₂).2.2
  exact ⟨g,A,C,hg,ha,hc,cop,ne,first,second,
    complementary_den_coprime _ _ j,slope_denominator_height ha hc cop,
    slope_separating_prime ha hc cop ne⟩

/-- Every odd prime can occur in the denominator even if all the prescribed
local square conditions and integer primitivity hold simultaneously. -/
theorem local_models_with_den_prime {p N : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (hN : 0 < N) (bound : ℕ) :
    p ∣ (jOne 1 p).den ∧ ∃ e : ℕ, bound < e ∧
      let g := grid ((e:ℤ)^2) (4*(N:ℤ)) (4*(N:ℤ)*(1+(p:ℤ)))
      g.Injective2 ∧ Lines g (3*(e:ℤ)^2) ∧ (∀ i j, 0 < g i j) ∧ Primitive g ∧
      ∀ (q : ℕ) [_hq : Fact q.Prime], q ∣ N → ∀ i j, IsSquare ((g i j : ℤ) : ℤ_[q]) := by
  have pp := hp.two_le
  have pp' : 3 ≤ (p:ℤ) := by omega
  have shape : (grid 0 1 (1+(p:ℤ))).Injective2 := by
    intro i j k l eq
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [grid] at eq ⊢ <;> omega
  refine ⟨?_,?_⟩
  · have d : p ∣ 1*p*(1+p) := by simp
    simpa using (odd_dvd_first_den_iff hp ho (A:=1) (by decide) hp.pos (by simp)).mpr d
  · obtain ⟨e,he,inj,lines,pos,prim,loc⟩ := fixed_slope_local_models shape hN bound
    have pr := prim ⟨1,0,by ring⟩
    exact ⟨e,he,by simpa only [mul_one] using inj,by simpa only [mul_one] using lines,
      by simpa only [mul_one] using pos,by simpa only [mul_one] using pr,
      by simpa only [mul_one] using loc⟩

#print axioms local_models_with_den_prime

#print axioms odd_dvd_first_den_iff
#print axioms admissible_slope_profile

end MagicSquareSlope
