import MagicSquareResearch.Primitive
import Mathlib.NumberTheory.Padics.Hensel

/-! Local square points at every fixed nondegenerate slope. The same positive
integer grid works at every prime in any prescribed finite set. -/

namespace MagicSquareCenter

open Polynomial

theorem padic_square_near_one (p : ℕ) [Fact p.Prime] (t : ℤ_[p]) :
    IsSquare (1 + 4*(p : ℤ_[p])*t) := by
  let c : ℤ_[p] := 1 + 4*(p : ℤ_[p])*t
  let F : Polynomial ℤ_[p] := X^2 - C c
  have E (z : ℤ_[p]) : F.aeval z = z^2-c := by simp [F]
  have D : F.derivative.aeval (1 : ℤ_[p]) = 2 := by simp [F,derivative_pow]
  have hl : ‖(p : ℤ_[p])*t‖ < 1 := by
    rw [norm_mul]
    have hn := PadicInt.norm_le_one t
    have hp : ‖(p : ℤ_[p])‖ < 1 := PadicInt.norm_natCast_lt_one_iff.mpr (dvd_refl _)
    calc ‖(p : ℤ_[p])‖ * ‖t‖ ≤ ‖(p : ℤ_[p])‖ * 1 := mul_le_mul_of_nonneg_left hn (norm_nonneg _)
         _ < 1 := by simpa using hp
  have htwo : 0 < ‖(2 : ℤ_[p])‖ := norm_pos_iff.mpr (by norm_num)
  have hnorm : ‖F.aeval (1 : ℤ_[p])‖ < ‖F.derivative.aeval (1 : ℤ_[p])‖^2 := by
    rw [D,E,show (1 : ℤ_[p])^2-c = -((2 : ℤ_[p])^2*((p : ℤ_[p])*t)) by dsimp [c]; ring,
      norm_neg,norm_mul,norm_pow]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hl (sq_pos_of_pos htwo)
  obtain ⟨z,hz,_⟩ := hensels_lemma hnorm
  refine ⟨z,?_⟩
  rw [E,sub_eq_zero] at hz
  simpa [c,pow_two] using hz.symm

/-- At fixed integer direction (a,b), the constructed grid has square center,
all eight exact integer line sums, nine positive distinct integer entries,
and each entry is a square in every p-adic integer ring for p dividing N.
The hypothesis on grid 0 a b excludes precisely the directions with collisions. -/
theorem fixed_slope_local_models {a b : ℤ} (shape : (grid 0 a b).Injective2)
    {N : ℕ} (hN : 0 < N) (B : ℕ) :
    ∃ e : ℕ, B < e ∧
      let g := grid ((e : ℤ)^2) (4*(N : ℤ)*a) (4*(N : ℤ)*b)
      g.Injective2 ∧ Lines g (3*(e : ℤ)^2) ∧ (∀ i j, 0 < g i j) ∧
      (IsCoprime a b → Primitive g) ∧
      ∀ (p : ℕ) [_hp : Fact p.Prime], p ∣ N → ∀ i j, IsSquare ((g i j : ℤ) : ℤ_[p]) := by
  let S := a.natAbs + b.natAbs + B
  let e := 1+4*N*S
  let k : ℤ := 4*N
  have he : 0 < e := by dsimp [e]; omega
  have hk : 0 < k := by dsimp [k]; positivity
  have heq : (e : ℤ) = 1+k*(S : ℤ) := by simp [e,k]
  have cells (i j : Fin 3) : grid ((e : ℤ)^2) (k*a) (k*b) i j =
      (e : ℤ)^2 + k*grid 0 a b i j := by
    fin_cases i <;> fin_cases j <;> simp [grid] <;> ring
  have leBS : B ≤ S := by dsimp [S]; omega
  have leK : 1 ≤ 4*N := by omega
  have heB : B < e := by
    have H := Nat.mul_le_mul_right S leK
    dsimp [e]; omega
  refine ⟨e,heB,?_,grid_lines _ _ _,?_,?_,?_⟩
  · intro i j l m hh
    change grid _ (k*a) (k*b) i l = grid _ (k*a) (k*b) j m at hh
    rw [cells,cells] at hh
    exact shape (mul_left_cancel₀ hk.ne' (add_left_cancel hh))
  · intro i j
    rw [cells]
    have hlow : -(S : ℤ) ≤ grid 0 a b i j := by
      have h₁ := le_abs_self a
      have h₂ := neg_le_abs a
      have h₃ := le_abs_self b
      have h₄ := neg_le_abs b
      fin_cases i <;> fin_cases j <;> simp [S,grid] <;> omega
    have mul := mul_le_mul_of_nonneg_left hlow hk.le
    have eint : 1 ≤ (e : ℤ) := by exact_mod_cast he
    nlinarith [mul_nonneg (show 0 ≤ (e : ℤ) by omega) (show 0 ≤ (e : ℤ)-1 by omega)]
  · intro cop p hp hcommon
    obtain ⟨u,v,H⟩ := cop
    have pc : (p : ℤ) ∣ (e : ℤ)^2 := by simpa [grid] using hcommon 1 1
    have pa : (p : ℤ) ∣ k*a := by
      have h := dvd_sub (hcommon 0 0) pc
      change (p : ℤ) ∣ ((e : ℤ)^2+k*a) - (e : ℤ)^2 at h
      simpa using h
    have pb : (p : ℤ) ∣ k*b := by
      have h := dvd_sub (hcommon 0 2) pc
      change (p : ℤ) ∣ ((e : ℤ)^2+k*b) - (e : ℤ)^2 at h
      simpa using h
    have P := Nat.prime_iff_prime_int.mp hp
    have notOne : ¬ (p : ℤ) ∣ 1 := by exact_mod_cast hp.not_dvd_one
    have pk : ¬ (p : ℤ) ∣ k := by
      intro h
      have hh := dvd_mul_of_dvd_left h ((S : ℤ)*(2+k*(S : ℤ)))
      apply notOne
      rw [show (1 : ℤ) = (e : ℤ)^2-k*((S : ℤ)*(2+k*(S : ℤ))) by rw [heq]; ring]
      exact dvd_sub pc hh
    apply notOne
    rw [← H]
    exact dvd_add (dvd_mul_of_dvd_right ((P.dvd_or_dvd pa).resolve_left pk) _) (dvd_mul_of_dvd_right ((P.dvd_or_dvd pb).resolve_left pk) _)
  · intro p inst hd i j
    obtain ⟨q,hq⟩ := hd
    let T : ℤ := (q : ℤ) * ((S : ℤ)*(2+k*(S : ℤ)) + grid 0 a b i j)
    have hval : grid ((e : ℤ)^2) (k*a) (k*b) i j = 1+4*(p : ℤ)*T := by
      rw [cells,heq]
      dsimp [T,k]
      rw [hq]
      push_cast
      ring
    change IsSquare ((grid ((e : ℤ)^2) (k*a) (k*b) i j : ℤ) : ℤ_[p])
    rw [hval]
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_one,Int.cast_ofNat,Int.cast_natCast] using
      padic_square_near_one p (T : ℤ_[p])

theorem fixed_slope_finite_places {a b : ℤ} (shape : (grid 0 a b).Injective2)
    {N : ℕ} (hN : 0 < N) :
    ∃ e : ℕ, 0 < e ∧
      let g := grid ((e : ℤ)^2) (4*(N : ℤ)*a) (4*(N : ℤ)*b)
      g.Injective2 ∧ Lines g (3*(e : ℤ)^2) ∧ (∀ i j, 0 < g i j) ∧
      ∀ (p : ℕ) [_hp : Fact p.Prime], p ∣ N → ∀ i j, IsSquare ((g i j : ℤ) : ℤ_[p]) := by
  obtain ⟨e,he,inj,lines,pos,_,loc⟩ := fixed_slope_local_models shape hN 0
  exact ⟨e,he,inj,lines,pos,loc⟩

#print axioms fixed_slope_local_models
#print axioms padic_square_near_one
#print axioms fixed_slope_finite_places

end MagicSquareCenter
