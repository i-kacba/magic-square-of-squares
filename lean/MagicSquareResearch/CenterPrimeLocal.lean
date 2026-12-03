import MagicSquareResearch.Offsets
import MagicSquareResearch.Primitive
import MagicSquareResearch.EdgeDenominatorTestsPadic
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-! Local square-valued models at a prescribed center root and its prime divisors. -/

namespace MagicSquareCenter.PrimeSlopes

/-- An integer magic grid with the indicated center and offsets, square at the
prime divisors of the center root and at 2. -/
structure LocalGrid (e B : ℕ) : Prop where
  lower : 3 ≤ B
  upper : B ≤ e + 2
  positive : ∀ i j, 0 < grid ((e : ℤ)^2) 16 (16 * (B : ℤ)) i j
  distinct : (grid ((e : ℤ)^2) 16 (16 * (B : ℤ))).Injective2
  lines : Lines (grid ((e : ℤ)^2) 16 (16 * (B : ℤ))) (3 * (e : ℤ)^2)
  primitive : Primitive (grid ((e : ℤ)^2) 16 (16 * (B : ℤ)))
  coprime : ∀ k, (directions 16 (16 * (B : ℤ)) k).natAbs.Coprime e
  square_odd : ∀ (p : ℕ) [Fact p.Prime], p ∣ e → ∀ i j,
    IsSquare (↑(grid ((e : ℤ)^2) 16 (16 * (B : ℤ)) i j) : ℤ_[p])
  square_two : ∀ i j,
    IsSquare (↑(grid ((e : ℤ)^2) 16 (16 * (B : ℤ)) i j) : ℤ_[2])

private theorem bounded_crt {e : ℕ} (t : ∀ p ∈ e.primeFactors, ZMod p) (he : 0 < e) :
    ∃ B : ℕ, 3 ≤ B ∧ B ≤ e + 2 ∧ ∀ p (hp : p ∈ e.primeFactors), (B : ZMod p) = t p hp := by
  classical
  let a (p : ℕ) := if hp : p ∈ e.primeFactors then (t p hp - 3).val else 0
  have hn (p : ℕ) (hp : p ∈ e.primeFactors) : id p ≠ 0 :=
    (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hpw : Set.Pairwise (↑e.primeFactors : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro p hp q hq hne
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hne
  let x := Nat.chineseRemainderOfFinset a id e.primeFactors hn hpw
  have hx : (x : ℕ) < e := by
    apply (Nat.chineseRemainderOfFinset_lt_prod a id hn hpw).trans_le
    exact Nat.le_of_dvd he (Nat.prod_primeFactors_dvd e)
  refine ⟨(x : ℕ) + 3, by omega, by omega, ?_⟩
  intro p hp
  let _ : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  have h := (ZMod.natCast_eq_natCast_iff x (a p) p).mpr (x.property p hp)
  rw [show a p = (t p hp - 3).val from dif_pos hp, ZMod.natCast_zmod_val] at h
  rw [Nat.cast_add, h]
  simp

open Polynomial in
private theorem dyadic_square {e : ℕ} (hodd : ¬ 2 ∣ e) (u : ℤ) :
    IsSquare (((e : ℤ)^2 + 16 * u : ℤ) : ℤ_[2]) := by
  let x : ℤ_[2] := e
  let c : ℤ_[2] := x^2 + 16 * (u : ℤ_[2])
  let f : Polynomial ℤ_[2] := X^2 - C c
  have hn : ‖x‖ = 1 := PadicInt.norm_natCast_eq_one_iff.mpr
    (Nat.prime_two.coprime_iff_not_dvd.mpr hodd)
  have heval (a : ℤ_[2]) : f.aeval a = a^2 - c := by simp [f]
  have hder : f.derivative.aeval x = 2 * x := by simp [f, derivative_pow]
  have htwo : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := PadicInt.norm_p (p := 2)
  have hsmall : ‖f.aeval x‖ < ‖f.derivative.aeval x‖ ^ 2 := by
    rw [heval, hder, show x^2 - c = -((2 : ℤ_[2])^4 * (u : ℤ_[2])) by dsimp [c]; ring,
      norm_neg, norm_mul, norm_mul, norm_pow, hn, htwo, mul_one]
    have h := PadicInt.norm_le_one (u : ℤ_[2])
    norm_num at *
    linarith
  obtain ⟨r, hr, _⟩ := hensels_lemma hsmall
  rw [heval, sub_eq_zero] at hr
  apply (isSquare_iff_exists_sq _).mpr
  exact ⟨r, by simpa [c, x] using hr.symm⟩

private theorem scale_direction (B : ℕ) (k : Fin 4) :
    directions 16 (16 * (B : ℤ)) k = 16 * directions 1 (B : ℤ) k := by
  fin_cases k <;> simp [directions] <;> ring

private theorem cell_direction (B : ℕ) (i j : Fin 3) :
    grid 0 1 (B : ℤ) i j = 0 ∨
      ∃ k, grid 0 1 (B : ℤ) i j = directions 1 B k ∨
        grid 0 1 (B : ℤ) i j = -directions 1 B k := by
  fin_cases i <;> fin_cases j
  · exact Or.inr ⟨0, Or.inl (by simp [grid, directions])⟩
  · exact Or.inr ⟨2, Or.inr (by simp [grid, directions]; ring)⟩
  · exact Or.inr ⟨1, Or.inl (by simp [grid, directions])⟩
  · exact Or.inr ⟨3, Or.inr (by simp [grid, directions]; ring)⟩
  · exact Or.inl (by simp [grid])
  · exact Or.inr ⟨3, Or.inl (by simp [grid, directions])⟩
  · exact Or.inr ⟨1, Or.inr (by simp [grid, directions])⟩
  · exact Or.inr ⟨2, Or.inl (by simp [grid, directions])⟩
  · exact Or.inr ⟨0, Or.inr (by simp [grid, directions])⟩

/-- Given unit-square directions at all prime divisors of the center root,
choose one bounded integer slope whose grid is square at those primes and at 2. -/
theorem exists_local_grid_of_directions {e : ℕ} (he : 1 < e)
    (hpr : ∀ p ∈ e.primeFactors, p % 4 = 1 ∧ 29 ≤ p)
    (hdir : ∀ p ∈ e.primeFactors, ∃ t : ZMod p,
      (IsSquare t ∧ t ≠ 0) ∧ (IsSquare (t - 1) ∧ t - 1 ≠ 0) ∧
        (IsSquare (t + 1) ∧ t + 1 ≠ 0)) :
    ∃ B : ℕ, LocalGrid e B := by
  classical
  have he0 : 0 < e := by omega
  have he29 : 29 ≤ e := by
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show e ≠ 1 by omega)
    exact (hpr p (hp.mem_primeFactors hd he0.ne')).2.trans (Nat.le_of_dvd he0 hd)
  have hodd : ¬ 2 ∣ e := by
    intro hd
    have h := (hpr 2 (Nat.prime_two.mem_primeFactors hd he0.ne')).2
    omega
  choose t ht using hdir
  obtain ⟨B, hlo, hhi, hB⟩ := bounded_crt t he0
  let g := grid ((e : ℤ)^2) 16 (16 * (B : ℤ))
  let u := grid 0 1 (B : ℤ)
  have cells (i j : Fin 3) : g i j = (e : ℤ)^2 + 16 * u i j := by
    fin_cases i <;> fin_cases j <;> simp [g, u, grid] <;> ring
  have hlo' : 3 ≤ (B : ℤ) := by exact_mod_cast hlo
  have hhi' : (B : ℤ) ≤ (e : ℤ) + 2 := by exact_mod_cast hhi
  have he29' : 29 ≤ (e : ℤ) := by exact_mod_cast he29
  have hbound : 16 * ((e : ℤ) + 3) < (e : ℤ)^2 := by
    have hm := mul_nonneg (show 0 ≤ (e : ℤ) - 29 by omega) (show 0 ≤ (e : ℤ) by omega)
    nlinarith
  have hpositive (i j : Fin 3) : 0 < g i j := by
    rw [cells]
    fin_cases i <;> fin_cases j <;> simp [u, grid] <;> omega
  have hdistinct : g.Injective2 := by
    intro i k j l heq
    rw [cells, cells] at heq
    have hu : u i j = u k l := by omega
    fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;>
      simp [u, grid] at hu ⊢ <;> omega
  have hne2 {p : ℕ} (hp : p ∈ e.primeFactors) : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
    have hlarge := (hpr p hp).2
    omega
  have hneg {p : ℕ} [Fact p.Prime] (hp : p ∈ e.primeFactors) : IsSquare (-1 : ZMod p) :=
    FiniteField.isSquare_neg_one_iff.mpr (by rw [ZMod.card, (hpr p hp).1]; decide)
  have hunit {p : ℕ} [Fact p.Prime] (hp : p ∈ e.primeFactors) (k : Fin 4) :
      IsSquare (↑(directions 1 B k) : ZMod p) ∧ (↑(directions 1 B k) : ZMod p) ≠ 0 := by
    obtain ⟨h0, hm, ha⟩ := ht p hp
    have hm' : IsSquare (1 - t p hp) ∧ 1 - t p hp ≠ 0 := by
      rw [show 1 - t p hp = -(t p hp - 1) by ring]
      exact ⟨by simpa only [neg_one_mul] using (hneg hp).mul hm.1, neg_ne_zero.mpr hm.2⟩
    fin_cases k
    · simp [directions]
    · simpa [directions, hB p hp] using h0
    · simpa [directions, hB p hp, add_comm] using ha
    · simpa [directions, hB p hp] using hm'
  have hscale {p : ℕ} [Fact p.Prime] (hp : p ∈ e.primeFactors) :
      IsSquare (16 : ZMod p) ∧ (16 : ZMod p) ≠ 0 := by
    constructor
    · rw [show (16 : ZMod p) = 4^2 by norm_num]
      exact IsSquare.sq _
    · rw [show (16 : ZMod p) = 2^4 by norm_num]
      exact pow_ne_zero _ (hne2 hp)
  have hcop (k : Fin 4) : (directions 16 (16 * (B : ℤ)) k).natAbs.Coprime e := by
    by_contra hn
    obtain ⟨p, hprime, hd, hediv⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    let _ : Fact p.Prime := ⟨hprime⟩
    have hp := hprime.mem_primeFactors hediv he0.ne'
    have hz : (↑(directions 16 (16 * (B : ℤ)) k) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
        (Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast] using hd))
    rw [scale_direction, Int.cast_mul] at hz
    exact (mul_ne_zero (hscale hp).2 (hunit hp k).2) (by simpa only [Int.cast_ofNat] using hz)
  have hprim : Primitive g := by
    intro p hp hall
    have hc : (p : ℤ) ∣ (e : ℤ)^2 := by simpa [g, grid] using hall 1 1
    have pe : p ∣ e := hp.dvd_of_dvd_pow (by exact_mod_cast hc : p ∣ e^2)
    have h16 : (p : ℤ) ∣ 16 := by simpa [g, grid] using dvd_sub (hall 0 0) hc
    have cop : (16 : ℕ).Coprime e := (Nat.prime_two.coprime_iff_not_dvd.mpr hodd).pow_left 4
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, by exact_mod_cast h16, pe⟩) cop
  refine ⟨B, ⟨hlo, hhi, hpositive, hdistinct, grid_lines _ _ _, hprim, hcop, ?_, ?_⟩⟩
  · intro p inst pe i j
    have hp := (Fact.out : p.Prime).mem_primeFactors pe he0.ne'
    have hz : (e : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff e p).mpr pe
    have hlift (v : ℤ) (hv : IsSquare (v : ZMod p)) (hnz : (v : ZMod p) ≠ 0) :
        IsSquare (((e : ℤ)^2 + 16 * v : ℤ) : ℤ_[p]) := by
      have red : PadicInt.toZMod (((e : ℤ)^2 + 16 * v : ℤ) : ℤ_[p]) = 16 * (v : ZMod p) := by
        simp [hz, map_ofNat]
      apply (MagicSquares.Witness.EdgeSieve.edge_unit_square_iff (hne2 hp)
        (by rw [red]; exact mul_ne_zero (hscale hp).2 hnz)).mpr
      rw [red]
      exact (hscale hp).1.mul hv
    change IsSquare (↑(g i j) : ℤ_[p])
    rw [cells]
    rcases cell_direction B i j with hu | ⟨k, hu | hu⟩
    · rw [show u i j = 0 from hu]
      simpa using IsSquare.sq (e : ℤ_[p])
    · rw [show u i j = directions 1 B k from hu]
      exact hlift _ (hunit hp k).1 (hunit hp k).2
    · rw [show u i j = -directions 1 B k from hu]
      have h := hunit hp k
      apply hlift
      · simpa only [Int.cast_neg, neg_one_mul] using (hneg hp).mul h.1
      · simpa only [Int.cast_neg] using neg_ne_zero.mpr h.2
  · intro i j
    change IsSquare (↑(g i j) : ℤ_[2])
    rw [cells]
    exact dyadic_square hodd (u i j)

end MagicSquareCenter.PrimeSlopes
