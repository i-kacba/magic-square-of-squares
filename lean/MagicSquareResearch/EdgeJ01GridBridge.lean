import MagicSquareResearch.Corner195
import MagicSquareResearch.EdgeJ01FisherYanLocal

/-! Transport of the two opposite edge pairs of a magic square to the fixed
24/25 cover, and transport of a collision lift back to the original grid. -/

namespace MagicSquares.Witness.EdgeSieve.EdgeJ01FisherYan

open MagicSquareCenter MagicSquareCorner

/-- The uniform lift conclusion of `full_edge_from_classical_inputs`. -/
abbrev EdgeLiftCollision : Prop :=
  ∀ {v : ℚ}, -25 < v → v < 25 → SmoothEdge.SixSquares v → v^2 = 576

abbrev InRangeSixSquares (v : ℚ) : Prop :=
  -25 < v ∧ v < 25 ∧ SmoothEdge.SixSquares v

private theorem lift_neg {v : ℚ} (h : InRangeSixSquares v) : InRangeSixSquares (-v) := by
  obtain ⟨hl, hu, hs⟩ := h
  refine ⟨by linarith, by linarith, ?_⟩
  intro i
  fin_cases i
  · simpa [SmoothEdge.forms, sub_eq_add_neg] using hs 1
  · simpa [SmoothEdge.forms] using hs 0
  · simpa [SmoothEdge.forms, sub_eq_add_neg] using hs 3
  · simpa [SmoothEdge.forms] using hs 2
  · simpa [SmoothEdge.forms, sub_eq_add_neg] using hs 5
  · simpa [SmoothEdge.forms] using hs 4

private theorem box_neg_left {a b : ℚ} (h : Box a b) : Box (-a) b := by
  intro i j hi hi' hj hj'
  simpa using h (-i) j (by omega) (by omega) hj hj'

private theorem box_neg_right {a b : ℚ} (h : Box a b) : Box a (-b) := by
  intro i j hi hi' hj hj'
  simpa using h i (-j) hi hi' (by omega) (by omega)

private theorem lift_of_edge_sum {a b : ℚ} (box : Box a b) (edge : a+b = 24/25) :
    InRangeSixSquares (25*(a-b)) := by
  have ep : PosSq (1+(a-b)) := by
    simpa [sub_eq_add_neg, add_assoc] using box 1 (-1) (by decide) (by decide) (by decide) (by decide)
  have em : PosSq (1-(a-b)) := by
    simpa [sub_eq_add_neg, add_assoc, add_comm a, add_comm b] using
      box (-1) 1 (by decide) (by decide) (by decide) (by decide)
  have ap : PosSq (1+a) := by simpa using box 1 0 (by decide) (by decide) (by decide) (by decide)
  have am : PosSq (1-a) := by
    simpa [sub_eq_add_neg] using box (-1) 0 (by decide) (by decide) (by decide) (by decide)
  have bp : PosSq (1+b) := by simpa using box 0 1 (by decide) (by decide) (by decide) (by decide)
  have bm : PosSq (1-b) := by
    simpa [sub_eq_add_neg] using box 0 (-1) (by decide) (by decide) (by decide) (by decide)
  refine ⟨by linarith only [ep.1], by linarith only [em.1], ?_⟩
  have s25 : IsSquare (25 : ℚ) := ⟨5, by norm_num⟩
  have s100 : IsSquare (100 : ℚ) := ⟨10, by norm_num⟩
  intro i
  let v : ℚ := 25*(a-b)
  fin_cases i
  · change IsSquare (25+v)
    rw [show 25+v = 25*(1+(a-b)) by dsimp [v]; ring]
    exact s25.mul ep.2
  · change IsSquare (25-v)
    rw [show 25-v = 25*(1-(a-b)) by dsimp [v]; ring]
    exact s25.mul em.2
  · change IsSquare (2*(26+v))
    rw [show 2*(26+v) = 100*(1-b) by dsimp [v]; linarith only [edge]]
    exact s100.mul bm.2
  · change IsSquare (2*(26-v))
    rw [show 2*(26-v) = 100*(1-a) by dsimp [v]; linarith only [edge]]
    exact s100.mul am.2
  · change IsSquare (2*(74+v))
    rw [show 2*(74+v) = 100*(1+a) by dsimp [v]; linarith only [edge]]
    exact s100.mul ap.2
  · change IsSquare (2*(74-v))
    rw [show 2*(74-v) = 100*(1+b) by dsimp [v]; linarith only [edge]]
    exact s100.mul bp.2

private theorem lift_of_abs_edge_sum {a b : ℚ} (box : Box a b) (edge : |a+b| = 24/25) :
    InRangeSixSquares (25*(a-b)) := by
  rcases le_total 0 (a+b) with h | h
  · exact lift_of_edge_sum box (by simpa [abs_of_nonneg h] using edge)
  · have eq : -a + -b = 24/25 := by rw [abs_of_nonpos h] at edge; linarith
    have H := lift_neg (lift_of_edge_sum (box_neg_right (box_neg_left box)) eq)
    convert H using 1
    ring

/-- The other normalized edge offset, scaled by 25, lies in the open
interval and satisfies all six square conditions. Both signs of either
fixed edge are included. -/
theorem six_squares_of_centered_edge {e : ℕ} {a b : ℤ} (he : 0 < e)
    (sq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j)) :
    let A : ℚ := a/(e : ℚ)^2
    let B : ℚ := b/(e : ℚ)^2
    (|A+B| = 24/25 → InRangeSixSquares (25*(A-B))) ∧
    (|A-B| = 24/25 → InRangeSixSquares (25*(A+B))) := by
  dsimp only
  have box := box_of_grid he sq
  refine ⟨lift_of_abs_edge_sum box, fun h => ?_⟩
  simpa [sub_eq_add_neg] using
    lift_of_abs_edge_sum (box_neg_right box) (by simpa [sub_eq_add_neg] using h)

private theorem zero_corner_of_collision {a b : ℚ} (eq : (25*(a-b))^2 = 576)
    (edge : |a+b| = 24/25) : a = 0 ∨ b = 0 := by
  have h : (25*(a-b)-24)*(25*(a-b)+24) = 0 := by linear_combination eq
  rcases le_total 0 (a+b) with hs | hs
  · rw [abs_of_nonneg hs] at edge
    rcases mul_eq_zero.mp h with h | h
    · right; linarith
    · left; linarith
  · rw [abs_of_nonpos hs] at edge
    rcases mul_eq_zero.mp h with h | h
    · left; linarith
    · right; linarith

theorem centered_edge_excluded (lifts : EdgeLiftCollision) {e : ℕ} {a b : ℤ}
    (he : 0 < e) (inj : (grid ((e : ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j)) :
    let A : ℚ := a/(e : ℚ)^2
    let B : ℚ := b/(e : ℚ)^2
    ¬ (|A+B| = 24/25 ∨ |A-B| = 24/25) := by
  dsimp only
  intro edge
  obtain ⟨alongSum, alongDiff⟩ := six_squares_of_centered_edge he sq
  have hz : (a : ℚ)/(e : ℚ)^2 = 0 ∨ (b : ℚ)/(e : ℚ)^2 = 0 := by
    rcases edge with edge | edge
    · obtain ⟨lo, hi, hs⟩ := alongSum edge
      exact zero_corner_of_collision (lifts lo hi hs) edge
    · obtain ⟨lo, hi, hs⟩ := alongDiff edge
      have hh := zero_corner_of_collision (b := -((b : ℚ)/(e : ℚ)^2))
        (by simpa [sub_neg_eq_add] using lifts lo hi hs)
        (by simpa [sub_eq_add_neg] using edge)
      simpa using hh
  have en : (e : ℚ)^2 ≠ 0 := by positivity
  rcases hz with h | h
  · have h' : a = 0 := by exact_mod_cast (div_eq_zero_iff.mp h).resolve_right en
    have eq : grid ((e : ℤ)^2) a b 0 0 = grid ((e : ℤ)^2) a b 1 1 := by simp [grid, h']
    exact (by decide : (0 : Fin 3) ≠ 1) (inj eq).1
  · have h' : b = 0 := by exact_mod_cast (div_eq_zero_iff.mp h).resolve_right en
    have eq : grid ((e : ℤ)^2) a b 0 2 = grid ((e : ℤ)^2) a b 1 1 := by simp [grid, h']
    exact (by decide : (0 : Fin 3) ≠ 1) (inj eq).1

abbrev verticalEdge (g : Fin 3 → Fin 3 → ℕ) : ℚ :=
  ((g 2 1 : ℚ)-g 1 1)/g 1 1

abbrev horizontalEdge (g : Fin 3 → Fin 3 → ℕ) : ℚ :=
  ((g 1 2 : ℚ)-g 1 1)/g 1 1

private theorem centered_of_official_grid
    {g : Fin 3 → Fin 3 → ℕ} {t : ℕ}
    (sq : ∀ i j, 0 < g i j ∧ IsSquare (g i j))
    (row : ∀ i, ∑ j, g i j = t) (col : ∀ j, ∑ i, g i j = t)
    (diag : g 0 0 + g 1 1 + g 2 2 = t) (anti : g 0 2 + g 1 1 + g 2 0 = t) :
    ∃ (e : ℕ) (a b : ℤ), 0 < e ∧
      (∀ i j, (g i j : ℤ) = grid ((e : ℤ)^2) a b i j) ∧
      (∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j)) ∧
      verticalEdge g = a/(e : ℚ)^2 + b/(e : ℚ)^2 ∧
      horizontalEdge g = a/(e : ℚ)^2 - b/(e : ℚ)^2 := by
  let G (i j : Fin 3) : ℤ := g i j
  have hl : Lines G (t : ℤ) := by
    refine ⟨fun i => ?_, fun j => ?_, ?_, ?_⟩
    · dsimp [G]; exact_mod_cast row i
    · dsimp [G]; exact_mod_cast col j
    · dsimp [G]; exact_mod_cast diag
    · dsimp [G]; exact_mod_cast anti
  obtain ⟨e, he⟩ := (sq 1 1).2
  have hm : G 1 1 = (e : ℤ)^2 := by dsimp [G]; rw [he]; push_cast; ring
  have hepos : 0 < e := Nat.pos_of_ne_zero (fun hz => by simpa [he, hz] using (sq 1 1).1)
  obtain ⟨_, hg⟩ := (lines_iff _ _).mp hl
  let a := G 0 0 - G 1 1
  let b := G 0 2 - G 1 1
  change G = grid (G 1 1) a b at hg
  rw [hm] at hg
  have sg (i j : Fin 3) : PositiveSquare (grid ((e : ℤ)^2) a b i j) := by
    rw [← hg]
    obtain ⟨hp, n, hn⟩ := sq i j
    refine ⟨by dsimp [G]; exact_mod_cast hp, n, ?_⟩
    dsimp [G]; rw [hn]; push_cast; ring
  have heQ : (g 1 1 : ℚ) = (e : ℚ)^2 := by
    exact_mod_cast (show (g 1 1 : ℤ) = (e : ℤ)^2 from hm)
  have es : (g 2 1 : ℚ) = (e : ℚ)^2 + (a : ℚ) + (b : ℚ) := by
    exact_mod_cast (show (g 2 1 : ℤ) = (e : ℤ)^2 + a + b from by
      simpa [G, grid] using congrFun (congrFun hg 2) 1)
  have ed : (g 1 2 : ℚ) = (e : ℚ)^2 + (a : ℚ) - (b : ℚ) := by
    exact_mod_cast (show (g 1 2 : ℤ) = (e : ℤ)^2 + a - b from by
      simpa [G, grid] using congrFun (congrFun hg 1) 2)
  refine ⟨e, a, b, hepos, fun i j => congrFun (congrFun hg i) j, sg, ?_, ?_⟩
  · unfold verticalEdge
    rw [es, heQ]
    ring
  · unfold horizontalEdge
    rw [ed, heQ]
    ring

/-- The nonfixed edge of an official square gives the six tested values. -/
theorem six_squares_of_official_edge
    {g : Fin 3 → Fin 3 → ℕ} {t : ℕ}
    (sq : ∀ i j, 0 < g i j ∧ IsSquare (g i j))
    (row : ∀ i, ∑ j, g i j = t) (col : ∀ j, ∑ i, g i j = t)
    (diag : g 0 0 + g 1 1 + g 2 2 = t) (anti : g 0 2 + g 1 1 + g 2 0 = t) :
    (|verticalEdge g| = 24/25 → InRangeSixSquares (25*horizontalEdge g)) ∧
    (|horizontalEdge g| = 24/25 → InRangeSixSquares (25*verticalEdge g)) := by
  obtain ⟨_, _, _, he, _, hs, ev, eh⟩ := centered_of_official_grid sq row col diag anti
  rw [ev, eh]
  exact six_squares_of_centered_edge he hs

/-- A witness in the official natural-number formulation cannot have
normalized offset ±24/25 at either pair of opposite edge cells. -/
theorem official_edge_excluded (lifts : EdgeLiftCollision)
    {g : Fin 3 → Fin 3 → ℕ} {t : ℕ} (inj : g.Injective2)
    (sq : ∀ i j, 0 < g i j ∧ IsSquare (g i j))
    (row : ∀ i, ∑ j, g i j = t) (col : ∀ j, ∑ i, g i j = t)
    (diag : g 0 0 + g 1 1 + g 2 2 = t) (anti : g 0 2 + g 1 1 + g 2 0 = t) :
    ¬ (|verticalEdge g| = 24/25 ∨ |horizontalEdge g| = 24/25) := by
  obtain ⟨e, a, b, he, hg, hs, ev, eh⟩ := centered_of_official_grid sq row col diag anti
  have ig : (grid ((e : ℤ)^2) a b).Injective2 := by
    intro i k j l eq
    rw [← hg, ← hg] at eq
    exact inj (by exact_mod_cast eq)
  rw [ev, eh]
  exact centered_edge_excluded lifts he ig hs

#print axioms six_squares_of_centered_edge
#print axioms six_squares_of_official_edge
#print axioms centered_edge_excluded
#print axioms official_edge_excluded

end MagicSquares.Witness.EdgeSieve.EdgeJ01FisherYan
