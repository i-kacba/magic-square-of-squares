import MagicSquareResearch.Center
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! A fourth finite difference of the nine positive square roots. -/

namespace MagicSquareCenter.Archimedean

private noncomputable def fd : List ℝ → (ℝ → ℝ) → ℝ → ℝ
  | [], f, x => f x
  | h :: hs, f, x => fd hs f (x+h) - fd hs f x

private theorem fd_scalar (hs : List ℝ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    fd hs (fun t => c*f t) x = c*fd hs f x := by
  induction hs generalizing x with
  | nil => rfl
  | cons h hs ih => simp only [fd, ih]; ring

set_option backward.isDefEq.respectTransparency false in
private theorem fd_deriv (hs : List ℝ) (hh : ∀ h ∈ hs, 0 < h)
    {f g : ℝ → ℝ} (hf : ∀ x > 0, HasDerivAt f (g x) x)
    {x : ℝ} (hx : 0 < x) : HasDerivAt (fd hs f) (fd hs g x) x := by
  induction hs generalizing x with
  | nil => exact hf x hx
  | cons a rest ih =>
    have ha := hh a (by simp)
    have hr : ∀ h ∈ rest, 0 < h := fun h hin => hh h (by simp [hin])
    have hs := (ih hr (show 0 < x+a by linarith)).comp x ((hasDerivAt_id x).add_const a)
    simpa [fd, Function.comp_def, Pi.sub_def] using hs.sub (ih hr hx)

private theorem step_pow (hs : List ℝ) (hh : ∀ h ∈ hs, 0 < h)
    (r : ℝ) {x h : ℝ} (hx : 0 < x) (hp : 0 < h) :
    ∃ y > x, fd (h::hs) (fun t => t^r) x =
      h*r*fd hs (fun t => t^(r-1)) y := by
  let f (t : ℝ) := t^r
  let g (t : ℝ) := r*t^(r-1)
  have D {t : ℝ} (ht : 0 < t) : HasDerivAt (fd hs f) (fd hs g t) t :=
    fd_deriv hs hh (fun y hy => Real.hasDerivAt_rpow_const (.inl hy.ne')) ht
  obtain ⟨y,hy,eq⟩ := exists_hasDerivAt_eq_slope (fd hs f) (fd hs g)
    (show x < x+h by linarith) (fun t ht => (D (lt_of_lt_of_le hx ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => D (lt_trans hx ht.1))
  have eq' : fd hs g y * h = fd hs f (x+h) - fd hs f x := by
    simpa using (eq_div_iff (show x+h-x ≠ 0 by linarith)).mp eq
  change fd hs (fun t => r*t^(r-1)) y * h = _ at eq'
  rw [fd_scalar] at eq'
  refine ⟨y,hy.1,?_⟩
  change fd hs f (x+h) - fd hs f x = _
  rw [← eq']
  ring

private theorem fourth_mean {x a b : ℝ} (hx : 0 < x) (ha : 0 < a) (hb : 0 < b) :
    ∃ y > x, fd [a,a,b,b] Real.sqrt x =
      -(15/16)*(a*b)^2 / y^(7/2 : ℝ) := by
  obtain ⟨u,hu,E⟩ := step_pow [a,b,b] (by simp [ha,hb]) (1/2) hx ha
  obtain ⟨v,hv,F⟩ := step_pow [b,b] (by simp [hb]) (-1/2) (hx.trans hu) ha
  obtain ⟨w,hw,G⟩ := step_pow [b] (by simp [hb]) (-3/2) ((hx.trans hu).trans hv) hb
  obtain ⟨y,hy,H⟩ := step_pow [] (by simp) (-5/2) (((hx.trans hu).trans hv).trans hw) hb
  have hxy := ((hu.trans hv).trans hw).trans hy
  refine ⟨y,hxy,?_⟩
  rw [show Real.sqrt = (fun t : ℝ => t^(1/2 : ℝ)) by funext t; exact Real.sqrt_eq_rpow t,E]
  norm_num at F G H ⊢
  rw [F,G,H]
  simp only [fd]
  rw [Real.rpow_neg (hx.trans hxy).le]
  ring

private def Whole (x : ℝ) : Prop := ∃ z : ℤ, x = (z : ℝ)

private theorem next_whole (hs : List ℝ) (f : ℝ → ℝ) (h x : ℝ)
    (u : Whole (fd hs f (x+h))) (v : Whole (fd hs f x)) : Whole (fd (h::hs) f x) := by
  obtain ⟨i,hi⟩ := u
  obtain ⟨j,hj⟩ := v
  exact ⟨i-j,by simp [fd,hi,hj]⟩

/-- Uniform in both positive spacings. If all nine square roots in the box
are integral, the smallest entry n satisfies 16 n^(7/2) < 15 a² b². -/
theorem square_box_gap {n a b : ℝ} (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (sq : ∀ i j : Fin 3, ∃ z : ℤ, Real.sqrt (n+(i.val:ℝ)*a+(j.val:ℝ)*b) = z) :
    16*n^(7/2 : ℝ) < 15*(a*b)^2 := by
  have H (i j : Fin 3) : Whole (Real.sqrt (n+(i.val:ℝ)*a+(j.val:ℝ)*b)) := sq i j
  have sample {v : ℝ} (i j : Fin 3) (eq : v = n+(i.val:ℝ)*a+(j.val:ℝ)*b) :
      Whole (Real.sqrt v) := eq ▸ H i j
  have whole : Whole (fd [a,a,b,b] Real.sqrt n) := by
    repeat' apply next_whole
    all_goals simp only [fd]
    all_goals first
      | (apply sample 0 0; norm_num; done)
      | (apply sample 0 1; norm_num; done)
      | (apply sample 0 2; norm_num; ring1)
      | (apply sample 1 0; norm_num; done)
      | (apply sample 1 1; norm_num; done)
      | (apply sample 1 2; norm_num; ring1)
      | (apply sample 2 0; norm_num; ring1)
      | (apply sample 2 1; norm_num; ring1)
      | (apply sample 2 2; norm_num; ring1)
  obtain ⟨y,hy,eq⟩ := fourth_mean hn ha hb
  obtain ⟨z,hz⟩ := whole
  rw [hz] at eq
  have hpow : 0 < y^(7/2 : ℝ) := Real.rpow_pos_of_pos (hn.trans hy) _
  have E := (eq_div_iff hpow.ne').mp eq
  have neg : (z : ℝ) < 0 := by
    rw [eq]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos (mul_pos ha hb))) hpow
  have one : (z : ℝ) ≤ -1 := by
    have : z < 0 := by exact_mod_cast neg
    exact_mod_cast (show z ≤ -1 by omega)
  have bound := mul_le_mul_of_nonneg_right one hpow.le
  have strict := Real.rpow_lt_rpow hn.le hy (show (0:ℝ) < 7/2 by norm_num)
  linarith

private theorem linear_sample {m a b : ℤ}
    (sq : ∀ i j, PositiveSquare (grid m a b i j)) {u v : ℤ}
    (hu : u = -1 ∨ u = 0 ∨ u = 1) (hv : v = -1 ∨ v = 0 ∨ v = 1) :
    PositiveSquare (m+u*a+v*b) := by
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · simpa [grid,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using sq 0 1
  · simpa [grid,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using sq 2 2
  · simpa [grid,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using sq 1 0
  · simpa [grid,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using sq 2 0
  · simpa [grid,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using sq 1 1
  · simpa [grid,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using sq 0 2
  · simpa [grid,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using sq 1 2
  · simpa [grid,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using sq 0 0
  · simpa [grid,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using sq 2 1

private def direction (i : Fin 3) (a : ℤ) := if 0 ≤ a then (i.val : ℤ)-1 else 1-(i.val : ℤ)

private theorem direction_small (i : Fin 3) (a : ℤ) :
    direction i a = -1 ∨ direction i a = 0 ∨ direction i a = 1 := by
  have := i.isLt
  unfold direction
  split <;> omega

private theorem recenter (i : Fin 3) (a : ℤ) :
    direction i a * a = (i.val : ℤ)*|a|-|a| := by
  by_cases ha : 0 ≤ a
  · simp [direction,ha,abs_of_nonneg ha]; ring
  · simp [direction,ha,abs_of_neg (lt_of_not_ge ha)]; ring

/-- An integer height constraint using all nine squares of any nondegenerate grid. -/
theorem grid_fourth_gap {m a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (sq : ∀ i j, PositiveSquare (grid m a b i j)) :
    256*(m-|a|-|b|)^7 < 225*(a*b)^4 := by
  let n := m-|a|-|b|
  have box (i j : Fin 3) : PositiveSquare (n+(i.val:ℤ)*|a|+(j.val:ℤ)*|b|) := by
    have H := linear_sample sq (direction_small i a) (direction_small j b)
    rw [recenter,recenter] at H
    convert H using 1
    dsimp [n]
    ring
  have hn : 0 < n := by simpa using (box 0 0).1
  have hs (i j : Fin 3) : ∃ z : ℤ, Real.sqrt ((n:ℝ)+(i.val:ℝ)*(|a|:ℤ)+(j.val:ℝ)*(|b|:ℤ)) = z := by
    obtain ⟨r, hr⟩ := (box i j).2
    refine ⟨(r : ℤ),?_⟩
    have hr' : (n:ℝ)+(i.val:ℝ)*(|a|:ℤ)+(j.val:ℝ)*(|b|:ℤ) = (r:ℝ)^2 := by exact_mod_cast hr
    rw [hr',Real.sqrt_sq (by positivity)]
    simp
  have E := square_box_gap (by exact_mod_cast hn) (by exact_mod_cast abs_pos.mpr ha)
    (by exact_mod_cast abs_pos.mpr hb) hs
  have NN : (0:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn.le
  have L : (0:ℝ) ≤ 16*(n:ℝ)^(7/2:ℝ) := mul_nonneg (by norm_num) (Real.rpow_nonneg NN _)
  have F := pow_lt_pow_left₀ E L (by decide : (2:ℕ) ≠ 0)
  have rid : ((n:ℝ)^(7/2:ℝ))^2 = (n:ℝ)^7 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul NN]
    norm_num
  rw [mul_pow,rid,mul_pow] at F
  have I : 256*n^7 < 225*(|a| * |b|)^4 := by
    exact_mod_cast (show 256*(n:ℝ)^7 < 225*((↑|a|:ℝ)*↑|b|)^4 by nlinarith only [F])
  rw [← abs_mul, Even.pow_abs (by decide : Even 4)] at I
  exact I

#print axioms square_box_gap
#print axioms grid_fourth_gap

end MagicSquareCenter.Archimedean
