
import Mathlib

/-! Exact corner constraints for a common fractional-linear root transform. -/

namespace MagicSquares.Witness.FiveRoot

def pairN (a b h : ℚ) : ℚ := a^2*(b-h)^2+b^2*(a-h)^2
def pairD (a b h : ℚ) : ℚ := (a*(b-h)+b*(a-h))*(a-h)*(b-h)

theorem shift_equation (u a b : ℚ) :
    (u+a)^2+(u+b)^2=2*u^2 ↔ 2*u*(a+b)+a^2+b^2=0 := by
  constructor <;> intro H <;> linear_combination H

theorem zero_shift_coefficient {u a b : ℚ} (h : a+b=0)
    (hpair : (u+a)^2+(u+b)^2=2*u^2) : a = 0 ∧ b = 0 := by
  have H := (shift_equation u a b).mp hpair
  rw [h, mul_zero, zero_add] at H
  have ha : a = 0 := by
    by_contra hn
    nlinarith [sq_pos_of_ne_zero hn, sq_nonneg b]
  exact ⟨ha, by simpa [ha] using h⟩

/-- Here h = pole - centre, a = input - centre, and u is the shift. -/
theorem translated_root (u a h : ℚ) (ha : h ≠ a) :
    h*(u+1/(a-h)) = (h*u-1)+a/(a-h) := by
  have H : h/(a-h) = a/(a-h)-1 := by
    calc
      h/(a-h) = (a-(a-h))/(a-h) := by congr 1; ring
      _ = a/(a-h)-1 := by rw [sub_div, div_self (sub_ne_zero.mpr (Ne.symm ha))]
  rw [mul_add, ← mul_div_assoc, mul_one, H]
  ring

private theorem clear_pair (a b p q w : ℚ) (hp : p ≠ 0) (hq : q ≠ 0) :
    ((w+a/p)^2+(w+b/q)^2-2*w^2)*(p*q)^2 =
      2*w*(a*q+b*p)*p*q+a^2*q^2+b^2*p^2 := by
  field_simp
  ring

theorem finite_pair (a b h w : ℚ) (ha : h ≠ a) (hb : h ≠ b) :
    (w+a/(a-h))^2+(w+b/(b-h))^2=2*w^2 ↔
      2*w*pairD a b h+pairN a b h=0 := by
  have hA := sub_ne_zero.mpr (Ne.symm ha)
  have hB := sub_ne_zero.mpr (Ne.symm hb)
  have H := clear_pair a b (a-h) (b-h) w hA hB
  have HW : 2*w*pairD a b h+pairN a b h =
      ((w+a/(a-h))^2+(w+b/(b-h))^2-2*w^2)*((a-h)*(b-h))^2 := by
    unfold pairD pairN
    rw [H]
    ring
  rw [HW, mul_eq_zero, or_iff_left (pow_ne_zero 2 (mul_ne_zero hA hB)), sub_eq_zero]

theorem finite_two_pairs (a b d e h : ℚ) (ha : h ≠ a) (hb : h ≠ b)
    (hd : h ≠ d) (he : h ≠ e) (hp : pairD a b h ≠ 0) :
    (∃ w : ℚ, (w+a/(a-h))^2+(w+b/(b-h))^2=2*w^2 ∧
              (w+d/(d-h))^2+(w+e/(e-h))^2=2*w^2) ↔
      pairN a b h*pairD d e h-pairN d e h*pairD a b h=0 := by
  simp only [finite_pair a b h _ ha hb, finite_pair d e h _ hd he]
  constructor
  · rintro ⟨w,H,K⟩
    linear_combination pairD d e h*H-pairD a b h*K
  · intro H
    let w := -pairN a b h/(2*pairD a b h)
    have hw : 2*w*pairD a b h = -pairN a b h := by
      calc
        2*w*pairD a b h = w*(2*pairD a b h) := by ring
        _ = -pairN a b h := div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hp)
    refine ⟨w, by linarith only [hw], ?_⟩
    apply (mul_eq_zero.mp ?_).resolve_right hp
    linear_combination pairD d e h*hw-H

/-- Coordinates are translated so that h=0 puts the pole at the centre.
The constant coefficients cancel in the cross product. -/
theorem centre_is_extraneous (a b d e : ℚ) :
    pairN a b 0*pairD d e 0-pairN d e 0*pairD a b 0 = 0 := by
  unfold pairN pairD
  ring

theorem pair_coefficients (a b h : ℚ) :
    let s := a+b
    let p := a*b
    pairN a b h = 2*p^2-2*p*s*h+(s^2-2*p)*h^2 ∧
    pairD a b h = 2*p^2-3*p*s*h+(s^2+2*p)*h^2-s*h^3 := by
  dsimp only [pairN, pairD]
  constructor <;> ring

def grid (m x y : ℚ) : Fin 3 → Fin 3 → ℚ :=
  ![![x, 3*m-x-y, y], ![m-x+y,m,m+x-y], ![2*m-y,x+y-m,2*m-x]]

def Lines (g : Fin 3 → Fin 3 → ℚ) (s : ℚ) : Prop :=
  (∀ i, ∑ j, g i j = s) ∧ (∀ j, ∑ i, g i j = s) ∧
  g 0 0+g 1 1+g 2 2=s ∧ g 0 2+g 1 1+g 2 0=s

theorem completed_lines (m x y : ℚ) : Lines (grid m x y) (3*m) := by
  unfold Lines
  constructor
  · intro i
    fin_cases i <;> simp [grid, Fin.sum_univ_three] <;> ring
  constructor
  · intro j
    fin_cases j <;> simp [grid, Fin.sum_univ_three] <;> ring
  constructor <;> simp [grid] <;> ring

theorem completed_edges {g : Fin 3 → Fin 3 → ℚ} {s : ℚ} (h : Lines g s) :
    let m := g 1 1
    let x := g 0 0
    let y := g 0 2
    s = 3*m ∧ g 0 1 = 3*m-x-y ∧ g 1 0 = m-x+y ∧
      g 1 2 = m+x-y ∧ g 2 1 = x+y-m := by
  obtain ⟨hr,hc,hd,ha⟩ := h
  have r₀ := hr 0
  have r₁ := hr 1
  have r₂ := hr 2
  have c₀ := hc 0
  have c₁ := hc 1
  have c₂ := hc 2
  simp only [Fin.sum_univ_three] at r₀ r₁ r₂ c₀ c₁ c₂
  dsimp
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith only [r₀,r₁,r₂,c₀,c₁,c₂,hd,ha]

def control : Fin 3 → Fin 3 → ℚ := grid 1 (((119:ℚ)/145)^2) (((223:ℚ)/257)^2)

theorem reciprocal_control :
    (∀ i j, 0 < control i j) ∧ control.Injective2 ∧
    control 2 2 = ((167:ℚ)/145)^2 ∧ control 2 0 = ((287:ℚ)/257)^2 ∧
    ¬ IsSquare (control 0 1) ∧ ¬ IsSquare (control 1 0) ∧
    ¬ IsSquare (control 1 2) ∧ ¬ IsSquare (control 2 1) := by
  unfold Function.Injective2
  decide +kernel

theorem control_reciprocals :
    let t : ℚ := 181698839
    let a : ℚ := 221397745
    let b : ℚ := 157762465
    let d : ℚ := 209401801
    let e : ℚ := 162705929
    t/a=119/145 ∧ t/b=167/145 ∧ t/d=223/257 ∧ t/e=287/257 ∧
    pairN (a-t) (b-t) (-t)*pairD (d-t) (e-t) (-t) -
      pairN (d-t) (e-t) (-t)*pairD (a-t) (b-t) (-t)=0 := by
  decide +kernel

#print axioms shift_equation
#print axioms zero_shift_coefficient
#print axioms translated_root
#print axioms finite_pair
#print axioms finite_two_pairs
#print axioms centre_is_extraneous
#print axioms pair_coefficients
#print axioms completed_lines
#print axioms completed_edges
#print axioms reciprocal_control
#print axioms control_reciprocals

end MagicSquares.Witness.FiveRoot
