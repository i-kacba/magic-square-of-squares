import MagicSquareResearch.Corner195

/-! The two elliptic quotients of the even corner sextic. -/

namespace MagicSquareCommonAbscissa

open MagicSquareCorner

private theorem product_root {a v : ℚ} (p : PosSq (a+v)) (m : PosSq (a-v)) :
    ∃ z : ℚ, z ≠ 0 ∧ z^2 = a^2-v^2 := by
  obtain ⟨hp,x,hx⟩ := p
  obtain ⟨hm,y,hy⟩ := m
  have x0 : x ≠ 0 := by intro h; rw [h,mul_zero] at hx; linarith
  have y0 : y ≠ 0 := by intro h; rw [h,mul_zero] at hy; linarith
  refine ⟨x*y,mul_ne_zero x0 y0,?_⟩
  rw [show (x*y)^2 = (x*x)*(y*y) by ring, ← hx, ← hy]
  ring

theorem box_product_roots {u v : ℚ} (h : Box u v) :
    ∃ l m r : ℚ, l ≠ 0 ∧ m ≠ 0 ∧ r ≠ 0 ∧
      l^2 = (1-u)^2-v^2 ∧ m^2 = 1^2-v^2 ∧ r^2 = (1+u)^2-v^2 := by
  have pair (i : ℤ) (lo : -1 ≤ i) (hi : i ≤ 1) :
      ∃ z : ℚ, z ≠ 0 ∧ z^2 = (1+(i:ℚ)*u)^2-v^2 := by
    apply product_root
    · simpa using h i 1 lo hi (by decide) (by decide)
    · simpa [sub_eq_add_neg] using h i (-1) lo hi (by decide) (by decide)
  obtain ⟨l,hl,el⟩ := pair (-1) (by decide) (by decide)
  obtain ⟨m,hm,em⟩ := pair 0 (by decide) (by decide)
  obtain ⟨r,hr,er⟩ := pair 1 (by decide) (by decide)
  exact ⟨l,m,r,hl,hm,hr,by simpa [sub_eq_add_neg] using el,by simpa using em,by simpa using er⟩

def reciprocalX (a b c v : ℚ) : ℚ := (a*b*c/v)^2

private theorem root_diff {a v z : ℚ} (s t : ℚ) (hv : v ≠ 0) (h : z^2=a^2-v^2) :
    reciprocalX a s t v - (s*t)^2 = (s*t*z/v)^2 := by
  unfold reciprocalX
  field_simp [hv]
  linear_combination -(s*t)^2*h

theorem sextic_quotients {a b c v l m r : ℚ} (hv : v ≠ 0)
    (hu : a*b*c ≠ 0) (hz : l*m*r ≠ 0)
    (hl : l^2=a^2-v^2) (hm : m^2=b^2-v^2) (hr : r^2=c^2-v^2) :
    let X := reciprocalX a b c v
    (l*m*r)^2 = (-v^2+a^2)*(-v^2+b^2)*(-v^2+c^2) ∧
    IsSquare (X-(b*c)^2) ∧ IsSquare (X-(a*c)^2) ∧ IsSquare (X-(a*b)^2) ∧
    ∃ Y : ℚ, Y ≠ 0 ∧ Y^2 = (X-(b*c)^2)*(X-(a*c)^2)*(X-(a*b)^2) := by
  dsimp only
  have e₁ := root_diff b c hv hl
  have e₂ := root_diff a c hv hm
  have e₃ := root_diff a b hv hr
  rw [show reciprocalX b a c v = reciprocalX a b c v by unfold reciprocalX; ring] at e₂
  rw [show reciprocalX c a b v = reciprocalX a b c v by unfold reciprocalX; ring] at e₃
  rw [e₁,e₂,e₃]
  refine ⟨?_,⟨_, pow_two _⟩,⟨_, pow_two _⟩,⟨_, pow_two _⟩,
    (b*c*l/v)*(a*c*m/v)*(a*b*r/v),?_,by ring⟩
  · rw [mul_pow,mul_pow,hl,hm,hr]; ring
  · simp only [mul_ne_zero_iff] at hu hz
    exact mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero hu.1.2 hu.2) hz.1.1) hv)
      (div_ne_zero (mul_ne_zero (mul_ne_zero hu.1.1 hu.2) hz.1.2) hv))
      (div_ne_zero (mul_ne_zero (mul_ne_zero hu.1.1 hu.1.2) hz.2) hv)

def RankInput : Prop := ∀ x y : ℚ,
    y^2 = x^3 - 1083933354153486604685663977*x - 13668316415841237939463772212052059256904 → y=0

theorem corner5544_excluded (rankInput : RankInput) {v : ℚ} (hv : v ≠ 0) :
    ¬ Box (5544/7225) v := by
  intro box
  obtain ⟨l,m,r,h₁,h₂,h₃,e₁,e₂,e₃⟩ := box_product_roots box
  have eqs := sextic_quotients (a:=1681) (b:=7225) (c:=12769) (v:=7225*v)
    (l:=7225*l) (m:=7225*m) (r:=7225*r) (mul_ne_zero (by norm_num) hv) (by norm_num)
    (by positivity) (by linear_combination 7225^2*e₁)
    (by linear_combination 7225^2*e₂) (by linear_combination 7225^2*e₃)
  obtain ⟨Y,hY,eq⟩ := eqs.2.2.2.2
  generalize reciprocalX 1681 7225 12769 (7225*v) = X at eq
  have h := rankInput ((X-3039804504322657)/144) (Y/1728) (by linear_combination eq/2985984)
  exact hY (by linarith only [h])

#print axioms box_product_roots
#print axioms sextic_quotients
#print axioms corner5544_excluded

end MagicSquareCommonAbscissa
