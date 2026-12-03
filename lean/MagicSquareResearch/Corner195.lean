import MagicSquareResearch.Center
import MagicSquareResearch.SmoothOffset

/-! A normalized corner with numerator supported on 2 and 3 forces a rational
point outside the rational 2-torsion of Cremona 195a5. -/

namespace MagicSquareCorner

open MagicSquareCenter MagicSquareSmoothOffset

def PosSq (x : ℚ) : Prop := 0 < x ∧ IsSquare x

def Box (a b : ℚ) : Prop := ∀ i j : ℤ, -1 ≤ i → i ≤ 1 → -1 ≤ j → j ≤ 1 →
  PosSq (1+i*a+j*b)

private theorem samples {m a b : ℤ} (sq : ∀ i j, PositiveSquare (grid m a b i j))
    (i j : ℤ) (hi : -1 ≤ i) (hi' : i ≤ 1) (hj : -1 ≤ j) (hj' : j ≤ 1) :
    PositiveSquare (m+i*a+j*b) := by
  interval_cases i <;> interval_cases j
  · simpa [grid,sub_eq_add_neg,add_assoc] using sq 0 1
  · simpa [grid,sub_eq_add_neg,add_assoc] using sq 2 2
  · simpa [grid,sub_eq_add_neg,add_assoc] using sq 1 0
  · simpa [grid,sub_eq_add_neg,add_assoc] using sq 2 0
  · simpa [grid,sub_eq_add_neg,add_assoc] using sq 1 1
  · simpa [grid,sub_eq_add_neg,add_assoc] using sq 0 2
  · simpa [grid,sub_eq_add_neg,add_assoc] using sq 1 2
  · simpa [grid,sub_eq_add_neg,add_assoc] using sq 0 0
  · simpa [grid,sub_eq_add_neg,add_assoc] using sq 2 1

theorem box_of_grid {e : ℕ} {a b : ℤ} (he : 0<e)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j)) :
    Box ((a:ℚ)/(e:ℚ)^2) ((b:ℚ)/(e:ℚ)^2) := by
  intro i j hi hi' hj hj'
  obtain ⟨pos,n,eq⟩ := samples sq i j hi hi' hj hj'
  have denominator : 0<(e:ℚ)^2 := by positivity
  have eq' : (e:ℚ)^2+i*a+j*b = (n:ℚ)^2 := by exact_mod_cast eq
  have rearrange : 1+(i:ℚ)*((a:ℚ)/(e:ℚ)^2)+j*((b:ℚ)/(e:ℚ)^2) =
      ((e:ℚ)^2+i*a+j*b)/(e:ℚ)^2 := by field_simp
  rw [rearrange]
  refine ⟨div_pos (by exact_mod_cast pos) denominator,⟨(n:ℚ)/e,?_⟩⟩
  rw [eq']
  ring

private theorem abs_box {a b : ℚ} (h : Box a b) : Box |a| b := by
  by_cases ha : 0≤a
  · simpa [abs_of_nonneg ha] using h
  · rw [abs_of_neg (lt_of_not_ge ha)]
    intro i j hi hi' hj hj'
    simpa using h (-i) j (by omega) (by omega) hj hj'

private theorem swap_box {a b : ℚ} (h : Box a b) : Box b a := by
  intro i j hi hi' hj hj'
  simpa only [add_right_comm] using h j i hj hj' hi hi'

private theorem paired {a b : ℚ} (h : Box a b) (i : ℤ) (lo : -1 ≤ i) (hi : i ≤ 1) :
    PosSq ((1+i*a)+b) ∧ PosSq ((1+i*a)-b) :=
  ⟨by simpa using h i 1 lo hi (by decide) (by decide),
   by simpa [sub_eq_add_neg] using h i (-1) lo hi (by decide) (by decide)⟩

private theorem two_levels {s t v : ℚ} (hv : v ≠ 0)
    (s1 : PosSq (s+v)) (s2 : PosSq (s-v)) (t1 : PosSq (t+v)) (t2 : PosSq (t-v)) :
    ∃ Y : ℚ, Y ≠ 0 ∧ Y^2 = v^2*(v^2-s^2)*(v^2-t^2) := by
  obtain ⟨hs1,x,hx⟩ := s1
  obtain ⟨hs2,y,hy⟩ := s2
  obtain ⟨ht1,z,hz⟩ := t1
  obtain ⟨ht2,w,hw⟩ := t2
  have a : x≠0 := by intro h; simp [h] at hx; linarith
  have b : y≠0 := by intro h; simp [h] at hy; linarith
  have c : z≠0 := by intro h; simp [h] at hz; linarith
  have d : w≠0 := by intro h; simp [h] at hw; linarith
  refine ⟨v*x*y*z*w,by positivity,?_⟩
  rw [show (v*x*y*z*w)^2 = v^2*(x*x)*(y*y)*(z*z)*(w*w) by ring,← hx,← hy,← hz,← hw]
  ring

/-- External rank/torsion statement for the minimal model 195a5, in affine coordinates. -/
def Cremona195 : Prop := ∀ X Y : ℚ,
    Y^2+X*Y = X^3-8125*X-282568 → 2*Y+X=0

theorem corner24_forces_point {b : ℚ} (hb : b ≠ 0) (h : Box (24/25) b) :
    ∃ X Y : ℚ, Y^2+X*Y = X^3-8125*X-282568 ∧ 2*Y+X ≠ 0 := by
  obtain ⟨p,q⟩ := paired h 0 (by decide) (by decide)
  obtain ⟨r,s⟩ := paired h (-1) (by decide) (by decide)
  norm_num at p q r s
  obtain ⟨y,hy,eq⟩ := two_levels (s:=1) (t:=1/25) hb p q r s
  let X := (625*b^2-209)/4
  let Y := (15625*y-4*X)/8
  refine ⟨X,Y,?_,?_⟩
  · dsimp [Y,X]
    linear_combination (244140625/64 : ℚ)*eq
  · dsimp [Y]
    intro zero
    apply hy
    linarith only [zero]

theorem smooth_corner_excluded (rankTable : Cremona195) {a b : ℚ} (ha : a ≠ 0)
    (hb : b ≠ 0) (box : Box a b) : ¬Smooth23 |a|.num.natAbs := by
  intro hs
  have pos := abs_pos.mpr ha
  have h := abs_box box
  have p := h 1 0 (by decide) (by decide) (by decide) (by decide)
  have q := h (-1) 0 (by decide) (by decide) (by decide) (by decide)
  have plus : PosSq (1+|a|) := by simpa using p
  have minus : PosSq (1-|a|) := by simpa [sub_eq_add_neg] using q
  have hlt : |a|<1 := by linarith only [minus.1]
  have eq := smooth_offset_eq pos hlt plus.2 minus.2 hs
  rw [eq] at h
  obtain ⟨X,Y,curve,nonzero⟩ := corner24_forces_point hb h
  exact nonzero (rankTable X Y curve)

theorem grid_corner_numerators (rankTable : Cremona195) {e : ℕ} {a b : ℤ} (he : 0<e)
    (inj : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j)) :
    ¬Smooth23 |(a:ℚ)/(e:ℚ)^2|.num.natAbs ∧ ¬Smooth23 |(b:ℚ)/(e:ℚ)^2|.num.natAbs := by
  have ha : a ≠ 0 := by
    intro eq
    have heq : grid ((e:ℤ)^2) a b 0 0 = grid ((e:ℤ)^2) a b 1 1 := by simp [grid,eq]
    have H := inj heq
    exact (by decide : (0:Fin 3)≠1) H.1
  have hb : b ≠ 0 := by
    intro eq
    have heq : grid ((e:ℤ)^2) a b 0 2 = grid ((e:ℤ)^2) a b 1 1 := by simp [grid,eq]
    have H := inj heq
    exact (by decide : (0:Fin 3)≠1) H.1
  have a' : (a:ℚ)/(e:ℚ)^2 ≠ 0 := by positivity
  have b' : (b:ℚ)/(e:ℚ)^2 ≠ 0 := by positivity
  have h := box_of_grid he sq
  exact ⟨smooth_corner_excluded rankTable a' b' h,smooth_corner_excluded rankTable b' a' (swap_box h)⟩

#print axioms box_of_grid
#print axioms corner24_forces_point
#print axioms grid_corner_numerators

end MagicSquareCorner
