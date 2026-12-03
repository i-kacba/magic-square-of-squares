import MagicSquareResearch.AxisRankPhysicalSecant

/-! The chord and tangent law in the chart at infinity on the physical curve. -/

namespace MagicSquareAxisRankPhysicalSecant

open MagicSquareAxisRankProgression (E)
open MagicSquareCoupledAbscissa
open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

/-- The second coordinate of the chart `t = -x/y`, `w = -1/y`. -/
noncomputable def chartW {D : ℚ} : (E D).Point → ℚ
  | .zero => 0
  | .some _ y _ => -1/y

def InInfinityChart {D : ℚ} (P : (E D).Point) : Prop := P = 0 ∨ chartW P ≠ 0

local notation "t" => parameter
local notation "w" => chartW
local notation "a[" D "]" => (-(D^2) : ℚ)

noncomputable def chartDen {D : ℚ} (P Q : (E D).Point) : ℚ :=
  1-a[D]*t Q*(w P+w Q)

noncomputable def chartSlope {D : ℚ} (P Q : (E D).Point) : ℚ :=
  (t P^2+t P*t Q+t Q^2+a[D]*w P^2)/chartDen P Q

noncomputable def chartIntercept {D : ℚ} (P Q : (E D).Point) : ℚ :=
  w P-chartSlope P Q*t P

@[simp] theorem chart_neg {D : ℚ} (P : (E D).Point) :
    t (-P) = -t P ∧ w (-P) = -w P := by
  cases P with
  | zero => change (0 : ℚ) = -0 ∧ (0 : ℚ) = -0; simp
  | some x y h =>
    rw [Point.neg_some]
    change -x/(E D).negY x y = -(-x/y) ∧ -1/(E D).negY x y = -(-1/y)
    rw [show (E D).negY x y = -y by simp [negY, E, SeedOrbit.curve]]
    constructor <;> rw [neg_div_neg_eq, neg_div, neg_neg]

theorem chart_equation {D x y : ℚ} (h : (E D).Nonsingular x y) (hy : y ≠ 0) :
    -1/y = (-x/y)^3+a[D]*(-x/y)*(-1/y)^2 := by
  have eq := (equation_iff x y).mp h.1
  simp [E, SeedOrbit.curve] at eq
  field_simp [hy]
  linear_combination -eq

private theorem tangent_in_affine_chart {D x y T W l : ℚ} (hy : y ≠ 0)
    (ht : T = -x/y) (hw : W = -1/y) (hcurve : W = T^3+a[D]*T*W^2)
    (hl : l*(1-a[D]*T*(W+W)) = T^2+T*T+T^2+a[D]*W^2) :
    (W-l*T)*(3*x^2+a[D]) = l*(2*y) := by
  have h : (W-l*T)*(3*T^2+a[D]*W^2)+2*l*W = 0 := by
    linear_combination -W*hl + 3*l*hcurve
  have h₁ : (3*T^2+a[D]*W^2)*y^2 = 3*x^2+a[D] := by
    rw [ht, hw]
    field_simp [hy]
  have h₂ : W*y^2 = -y := by rw [hw]; field_simp [hy]
  linear_combination y^2*h - (W-l*T)*h₁ - 2*l*h₂

/-- Vieta's formulas for a nonvertical affine line, including a tangent.
`x₃` is the group sum's abscissa and `y₃` is its negative ordinate. -/
private theorem chart_sum_on_line {D x₁ y₁ x₂ y₂ l b : ℚ}
    (P : (E D).Nonsingular x₁ y₁) (Q : (E D).Nonsingular x₂ y₂)
    (hn : ¬ (x₁ = x₂ ∧ y₁ = (E D).negY x₂ y₂))
    (hb : b ≠ 0) (hc : 1+a[D]*l^2 ≠ 0)
    (hP : b*y₁ = l*x₁-1) (hQ : b*y₂ = l*x₂-1)
    (hs : (E D).slope x₁ x₂ y₁ y₂ = l/b) :
    let x₃ := (E D).addX x₁ x₂ (l/b)
    let y₃ := (E D).negAddY x₁ x₂ y₁ (l/b)
    y₃ ≠ 0 ∧ b*y₃ = l*x₃-1 ∧
      x₁/y₁+x₂/y₂+x₃/y₃ = (2*a[D]*l*b)/(1+a[D]*l^2) := by
  let v := l/b
  let x₃ := (E D).addX x₁ x₂ v
  let y₃ := (E D).negAddY x₁ x₂ y₁ v
  change y₃ ≠ 0 ∧ b*y₃ = l*x₃-1 ∧ _
  have hbv : b*v = l := by dsimp [v]; field_simp [hb]
  have hi : y₁-v*x₁ = -1/b := by
    apply (eq_div_iff hb).mpr
    linear_combination hP - x₁*hbv
  have h₃ : b*y₃ = l*x₃-1 := by
    change b*(v*(x₃-x₁)+y₁) = l*x₃-1
    linear_combination hP+(x₃-x₁)*hbv
  have coeff := addPolynomial_slope P.1 Q.1 hn
  rw [hs, addPolynomial_eq, neg_inj, Cubic.prod_X_sub_C_eq, Cubic.toPoly_injective] at coeff
  have hsum : x₁+x₂+x₃ = v^2 := by
    dsimp [x₃, addX, E, SeedOrbit.curve]
    ring
  have hpair : x₁*x₂+x₁*x₃+x₂*x₃ = a[D]+2*l/b^2 := by
    have h := congrArg Cubic.c coeff
    change 2*x₁*v^2+(0*x₁-2*y₁-0)*v+(-0*y₁+a[D]) = x₁*x₂+x₁*x₃+x₂*x₃ at h
    calc
      _ = a[D]-2*v*(y₁-v*x₁) := by linear_combination -h
      _ = _ := by rw [hi]; dsimp [v]; field_simp [hb]; ring
  have hprod : x₁*x₂*x₃ = 1/b^2 := by
    have h := congrArg Cubic.d coeff
    change -x₁^2*v^2+(2*x₁*y₁+0*x₁)*v-(y₁^2+0*y₁-0) = -(x₁*x₂*x₃) at h
    calc
      _ = (y₁-v*x₁)^2 := by linear_combination h
      _ = _ := by rw [hi, div_pow]; norm_num
  let d₁ := l*x₁-1
  let d₂ := l*x₂-1
  let d₃ := l*x₃-1
  have hdn : d₁*d₂*d₃ = -(1+a[D]*l^2) := by
    calc
      _ = l^3*(x₁*x₂*x₃)-l^2*(x₁*x₂+x₁*x₃+x₂*x₃)+l*(x₁+x₂+x₃)-1 := by
        dsimp [d₁, d₂, d₃]; ring
      _ = _ := by rw [hsum, hpair, hprod]; dsimp [v]; field_simp [hb]; ring
  have hd : d₁*d₂*d₃ ≠ 0 := hdn.symm ▸ neg_ne_zero.mpr hc
  have hd₁ : d₁ ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hd).1).1
  have hd₂ : d₂ ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hd).1).2
  have hd₃ : d₃ ≠ 0 := (mul_ne_zero_iff.mp hd).2
  have hRat : x₁/d₁+x₂/d₂+x₃/d₃ = (2*a[D]*l)/(1+a[D]*l^2) := by
    rw [← neg_div_neg_eq (2*a[D]*l), ← hdn]
    apply (eq_div_iff hd).mpr
    calc
      _ = x₁*d₂*d₃+x₂*d₁*d₃+x₃*d₁*d₂ := by field_simp [hd₁, hd₂, hd₃]
      _ = 3*l^2*(x₁*x₂*x₃)-2*l*(x₁*x₂+x₁*x₃+x₂*x₃)+(x₁+x₂+x₃) := by
        dsimp [d₁, d₂, d₃]; ring
      _ = _ := by rw [hsum, hpair, hprod]; dsimp [v]; field_simp [hb]; ring
  have hto (x y d : ℚ) (h : b*y = d) : x/y = b*(x/d) := by
    by_cases hy : y = 0
    · simp [← h, hy]
    rw [← h]
    field_simp [hb, hy]
  refine ⟨fun h => hd₃ (by simpa [h] using h₃.symm), h₃, ?_⟩
  rw [hto _ _ d₁ hP, hto _ _ d₂ hQ, hto _ _ d₃ h₃, ← mul_add, ← mul_add, hRat]
  ring

/-- Addition in the chart, including inverse pairs and doubling.
The denominators are units for points of positive depth. -/
theorem chart_add_finite {D x₁ y₁ x₂ y₂ : ℚ}
    {h₁ : (E D).Nonsingular x₁ y₁} {h₂ : (E D).Nonsingular x₂ y₂}
    (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0)
    (hden : chartDen (Point.some _ _ h₁) (Point.some _ _ h₂) ≠ 0)
    (hlead : 1+a[D]*chartSlope (Point.some _ _ h₁) (Point.some _ _ h₂)^2 ≠ 0) :
    let P := Point.some _ _ h₁
    let Q := Point.some _ _ h₂
    let l := chartSlope P Q
    let b := chartIntercept P Q
    InInfinityChart (P+Q) ∧
      t (P+Q) = t P+t Q+2*a[D]*l*b/(1+a[D]*l^2) ∧
      w (P+Q) = l*t (P+Q)-b := by
  let P := Point.some _ _ h₁
  let Q := Point.some _ _ h₂
  let l := chartSlope P Q
  let b := chartIntercept P Q
  change InInfinityChart (P+Q) ∧ t (P+Q) = t P+t Q+2*a[D]*l*b/(1+a[D]*l^2) ∧
    w (P+Q) = l*t (P+Q)-b
  have hδ : l*chartDen P Q = t P^2+t P*t Q+t Q^2+a[D]*w P^2 := (div_mul_cancel₀ _ hden)
  have ecP : w P = t P^3+a[D]*t P*w P^2 := chart_equation h₁ hy₁
  have ecQ : w Q = t Q^3+a[D]*t Q*w Q^2 := chart_equation h₂ hy₂
  have hline₁ : w P = l*t P+b := by change _ = _ + (w P-l*t P); ring
  have hline₂ : w Q = l*t Q+b := by
    apply mul_right_cancel₀ hden
    change w Q*chartDen P Q = (l*t Q+(w P-l*t P))*chartDen P Q
    unfold chartDen at hδ ⊢
    linear_combination ecQ-ecP-(t Q-t P)*hδ
  have affine_line {x y : ℚ} (hy : y ≠ 0) (h : -1/y = l*(-x/y)+b) :
      b*y = l*x-1 := by
    field_simp [hy] at h
    linear_combination -h
  have hlP := affine_line hy₁ hline₁
  have hlQ := affine_line hy₂ hline₂
  have tangent (hx : x₁ = x₂) (hy : y₁ = y₂) : b*(3*x₁^2+a[D]) = l*(2*y₁) := by
    have hT : t Q = t P := by simp [Q, P, parameter, hx, hy]
    have hW : w Q = w P := by simp [Q, P, chartW, hy]
    unfold chartDen at hδ
    rw [hT, hW] at hδ
    exact tangent_in_affine_chart hy₁ rfl rfl ecP hδ
  by_cases hb : b = 0
  · have hl : l ≠ 0 := by intro hl; simp [hb, hl] at hlP
    have hx : x₁ = x₂ := by
      apply mul_left_cancel₀ hl
      rw [hb, zero_mul] at hlP hlQ
      linear_combination hlQ-hlP
    have hy : y₁ = -y₂ := by
      by_contra hn
      have h : y₁ ≠ (E D).negY x₂ y₂ := by simpa [negY, E, SeedOrbit.curve] using hn
      have eq := Y_eq_of_Y_ne h₁.1 h₂.1 hx h
      have rt := tangent hx eq
      have hzero : l*(2*y₁) = 0 := by rw [← rt, hb, zero_mul]
      exact (mul_ne_zero hl (mul_ne_zero (by norm_num) hy₁)) hzero
    have hz : P+Q = 0 := by
      exact add_of_Y_eq hx (by simpa [negY, E, SeedOrbit.curve] using hy)
    have ht : t P+t Q = 0 := by simp [P, Q, parameter, hx, hy, div_neg]
    rw [hz]
    refine ⟨Or.inl rfl, ?_, ?_⟩
    · change 0 = t P+t Q+2*a[D]*l*b/(1+a[D]*l^2)
      rw [ht, hb]
      simp
    · change (0 : ℚ) = l*0-b
      simp [hb]
  · have same_y (hx : x₁ = x₂) : y₁ = y₂ := by
      apply mul_left_cancel₀ hb
      linear_combination hlP-hlQ+l*hx
    have hn : ¬ (x₁ = x₂ ∧ y₁ = (E D).negY x₂ y₂) := by
      rintro ⟨hx, hy⟩
      have same := same_y hx
      simp [negY, E, SeedOrbit.curve, ← same] at hy
      exact hy₁ (by linarith)
    have hs : (E D).slope x₁ x₂ y₁ y₂ = l/b := by
      by_cases hx : x₁ = x₂
      · have hy := same_y hx
        have hne : y₁ ≠ (E D).negY x₂ y₂ := fun h => hn ⟨hx, h⟩
        rw [slope_of_Y_ne hx hne]
        simp [E, SeedOrbit.curve, negY]
        apply (div_eq_div_iff (by intro h; exact hy₁ (by linarith)) hb).mpr
        linear_combination tangent hx hy
      · rw [slope_of_X_ne hx]
        apply (div_eq_div_iff (sub_ne_zero.mpr hx) hb).mpr
        linear_combination hlP-hlQ
    obtain ⟨hY, hLine, hSum⟩ := chart_sum_on_line h₁ h₂ hn hb hlead hlP hlQ hs
    let x₃ := (E D).addX x₁ x₂ (l/b)
    let y₃ := (E D).negAddY x₁ x₂ y₁ (l/b)
    change y₃ ≠ 0 at hY
    change b*y₃ = l*x₃-1 at hLine
    change x₁/y₁+x₂/y₂+x₃/y₃ = _ at hSum
    have negOrd : (E D).negY x₃ y₃ = -y₃ := by simp [negY, E, SeedOrbit.curve]
    have hpt : t (P+Q) = x₃/y₃ := by
      change t (Point.some _ _ h₁ + Point.some _ _ h₂) = _
      rw [add_some hn, parameter, addY, hs]
      change -x₃/(E D).negY x₃ y₃ = x₃/y₃
      rw [negOrd, neg_div_neg_eq]
    have hpw : w (P+Q) = 1/y₃ := by
      change w (Point.some _ _ h₁ + Point.some _ _ h₂) = _
      rw [add_some hn, chartW, addY, hs]
      change -1/(E D).negY x₃ y₃ = 1/y₃
      rw [negOrd, neg_div_neg_eq]
    refine ⟨Or.inr (by rw [hpw]; exact one_div_ne_zero hY), ?_, ?_⟩
    · rw [hpt]
      change _ = (-x₁/y₁)+(-x₂/y₂)+_
      linear_combination hSum
    · rw [hpt, hpw]
      field_simp [hY]
      linear_combination hLine

#print axioms chart_add_finite

end MagicSquareAxisRankPhysicalSecant
