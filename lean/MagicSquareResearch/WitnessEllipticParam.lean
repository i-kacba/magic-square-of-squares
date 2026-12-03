import MagicSquareResearch.WitnessEllipticLift

/-! Identification of the three projective rational expressions with the
coordinates produced by the horizontal secant and its tangent. -/

namespace MagicSquares.Witness.Elliptic

def conicDenominator (n d : ℚ) : ℚ := n^2+n*d+d^2

def horizontalRoots (n d : ℚ) (i : Fin 3) : ℚ :=
  ![n^2-d^2, -n*(n+2*d), d*(2*n+d)] i / conicDenominator n d

def horizontalTwist (n d : ℚ) : ℚ := (horizontalRoots n d 0)^3-horizontalRoots n d 0

def tangentY (c x y : ℚ) : ℚ := (3*x^2-c^2)/(2*y) * (x-doubledX c x y)-y

private theorem conic_denominator_ne_zero (n d : ℚ) (hd : d ≠ 0) :
    conicDenominator n d ≠ 0 := by
  intro hz
  dsimp [conicDenominator] at hz
  nlinarith only [hz, sq_nonneg (2*n+d), sq_pos_of_ne_zero hd]

theorem horizontal_points (n d : ℚ) (hd : d ≠ 0) :
    let c := horizontalTwist n d
    (∀ i, OnCurve c (c*horizontalRoots n d i) (c^2)) ∧
      -(c*horizontalRoots n d 0)-(c*horizontalRoots n d 1) = c*horizontalRoots n d 2 := by
  dsimp only
  have h := conic_denominator_ne_zero n d hd
  constructor
  · intro i
    have eq : (horizontalRoots n d i)^3-horizontalRoots n d i = horizontalTwist n d := by
      fin_cases i <;> simp [horizontalTwist, horizontalRoots] <;> field_simp <;>
        simp only [conicDenominator] <;> ring
    unfold OnCurve
    linear_combination -(horizontalTwist n d)^3*eq
  · simp [horizontalRoots]
    field_simp
    ring

theorem horizontal_seeds_distinct (n d : ℚ) (hd : d ≠ 0) :
    horizontalRoots n d 0 ≠ horizontalRoots n d 1 := by
  intro he
  have h := conic_denominator_ne_zero n d hd
  change (n^2-d^2)/conicDenominator n d = -n*(n+2*d)/conicDenominator n d at he
  field_simp at he
  have h3 : IsSquare (3 : ℚ) := by
    refine ⟨(2*n+d)/d, ?_⟩
    field_simp
    nlinarith only [he]
  exact (by decide +kernel : ¬ IsSquare (3 : ℚ)) h3

theorem tangent_point_on_curve {c x y : ℚ} (h : OnCurve c x y) (hy : y ≠ 0) :
    OnCurve c (doubledX c x y) (tangentY c x y) := by
  let m := (3*x^2-c^2)/(2*y)
  let r := doubledX c x y
  have hr : r = m^2-2*x := (tangent_doubled_x h hy).symm
  have hder : 3*x^2-c^2-2*y*m = 0 := by
    dsimp [m]
    field_simp
    ring
  have hlast : 3*x-m^2+(r-x) = 0 := by rw [hr]; ring
  have expand : r*(r^2-c^2)-(m*(x-r)-y)^2 =
      (x*(x^2-c^2)-y^2)+(3*x^2-c^2-2*y*m)*(r-x)+(r-x)^2*(3*x-m^2+(r-x)) := by
    ring
  change y^2 = x*(x^2-c^2) at h
  rw [← h, hder, hlast] at expand
  change (m*(x-r)-y)^2 = r*(r^2-c^2)
  linarith only [expand]

private theorem horizontal_data_ratios (n d : ℚ) (hd : d ≠ 0) :
    let f := horizontalData n d
    f.a/f.l = ((horizontalRoots n d 0)^2+1)^2/4 ∧
    f.b/f.l = ((horizontalRoots n d 1)^2+1)^2/4 ∧
    f.e/f.l = ((horizontalRoots n d 2)^2+1)^2/4 ∧ f.k/f.l = horizontalTwist n d := by
  have h := conic_denominator_ne_zero n d hd
  have abscissa (x h : ℚ) (hh : h ≠ 0) :
      (x^2+h^2)^2/(4*h^4) = ((x/h)^2+1)^2/4 := by field_simp
  have twist (x h : ℚ) (hh : h ≠ 0) :
      4*h*x*(x^2-h^2)/(4*h^4) = (x/h)^3-x/h := by field_simp
  exact ⟨by simpa [horizontalData, horizontalRoots, conicDenominator] using
      abscissa (n^2-d^2) (conicDenominator n d) h,
    by simpa [horizontalData, horizontalRoots, conicDenominator] using
      abscissa (-n*(n+2*d)) (conicDenominator n d) h,
    by simpa [horizontalData, horizontalRoots, conicDenominator] using
      abscissa (d*(2*n+d)) (conicDenominator n d) h,
    by simpa [horizontalData, horizontalRoots, horizontalTwist, conicDenominator] using
      twist (n^2-d^2) (conicDenominator n d) h⟩

private theorem cast_family_denominator (t : ℚ) :
    (familyDenominator t : ℚ) =
      (horizontalData (t.num : ℚ) (t.den : ℚ)).l *
        fourthDenominator (horizontalData (t.num : ℚ) (t.den : ℚ)) := by
  simp [familyDenominator, horizontalData, fourthDenominator]

private theorem cast_family_abscissa (t : ℚ) (i : Fin 3) :
    familyAbscissae t i =
      abscissaNumerators (horizontalData (t.num : ℚ) (t.den : ℚ)) i /
        (familyDenominator t : ℚ) := by
  fin_cases i <;> simp [familyAbscissae, horizontalData, abscissaNumerators,
    fourthDenominator, fourthNumerator]

/-- Every nonsingular rational specialization yields the exact abscissae
tested by the projective modulo-seven obstruction. -/
theorem horizontal_double_secant_realizes_abscissae (t : ℚ)
    (hc : horizontalTwist (t.num : ℚ) (t.den : ℚ) ≠ 0) :
    let n : ℚ := t.num
    let d : ℚ := t.den
    let c := horizontalTwist n d
    let w := c*horizontalRoots n d 2
    let r := doubledX c w (-(c^2))
    let s := tangentY c w (-(c^2))
    familyDenominator t ≠ 0 ∧ OnCurve c r s ∧ s ≠ 0 ∧
    familyAbscissae t 0 = doubledX c (c*horizontalRoots n d 0) (c^2) ∧
    familyAbscissae t 1 = doubledX c (c*horizontalRoots n d 1) (c^2) ∧
    familyAbscissae t 2 = doubledX c r s := by
  let n : ℚ := t.num
  let d : ℚ := t.den
  let c := horizontalTwist n d
  let w := c*horizontalRoots n d 2
  let r := doubledX c w (-(c^2))
  let s := tangentY c w (-(c^2))
  let f := horizontalData n d
  have hc₀ : c ≠ 0 := hc
  have hd : d ≠ 0 := by have hp := t.den_pos; positivity
  have hl : f.l ≠ 0 := by
    have hh := conic_denominator_ne_zero n d hd
    change (4 : ℚ) * (conicDenominator n d)^4 ≠ 0
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hh)
  obtain ⟨ha, hb, he, hk⟩ := horizontal_data_ratios n d hd
  change f.a/f.l = _ at ha
  change f.b/f.l = _ at hb
  change f.e/f.l = _ at he
  change f.k/f.l = c at hk
  have rootFormula (x : ℚ) :
      doubledX c (c*x) (c^2) = (x^2+1)^2/4 := by
    dsimp [doubledX, centerRoot]
    field_simp
    ring
  have hr : f.e/f.l = r := by
    rw [he, ← rootFormula]
    dsimp [r, w, doubledX, centerRoot]
    ring
  have hw : OnCurve c w (-(c^2)) := by
    simpa [w, c, OnCurve] using ((horizontal_points n d hd).1 2)
  have hy : -(c^2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ hc₀)
  have hrs : OnCurve c r s := tangent_point_on_curve hw hy
  obtain ⟨hpLower, hp, hpUpper⟩ := doubled_pair_positive hw hc hy
  change 0 < r-c at hpLower
  change 0 < r at hp
  change 0 < r+c at hpUpper
  have hs : s ≠ 0 := by
    intro hz
    have hcurve : s^2 = r*(r^2-c^2) := hrs
    rw [hz] at hcurve
    nlinarith only [hcurve, mul_pos hp (mul_pos hpLower hpUpper)]
  have he₀ : f.e ≠ 0 := by intro h; rw [h, zero_div] at hr; linarith
  have hδ : f.e^2-f.k^2 ≠ 0 := by
    intro h
    have hzero : (f.e/f.l)^2-(f.k/f.l)^2 = 0 := by
      rw [div_pow, div_pow, ← sub_div, h, zero_div]
    rw [hr, hk] at hzero
    nlinarith only [hzero, mul_pos hpLower hpUpper]
  have hf : fourthDenominator f ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) he₀) hδ
  have hden : (familyDenominator t : ℚ) = f.l * fourthDenominator f :=
    cast_family_denominator t
  have hD : familyDenominator t ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at hden
    exact (mul_ne_zero hl hf) hden.symm
  change familyDenominator t ≠ 0 ∧ OnCurve c r s ∧ s ≠ 0 ∧
    familyAbscissae t 0 = _ ∧ familyAbscissae t 1 = _ ∧
    familyAbscissae t 2 = doubledX c r s
  refine ⟨hD, hrs, hs, ?_, ?_, ?_⟩
  · rw [cast_family_abscissa, hden, rootFormula]
    change f.a * fourthDenominator f / (f.l * fourthDenominator f) = _
    rwa [mul_div_mul_right _ _ hf]
  · rw [cast_family_abscissa, hden, rootFormula]
    change f.b * fourthDenominator f / (f.l * fourthDenominator f) = _
    rwa [mul_div_mul_right _ _ hf]
  · rw [cast_family_abscissa, hden]
    change (f.e^2+f.k^2)^2/(f.l*(4*f.e*(f.e^2-f.k^2))) = doubledX c r s
    have hrs' : s^2 = r*(r^2-c^2) := hrs
    rw [doubledX, centerRoot, div_pow, mul_pow, hrs']
    rw [← hr, ← hk]
    have hp : (f.e/f.l)^2+(f.k/f.l)^2 = (f.e^2+f.k^2)/f.l^2 := by ring
    have hd : (f.e/f.l)^2-(f.k/f.l)^2 = (f.e^2-f.k^2)/f.l^2 := by ring
    rw [hp, hd]
    field_simp
    ring

theorem horizontal_double_secant_excludes_progression (t : ℚ)
    (hc : horizontalTwist (t.num : ℚ) (t.den : ℚ) ≠ 0) (middle : Fin 3) :
    let c := horizontalTwist (t.num : ℚ) (t.den : ℚ)
    let x := horizontalRoots (t.num : ℚ) (t.den : ℚ)
    let w := c*x 2
    let values : Fin 3 → ℚ :=
      ![doubledX c (c*x 0) (c^2), doubledX c (c*x 1) (c^2),
        doubledX c (doubledX c w (-(c^2))) (tangentY c w (-(c^2)))]
    3*values middle ≠ values 0 + values 1 + values 2 := by
  let c := horizontalTwist (t.num : ℚ) (t.den : ℚ)
  let x := horizontalRoots (t.num : ℚ) (t.den : ℚ)
  let w := c*x 2
  let values : Fin 3 → ℚ :=
    ![doubledX c (c*x 0) (c^2), doubledX c (c*x 1) (c^2),
      doubledX c (doubledX c w (-(c^2))) (tangentY c w (-(c^2)))]
  change 3*values middle ≠ values 0 + values 1 + values 2
  obtain ⟨hD, _, _, h0, h1, h2⟩ := horizontal_double_secant_realizes_abscissae t hc
  have same (i : Fin 3) : familyAbscissae t i = values i := by
    fin_cases i <;> first | exact h0 | exact h1 | exact h2
  simpa only [same] using no_progression_in_horizontal_double_secant t middle hD

#print axioms horizontal_points
#print axioms horizontal_seeds_distinct
#print axioms tangent_point_on_curve
#print axioms horizontal_double_secant_realizes_abscissae
#print axioms horizontal_double_secant_excludes_progression

end MagicSquares.Witness.Elliptic
