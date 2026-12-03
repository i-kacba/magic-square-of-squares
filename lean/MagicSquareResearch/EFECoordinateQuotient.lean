import MagicSquareResearch.EFECoordinateGenus

namespace ThreePrimeResidual.EFECoordinateQuotient
open EFECoordinateGenus

def cayleyEquation {R : Type*} [CommRing R] (m n : R) : R :=
  5*m^4*n^3-7*m^4*n+2*m^3*n^2-6*m^3+4*m^2*n^3+4*m^2*n+
    10*m*n^2+2*m-9*n^3+3*n

def quartic {R : Type*} [CommRing R] (X Y Z : R) : R :=
  5*Y*Z^3+(4*Y^2+2*X*Y-7*X^2)*Z^2+
    (-9*Y^3+10*X*Y^2+4*X^2*Y-6*X^3)*Z+3*X^2*Y^2+2*X^3*Y

theorem quartic_invariants {R : Type*} [CommRing R] (m n : R) :
    quartic m n (m^2*n) = m^2*n*cayleyEquation m n := by
  unfold quartic cayleyEquation
  ring

theorem cayley_odd {R : Type*} [CommRing R] (m n : R) :
    cayleyEquation (-m) (-n) = -cayleyEquation m n := by
  unfold cayleyEquation
  ring

def projectedHom {R : Type*} [CommRing R] (W V U N : R) : R :=
  W^4*U*N^2+W^3*V*(U^3-2*U^2*N+2*U*N^2-2*N^3)+
    W^2*V^2*(-U^2*N+U*N^2)+W*V^3*(2*U^3-2*U^2*N+2*U*N^2-N^3)-V^4*U^2*N

theorem projected_dehom {K : Type*} [Field K] (W V U N : K) (hV : V ≠ 0) (hN : N ≠ 0) :
    projectedHom W V U N = V^4*N^3*projectedA (W/V) (U/N) := by
  unfold projectedHom projectedA
  field_simp [hV,hN]

theorem cayley_identity {R : Type*} [CommRing R] (J m n : R) (h : J^2 = -1) :
    projectedHom (1+J*m) (1-J*m) (1+J*n) (1-J*n) = 2*J*cayleyEquation m n := by
  have h3 : J^3 = -J := by rw [pow_succ,h]; ring
  have h4 : J^4 = 1 := by rw [pow_succ,h3,neg_mul,← pow_two,h]; ring
  have h5 : J^5 = J := by rw [pow_succ,h4,one_mul]
  have h6 : J^6 = -1 := by rw [pow_succ,h5,← pow_two,h]
  have h7 : J^7 = -J := by rw [pow_succ,h6]; ring
  unfold projectedHom cayleyEquation
  ring_nf
  simp only [h3,h5,h7]
  ring

theorem reciprocal_fixed_values :
    projectedA (1:ℚ) 1 = 0 ∧ projectedA (-1:ℚ) 1 = 0 ∧
    projectedA (1:ℚ) (-1) = -18 ∧ projectedA (-1:ℚ) (-1) = 10 := by
  norm_num [projectedA]

theorem quotient_coordinate_lines {R : Type*} [CommRing R] (X Y Z : R) :
    quartic 0 Y Z = Y*Z*(Z-Y)*(5*Z+9*Y) ∧
    quartic X 0 Z = -X^2*Z*(7*Z+6*X) ∧
    quartic X Y 0 = X^2*Y*(3*Y+2*X) := by
  constructor
  · unfold quartic
    ring
  · constructor <;> unfold quartic <;> ring

def TorusSquare (u v : ℚ) : Prop :=
  ∃ x y : ℚ, x^2+y^2=1 ∧ x^2-y^2=u ∧ 2*x*y=v

theorem torus_square_iff_half (u v : ℚ) (h : u^2+v^2=1) :
    TorusSquare u v ↔ ∃ z : ℚ, z^2=(1+u)/2 := by
  constructor
  · rintro ⟨x,y,hN,hU,_⟩
    exact ⟨x,by linear_combination (hN+hU)/2⟩
  · rintro ⟨z,hz⟩
    by_cases hz0 : z=0
    · have hU : u = -1 := by rw [hz0] at hz; linear_combination -2*hz
      have hV : v = 0 := by rw [hU] at h; nlinarith
      exact ⟨0,1,by norm_num,by rw [hU]; norm_num,by rw [hV]; norm_num⟩
    · let y : ℚ := v/(2*z)
      have hd : 2*z ≠ 0 := mul_ne_zero (by norm_num) hz0
      have hy : 2*z*y=v := div_mul_cancel₀ _ hd |> fun h' => by
        simpa [y,mul_comm] using h'
      have hcomp : y^2 = (1-u)/2 := by
        have hprod : 4*z^2*y^2=v^2 := by rw [←hy]; ring
        apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4:ℚ) ≠ 0) (pow_ne_zero 2 hz0))
        linear_combination hprod+h-(1-u)*2*hz
      refine ⟨z,y,?_,?_,hy⟩
      · linear_combination hz+hcomp
      · linear_combination hz-hcomp

def cayleyRe (m : ℚ) : ℚ := (1-m^2)/(1+m^2)
def cayleyIm (m : ℚ) : ℚ := (2*m)/(1+m^2)

theorem cayley_unit (m : ℚ) : cayleyRe m ^ 2 + cayleyIm m ^ 2 = 1 := by
  have h : 0 < 1+m^2 := by positivity
  unfold cayleyRe cayleyIm
  field_simp
  ring

theorem cayley_torus_square (m : ℚ) :
    TorusSquare (cayleyRe m) (cayleyIm m) ↔ ∃ L : ℚ, L^2=1+m^2 := by
  rw [torus_square_iff_half _ _ (cayley_unit m)]
  have hd : 1+m^2 ≠ 0 := by positivity
  have hval : (1+cayleyRe m)/2 = (1+m^2)⁻¹ := by
    unfold cayleyRe
    field_simp
    ring
  rw [hval]
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z⁻¹,by rw [inv_pow,hz,inv_inv]⟩
  · rintro ⟨z,hz⟩
    exact ⟨z⁻¹,by rw [inv_pow,hz]⟩

/-- A rational projective quotient point can lift to the rational Cayley chart
only when Z/Y is the square of the first Cayley coordinate. -/
theorem square_chart_lift {X Y Z : ℚ} (hX : X ≠ 0) (hY : Y ≠ 0)
    (hF : quartic X Y Z = 0) :
    (∃ m n : ℚ, m ≠ 0 ∧ n ≠ 0 ∧ cayleyEquation m n = 0 ∧
      m*Y = n*X ∧ m^2*Y = Z) ↔ ∃ m : ℚ, m ≠ 0 ∧ m^2 = Z/Y := by
  constructor
  · rintro ⟨m,_,hm,_,_,_,hz⟩
    exact ⟨m,hm,(eq_div_iff hY).mpr hz⟩
  · rintro ⟨m,hm,hz⟩
    let n := m*Y/X
    have hn : n ≠ 0 := div_ne_zero (mul_ne_zero hm hY) hX
    have he : m^2*Y = Z := (eq_div_iff hY).mp hz
    have hscale : n*X=m*Y := div_mul_cancel₀ _ hX
    have hsc : quartic (m*X) (n*X) ((m^2*n)*X) = 0 := by
      rw [hscale,show m^2*n*X = m*Z by linear_combination m^2*hscale+m*he]
      calc quartic (m*X) (m*Y) (m*Z) = m^4*quartic X Y Z := by unfold quartic; ring
        _ = 0 := by rw [hF,mul_zero]
    have hhom : quartic (m*X) (n*X) ((m^2*n)*X) = X^4 * quartic m n (m^2*n) := by
      unfold quartic
      ring
    rw [hhom,quartic_invariants] at hsc
    have hq := (mul_eq_zero.mp ((mul_eq_zero.mp hsc).resolve_left (pow_ne_zero 4 hX))).resolve_left
      (mul_ne_zero (pow_ne_zero 2 hm) hn)
    exact ⟨m,n,hm,hn,hq,hscale.symm,he⟩

def TorusFourth (u v : ℚ) : Prop :=
  ∃ x y : ℚ, TorusSquare x y ∧ x^2+y^2=1 ∧ x^2-y^2=u ∧ 2*x*y=v

theorem cayley_square_roots (m x y : ℚ) :
    (x^2+y^2=1 ∧ x^2-y^2=cayleyRe m ∧ 2*x*y=cayleyIm m) ↔
      x^2=(1+m^2)⁻¹ ∧ y=m*x := by
  have hd : 1+m^2 ≠ 0 := by positivity
  have hre : (1+cayleyRe m)/2 = (1+m^2)⁻¹ := by
    unfold cayleyRe
    field_simp
    ring
  have him : cayleyIm m = 2*m*(1+m^2)⁻¹ := by
    unfold cayleyIm
    rw [div_eq_mul_inv]
  constructor
  · rintro ⟨hn,hu,hv⟩
    have hx : x^2=(1+m^2)⁻¹ := by linear_combination (hn+hu)/2+hre
    have hx0 : x ≠ 0 := by
      intro he
      exact hd ((by simpa [he] using hx : (0:ℚ)=1+m^2).symm)
    refine ⟨hx,?_⟩
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℚ)≠0) hx0)
    linear_combination hv+him-2*m*hx
  · rintro ⟨hx,rfl⟩
    have hsum : (1+m^2)*x^2=1 := by rw [hx,mul_inv_cancel₀ hd]
    have hn : x^2+(m*x)^2=1 := by linear_combination hsum
    refine ⟨hn,?_,?_⟩
    · linear_combination 2*hx-hn-2*hre
    · linear_combination 2*m*hx-him

/-- Two explicit rational square tests for a fourth-power phase. -/
theorem cayley_torus_fourth (m : ℚ) :
    TorusFourth (cayleyRe m) (cayleyIm m) ↔
      ∃ L B : ℚ, L^2=1+m^2 ∧ B^2=(1+L⁻¹)/2 := by
  constructor
  · rintro ⟨x,y,hs,hn,hu,hv⟩
    obtain ⟨B,hB⟩ := (torus_square_iff_half _ _ hn).mp hs
    have hx := (cayley_square_roots m x y).mp ⟨hn,hu,hv⟩
    exact ⟨x⁻¹,B,by rw [inv_pow,hx.1,inv_inv],by simpa only [inv_inv] using hB⟩
  · rintro ⟨L,B,hL,hB⟩
    have hx : (L⁻¹)^2=(1+m^2)⁻¹ := by rw [inv_pow,hL]
    have h := (cayley_square_roots m L⁻¹ (m*L⁻¹)).mpr ⟨hx,rfl⟩
    exact ⟨L⁻¹,m*L⁻¹,(torus_square_iff_half _ _ h.1).mpr ⟨B,hB⟩,h⟩


theorem projected_axis_slices {R : Type*} [CommRing R] (u : R) :
    projectedA 1 u = 3*(u-1)*(u^2-u+1) ∧
    projectedA (-1) u = -(u-1)*(3*u^2+u+3) := by
  constructor <;> unfold projectedA <;> ring

/-- On the norm-one torus over F₇, w is a fourth power and u is a square
in a group of order eight. These identities force u = 1. -/
theorem projected_seven_filter {K : Type*} [Field K]
    (h3 : (3:K) ≠ 0) (h5 : (5:K) ≠ 0)
    {w u : K} (hw : w^2=1) (hu : u^4=1) (h : projectedA w u=0) :
    (w=1 ∨ w = -1) ∧ u=1 := by
  have hw' : w=1 ∨ w = -1 := by
    have hh : (w-1)*(w+1)=0 := by linear_combination hw
    exact (mul_eq_zero.mp hh).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  refine ⟨hw',?_⟩
  by_contra hn
  have hdiv : (u-1)*((u+1)*(u^2+1))=0 := by linear_combination hu
  have un : u ≠ 0 := by rintro rfl; norm_num at hu
  have hcase : u = -1 ∨ u^2 = -1 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hdiv).resolve_left (sub_ne_zero.mpr hn))).imp
      eq_neg_of_add_eq_zero_left eq_neg_of_add_eq_zero_left
  rcases hw' with rfl | rfl
  · rw [(projected_axis_slices u).1] at h
    have he := (mul_eq_zero.mp h).resolve_left (mul_ne_zero h3 (sub_ne_zero.mpr hn))
    rcases hcase with hh | hh
    · apply h3
      rw [hh] at he
      linear_combination he
    · exact un (by linear_combination -he+hh)
  · rw [(projected_axis_slices u).2] at h
    have he := (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr (sub_ne_zero.mpr hn))
    rcases hcase with hh | hh
    · apply h5
      rw [hh] at he
      linear_combination he
    · exact un (by linear_combination he-3*hh)

private theorem not_int_square_of_mod_four_three {n : ℤ} (h : (n : ZMod 4) = 3) :
    ¬ IsSquare n := by
  rintro ⟨z,hz⟩
  have hm := congrArg (fun x : ℤ => (x : ZMod 4)) hz
  change (n : ZMod 4) = ((z*z : ℤ) : ZMod 4) at hm
  rw [h,Int.cast_mul] at hm
  have cert : ∀ a : ZMod 4, (3 : ZMod 4) ≠ a*a := by decide
  exact cert _ hm

/-- Values of Z/Y at the six off-axis points found by the exact bounded scan. -/
theorem scanned_values_not_squares :
    ¬ IsSquare (-1:ℚ) ∧ ¬ IsSquare (3:ℚ) ∧ ¬ IsSquare ((-45:ℚ)/29) ∧
      ¬ IsSquare ((3:ℚ)/5) ∧ ¬ IsSquare ((49:ℚ)/31) := by
  have h3 : ¬ IsSquare (3:ℤ) := not_int_square_of_mod_four_three (by decide)
  refine ⟨not_isSquare_of_neg (by norm_num), ?_, not_isSquare_of_neg (by norm_num), ?_, ?_⟩
  · intro hn
    exact h3 (Rat.isSquare_iff.mp hn).1
  · intro hn
    have he := (Rat.isSquare_iff.mp hn).1
    have e : (3:ℚ)/5 = Rat.divInt 3 5 := by rw [Rat.divInt_eq_div]; norm_num
    have num : ((3:ℚ)/5).num = 3 := by rw [e,Rat.num_divInt]; decide
    rw [num] at he
    exact h3 he
  · intro hn
    have he := (Rat.isSquare_iff.mp hn).2
    have e : (49:ℚ)/31 = Rat.divInt 49 31 := by rw [Rat.divInt_eq_div]; norm_num
    have den : ((49:ℚ)/31).den = 31 := by rw [e,Rat.den_divInt]; decide
    rw [den,← Int.isSquare_natCast_iff] at he
    exact (not_int_square_of_mod_four_three (n:=31) (by decide)) he

/-- The non-axis line containing the two colliding points is tangent at [0:1:1]. -/
theorem chabauty_tangent_section {R : Type*} [CommRing R] (h k : R) :
    quartic (7*h) k (k-6*h) = 32*h^2*k*(31*h+3*k) := by
  unfold quartic
  ring

theorem chabauty_marked_points :
    quartic (3:ℚ) (-2) 0 = 0 ∧ quartic (0:ℚ) 0 1 = 0 ∧
    quartic (7:ℚ) 0 (-6) = 0 ∧ quartic (0:ℚ) 1 0 = 0 ∧
    quartic (21:ℚ) (-31) (-49) = 0 ∧
    quartic (0:ℚ) 1 1 = 0 ∧ quartic (0:ℚ) 5 (-9) = 0 := by
  norm_num [quartic]


#print axioms quartic_invariants
#print axioms cayley_identity
#print axioms reciprocal_fixed_values
#print axioms quotient_coordinate_lines
#print axioms torus_square_iff_half
#print axioms cayley_torus_square
#print axioms cayley_torus_fourth
#print axioms square_chart_lift
#print axioms projected_seven_filter
#print axioms scanned_values_not_squares
#print axioms chabauty_tangent_section
#print axioms chabauty_marked_points

end ThreePrimeResidual.EFECoordinateQuotient
