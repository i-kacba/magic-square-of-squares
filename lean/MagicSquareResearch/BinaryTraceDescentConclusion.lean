import MagicSquareResearch.BinaryTraceDescentHalving
import MagicSquareResearch.BinaryTraceDescentHeight
import MagicSquareResearch.BinaryTraceDescentSmall

/-! Rational point classification from the two cubic ideal class lists. -/
namespace BinaryTraceDescent
open WeierstrassCurve

set_option maxHeartbeats 1200000 in
private theorem double_abscissa {d X Y x y : ℚ} [NeZero d]
    (H : (model d).toAffine.Nonsingular X Y)
    (h : (model d).toAffine.Equation x y)
    (double : 2 • Affine.Point.some X Y H = Affine.Point.mk h) :
    x/d = dup (X/d) := by
  have E := (equation d X Y).mp H.1
  have Y0 := ordinate_ne_zero (NeZero.ne d) E
  have neY : Y ≠ (model d).toAffine.negY X Y := by
    simp [model,Affine.negY]
    exact fun e => Y0 (by linarith)
  have slope : (model d).toAffine.slope X X Y Y =
      (3*X^2+2*d*X+2*d^2)/(2*Y) := by
    rw [Affine.slope_of_Y_ne rfl neY]
    simp [model,Affine.negY,two_mul]
  rw [two_nsmul, Affine.Point.add_self_of_Y_ne neY] at double
  change Affine.Point.some _ _ _ = Affine.Point.some x y _ at double
  rw [Affine.Point.some.injEq] at double
  have xEq := double.1
  rw [Affine.addX,slope] at xEq
  simp [model] at xEq
  let N := X^4-4*d^2*X^2-8*d^3*X
  have a : (3*X^2+2*d*X+2*d^2)^2 = (x+d+2*X)*(2*Y)^2 := by
    rw [div_pow] at xEq
    apply (div_eq_iff (pow_ne_zero _ (mul_ne_zero (by norm_num) Y0))).mp
    linarith only [xEq]
  have screen : 4*Y^2*x = N := by
    dsimp [N]
    linear_combination -a-4*(d+2*X)*E
  have D0 : d ≠ 0 := NeZero.ne d
  have v0 : dupDen (X/d) 1 ≠ 0 := by
    simpa [dupDen] using normalized_cubic_no_root (X/d)
  rw [dup_eq_formula]
  apply (div_eq_div_iff D0 v0).mpr
  have lhs : d^3 * dupDen (X/d) 1 = 4*Y^2 := by
    rw [E]
    simp only [dupDen]
    field_simp [D0]
  have rhs : d^4 * dupNum (X/d) 1 = N := by
    simp only [dupNum,N]
    field_simp [D0]
  apply mul_left_cancel₀ (pow_ne_zero 3 D0)
  calc
    d^3*(x*dupDen (X/d) 1) = x*(d^3*dupDen (X/d) 1) := by ring
    _ = N := by rw [lhs, mul_comm, screen]
    _ = d^3*(dupNum (X/d) 1*d) := by rw [← rhs]; ring

private theorem height_nonneg (x : ℚ) : 0 ≤ height x :=
  (abs_nonneg _).trans (le_max_left ..)

private theorem abscissa_of_halves {d : ℤ} (hd : d=1 ∨ d= -5) [NeZero (d:ℚ)]
    (halves : ∀ P : (model (d:ℚ)).toAffine.Point,
      ∃ Q : (model (d:ℚ)).toAffine.Point, 2 • Q = P)
    {x y : ℚ} (h : y^2=x^3+(d:ℚ)*(x+d)^2) : x = 0 := by
  suffices claim : ∀ n : ℕ, ∀ {x y : ℚ}, y^2=x^3+(d:ℚ)*(x+d)^2 →
      (height (x/(d:ℚ))).toNat = n → x=0 by
    exact claim _ h rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y h hn
    by_cases small : height (x/(d:ℚ)) ≤ 5
    · apply small_abscissa hd h ((le_max_left ..).trans small)
      exact_mod_cast ((le_max_right ..).trans small :
        ((x/(d:ℚ)).den:ℤ) ≤ 5)
    have h' := (equation (d:ℚ) x y).mpr h
    obtain ⟨Q,H⟩ := halves (Affine.Point.mk h')
    cases Q with
    | zero =>
      exfalso
      change 2 • (0 : (model (d:ℚ)).toAffine.Point) = _ at H
      rw [nsmul_zero] at H
      exact Affine.Point.some_ne_zero _ H.symm
    | some X Y HY =>
      have dupE := double_abscissa HY h' H
      have growth := height_le_dup (X/(d:ℚ))
      rw [← dupE] at growth
      have lower : height (X/(d:ℚ)) < height (x/(d:ℚ)) := by
        by_contra! contra
        let a := height (x/(d:ℚ))
        let b := height (X/(d:ℚ))
        change ¬ a ≤ 5 at small
        have a6 : 6 ≤ a := by omega
        have a3 : 216 ≤ a^3 := by
          simpa using pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 6) a6 3
        have a0 : 0 ≤ a := le_trans (by decide) a6
        have pow := pow_le_pow_left₀ a0 contra 4
        nlinarith only [pow,growth,mul_le_mul_of_nonneg_right a3 a0,a6]
      have smaller : (height (X/(d:ℚ))).toNat < n := by
        rw [← hn]
        have := height_nonneg (X/(d:ℚ))
        omega
      have X0 := ih _ smaller ((equation (d:ℚ) X Y).mp HY.1) rfl
      have Z : dup 0 = 0 := by norm_num [dup_eq_formula,dupNum,dupDen]
      rw [X0,zero_div,Z] at dupE
      exact (div_eq_zero_iff.mp dupE).resolve_right (NeZero.ne (d:ℚ))

private theorem all_halves {d : ℤ} [NeZero (d:ℚ)]
    (plain : ∀ A B C : ℤ, IsCoprime A B → 0 < B →
      C^2=weightedCubic d A (B^2) → InClass d A B .plain) :
    ∀ P : (model (d:ℚ)).toAffine.Point, ∃ Q : (model (d:ℚ)).toAffine.Point, 2 • Q = P := by
  intro P
  cases P with
  | zero => exact ⟨0,nsmul_zero _⟩
  | some x y h =>
    obtain ⟨A,B,C,bp,cop,X,_,H⟩ := primitive_coordinates d ((equation _ _ _).mp h.1)
    exact half_of_plain bp.ne' X (plain A B C cop bp H) h.1

local instance : NeZero ((1:ℤ):ℚ) := ⟨by norm_num⟩

def OneClassList : Prop :=
  ∀ A B C : ℤ, IsCoprime A B → 0 < B →
    C^2=weightedCubic 1 A (B^2) → InClass 1 A B .plain ∨ InClass 1 A B .theta

theorem rational_one_of_classes (classes : OneClassList) {x y : ℚ} (h : y^2=x^3+(x+1)^2) : x=0 := by
  have H := all_halves (d:=1) fun _ _ _ cop bp H =>
    one_plain_of_classes cop H (classes _ _ _ cop bp H)
  exact abscissa_of_halves (d:=1) (x:=x) (y:=y) (Or.inl rfl) H (by simpa using h)

local instance : NeZero ((-5:ℤ):ℚ) := ⟨by norm_num⟩

def MinusFiveClassList : Prop :=
  ∀ A B C : ℤ, IsCoprime A B → 0 < B →
    C^2=weightedCubic (-5) A (B^2) →
    InClass (-5) A B .plain ∨ InClass (-5) A B .theta ∨
      InClass (-5) A B .pi ∨ InClass (-5) A B .thetaPi

theorem rational_minus_five_of_classes (classes : MinusFiveClassList) {x y : ℚ} (h : y^2=x^3-5*(x-5)^2) : False := by
  have H := all_halves (d:= -5) fun _ _ _ cop bp H =>
    minus_five_plain_of_classes cop H (classes _ _ _ cop bp H)
  have X : x=0 :=
    abscissa_of_halves (d:= -5) (x:=x) (y:=y) (Or.inr rfl) H (by push_cast; linear_combination h)
  subst x
  nlinarith only [h,sq_nonneg y]

theorem rational_one_points_of_classes (classes : OneClassList) (x y : ℚ) :
    y^2=x^3+(x+1)^2 ↔ x=0 ∧ (y=1 ∨ y= -1) := by
  constructor
  · intro h
    have X := rational_one_of_classes classes h
    subst x
    exact ⟨rfl, one_ordinate h⟩
  · rintro ⟨rfl,rfl | rfl⟩ <;> norm_num

#print axioms rational_one_points_of_classes
#print axioms rational_one_of_classes
#print axioms rational_minus_five_of_classes
end BinaryTraceDescent

