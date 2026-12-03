import MagicSquareResearch.BinaryTraceDescentLocal

/-! Explicit halving in the cubic order. The only arithmetic input is that
the primitive numerator represents the plain square class. -/
namespace BinaryTraceDescent
open WeierstrassCurve

/-- An affine rational point on an integral monic cubic has a squared
abscissa denominator and a cubed ordinate denominator. -/
theorem primitive_coordinates (d : ℤ) {x y : ℚ}
    (h : y^2 = x^3+(d:ℚ)*(x+d)^2) :
    ∃ (A B C : ℤ), 0 < B ∧ IsCoprime A B ∧
      x = (A:ℚ)/(B:ℚ)^2 ∧ y = (C:ℚ)/(B:ℚ)^3 ∧
      C^2 = weightedCubic d A (B^2) := by
  let D : ℤ := x.den
  let a := x.num
  let n := weightedCubic d a D
  have Dpos : 0 < D := by dsimp [D]; exact_mod_cast x.den_pos
  have D0 : (D:ℚ) ≠ 0 := by exact_mod_cast Dpos.ne'
  have cp : IsCoprime a D := Int.isCoprime_iff_nat_coprime.mpr
    (by simpa [a,D] using x.reduced)
  have np : IsCoprime n D := by
    obtain ⟨r,s,hs⟩ := cp.pow_left (m:=3)
    refine ⟨r, s-r*d*(a+d*D)^2, ?_⟩
    dsimp [n, weightedCubic]
    linear_combination hs
  have xd : x = (a:ℚ)/(D:ℚ) := (Rat.num_div_den x).symm
  have eq : y^2 = (n:ℚ)/((D^3:ℤ):ℚ) := by
    rw [h,xd]
    simp only [n,weightedCubic,Int.cast_add,Int.cast_mul,Int.cast_pow]
    field_simp [D0]
  have cp3 := np.pow_right (n:=3)
  have den := Rat.den_div_eq_of_coprime (pow_pos Dpos 3)
    (Int.isCoprime_iff_nat_coprime.mp cp3)
  rw [← eq, pow_two, Rat.mul_self_den] at den
  have den' : x.den^3 = y.den^2 := by
    have H : ((x.den^3:ℕ):ℤ) = ((y.den^2:ℕ):ℤ) := by
      push_cast
      simpa [D,pow_two] using den.symm
    exact Int.ofNat.inj H
  obtain ⟨b,hb,hc⟩ := Nat.exists_eq_pow_of_exponent_coprime_of_pow_eq_pow
    (by decide : Nat.Coprime 3 2) den'
  have bp : 0 < b := by
    by_contra! h
    have B : b=0 := by omega
    have := x.den_pos
    simp [B] at hb
  have X : x = (a:ℚ)/(b:ℚ)^2 := by
    calc
      x = (a:ℚ)/(D:ℚ) := xd
      _ = _ := by dsimp [D]; simp [hb]
  have Y : y = (y.num:ℚ)/(b:ℚ)^3 := by
    calc
      y = (y.num:ℚ)/(y.den:ℚ) := (Rat.num_div_den y).symm
      _ = _ := by simp [hc]
  have B0 : (b:ℚ) ≠ 0 := by exact_mod_cast bp.ne'
  have intEq : y.num^2 = weightedCubic d a ((b:ℤ)^2) := by
    have H := h
    rw [X,Y] at H
    field_simp [B0] at H
    have HH : (y.num:ℚ)^2=weightedCubic (d:ℚ) (a:ℚ) ((b:ℚ)^2) := by
      dsimp [weightedCubic]
      linear_combination H
    exact_mod_cast (show (y.num:ℚ)^2 = ((weightedCubic d a ((b:ℤ)^2):ℤ):ℚ) by
      push_cast [weightedCubic]
      exact HH)
  refine ⟨a,b,y.num,by exact_mod_cast bp,?_,?_,?_,intEq⟩
  · apply cp.of_isCoprime_of_dvd_right
    refine ⟨b,?_⟩
    dsimp [D]
    exact_mod_cast (show x.den = b*b by simpa [pow_two] using hb)
  · simpa using X
  · simpa using Y

private def sum1 (u v w : ℚ) : ℚ := 3*u-v-3*w

private def sum2 (u v w : ℚ) : ℚ :=
  u*(u-2*w)+w*v + u*(u-v-w)-(-v+w)*w +
    (u-2*w)*(u-v-w)-(-2*v+w)*(v-w)

private def sum3 (u v w : ℚ) : ℚ :=
  u*((u-2*w)*(u-v-w)-(-2*v+w)*(v-w)) +
    w*(v*(u-v-w)-(-2*v+w)*w) + (-v+w)*(v*(v-w)-(u-2*w)*w)

/-- Elementary symmetric polynomials on the conjugates of a square. -/
private theorem invariants (u v w : ℚ) :
    let a := squareCoeffs .plain u v w
    sum1 a.1 a.2.1 a.2.2 = sum1 u v w ^ 2 - 2*sum2 u v w ∧
    sum2 a.1 a.2.1 a.2.2 = sum2 u v w ^ 2 - 2*sum1 u v w * sum3 u v w ∧
    sum3 a.1 a.2.1 a.2.2 = sum3 u v w ^ 2 := by
  dsimp only [squareCoeffs,representative,mulCoeffs,sum1,sum2,sum3]
  constructor
  · ring
  constructor <;> ring

private theorem finite_invariants {d x y u v w : ℚ}
    (hy : y^2 = x^3+d*(x+d)^2)
    (hs : squareCoeffs .plain u v w = (x,-d,0)) :
    ∃ s t : ℚ, s^2 = 3*x+d+2*t ∧ t^2+2*s*y = 3*x^2+2*d*x+2*d^2 := by
  have H := invariants u v w
  dsimp only at H
  rw [hs] at H
  obtain ⟨H₁,H₂,H₃⟩ := H
  have n : sum3 u v w ^ 2 = y^2 := by
    rw [← H₃,hy]
    dsimp [sum3]
    ring
  have E₁ : sum1 u v w ^ 2 = 3*x+d+2*sum2 u v w := by
    dsimp [sum1] at H₁ ⊢
    linear_combination -H₁
  have E₂ : sum2 u v w ^ 2 - 2*sum1 u v w*sum3 u v w = 3*x^2+2*d*x+2*d^2 := by
    rw [← H₂]
    dsimp [sum2]
    ring
  have f : (sum3 u v w-y)*(sum3 u v w+y)=0 := by linear_combination n
  rcases mul_eq_zero.mp f with f | f
  · refine ⟨-sum1 u v w,sum2 u v w,by simpa using E₁,?_⟩
    have n' : sum3 u v w = y := sub_eq_zero.mp f
    rw [n'] at E₂
    linear_combination E₂
  · refine ⟨sum1 u v w,sum2 u v w,E₁,?_⟩
    have n' : sum3 u v w = -y := eq_neg_of_add_eq_zero_left f
    rw [n'] at E₂
    linear_combination E₂

set_option maxHeartbeats 1600000 in
private theorem halves_of_invariants {d x y s t : ℚ} [NeZero d]
    (h : (model d).toAffine.Equation x y)
    (h₁ : s^2 = 3*x+d+2*t) (h₂ : t^2+2*s*y = 3*x^2+2*d*x+2*d^2) :
    ∃ Q : (model d).toAffine.Point, 2 • Q = Affine.Point.mk h := by
  let X := x+t
  let Y := -y-s*t
  have hy := (equation d x y).mp h
  have HY : Y^2 = X^3+d*(X+d)^2 := by
    dsimp [X,Y]
    linear_combination hy+t^2*h₁+t*h₂
  have HYe := (equation d X Y).mpr HY
  have Y0 := ordinate_ne_zero (NeZero.ne d) HY
  have neq : Y ≠ (model d).toAffine.negY X Y := by
    simp only [model, toAffine, Affine.negY, zero_mul, sub_zero]
    exact fun E => Y0 (by linarith)
  have der : 3*X^2+2*d*X+2*d^2 = -s*(Y+Y) := by
    dsimp [X,Y]
    linear_combination -2*t*h₁-h₂
  have slope : (model d).toAffine.slope X X Y Y = -s := by
    rw [Affine.slope_of_Y_ne rfl neq]
    simp only [model,toAffine,Affine.negY,zero_mul,sub_zero,sub_neg_eq_add]
    exact (div_eq_iff (by rw [← two_mul Y]; exact mul_ne_zero (by norm_num) Y0)).mpr der
  have XX : (model d).toAffine.addX X X (-s) = x := by
    simp only [Affine.addX,model,toAffine,neg_sq,X]
    linarith only [h₁]
  have YY : (model d).toAffine.addY X X Y (-s) = y := by
    rw [Affine.addY,Affine.negAddY,XX]
    simp only [Affine.negY,model,toAffine,zero_mul,sub_zero]
    dsimp [X,Y]
    ring
  refine ⟨Affine.Point.mk HYe,?_⟩
  rw [two_nsmul]
  change Affine.Point.some X Y _ + Affine.Point.some X Y _ = Affine.Point.some x y _
  rw [Affine.Point.add_self_of_Y_ne neq]
  rw [Affine.Point.some.injEq]
  simpa only [slope] using (show (model d).toAffine.addX X X (-s) = x ∧
    (model d).toAffine.addY X X Y (-s) = y from ⟨XX,YY⟩)

private theorem plain_of_integral {d A B : ℤ} {x : ℚ} (B0 : B ≠ 0)
    (X : x = (A:ℚ)/(B:ℚ)^2) (c : InClass d A B .plain) :
    ∃ u v w : ℚ, squareCoeffs .plain u v w = (x,-(d:ℚ),0) := by
  obtain ⟨u,v,w,H⟩ := c
  have Bq : (B:ℚ) ≠ 0 := by exact_mod_cast B0
  have castH := congrArg (fun p : Coeffs ℤ => ((p.1:ℚ),(p.2.1:ℚ),(p.2.2:ℚ))) H
  have Hq : squareCoeffs .plain (u:ℚ) (v:ℚ) (w:ℚ) = ((A:ℚ),-(d:ℚ)*(B:ℚ)^2,0) := by
    simpa [squareCoeffs,representative,mulCoeffs] using castH
  refine ⟨(u:ℚ)/B,(v:ℚ)/B,(w:ℚ)/B,?_⟩
  have scale : squareCoeffs .plain ((u:ℚ)/B) (v/B) (w/B) =
      let p := squareCoeffs .plain (u:ℚ) (v:ℚ) (w:ℚ)
      (p.1/(B:ℚ)^2,p.2.1/(B:ℚ)^2,p.2.2/(B:ℚ)^2) := by
    simp only [squareCoeffs,representative,mulCoeffs,Prod.mk.injEq]
    constructor
    · field_simp
    constructor <;> field_simp
  rw [scale,Hq,X]
  simp only [zero_div, Prod.mk.injEq, true_and, and_true]
  field_simp

/-- Every solution in the plain integral class has a rational half. -/
theorem half_of_plain {d A B : ℤ} {x y : ℚ} [NeZero (d:ℚ)]
    (B0 : B ≠ 0) (X : x = (A:ℚ)/(B:ℚ)^2) (inPlain : InClass d A B .plain)
    (h : (model (d:ℚ)).toAffine.Equation x y) :
    ∃ Q : (model (d:ℚ)).toAffine.Point, 2 • Q = Affine.Point.mk h := by
  obtain ⟨u,v,w,S⟩ := plain_of_integral B0 X inPlain
  obtain ⟨s,t,H₁,H₂⟩ := finite_invariants ((equation _ _ _).mp h) S
  exact halves_of_invariants h H₁ H₂

#print axioms primitive_coordinates
#print axioms half_of_plain
end BinaryTraceDescent

