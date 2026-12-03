import MagicSquareResearch.HeavyCornerElevenSquares
import MagicSquareResearch.HeavyCornerElevenHeight

/-! Explicit halving on the affine model of X₁(11). -/
namespace HeavyCornerEleven
open CubicField

/-- An affine rational point on an integral monic cubic has a squared
abscissa denominator and a cubed ordinate denominator. -/
theorem primitive_coordinates {x y : ℚ}
    (h : y^2 = x^3-4*x^2+16) :
    ∃ (A B C : ℤ), 0 < B ∧ IsCoprime A B ∧
      x = (A:ℚ)/(B:ℚ)^2 ∧ y = (C:ℚ)/(B:ℚ)^3 ∧
      C^2 = normForm A (B^2) := by
  let D : ℤ := x.den
  let a := x.num
  let n := normForm a D
  have Dpos : 0 < D := by dsimp [D]; exact_mod_cast x.den_pos
  have D0 : (D:ℚ) ≠ 0 := by exact_mod_cast Dpos.ne'
  have cp : IsCoprime a D := Int.isCoprime_iff_nat_coprime.mpr
    (by simpa [a,D] using x.reduced)
  have np : IsCoprime n D := by
    obtain ⟨r,s,hs⟩ := cp.pow_left (m:=3)
    refine ⟨r, s-r*(-4*a^2+16*D^2), ?_⟩
    dsimp [n, normForm]
    linear_combination hs
  have xd : x = (a:ℚ)/(D:ℚ) := (Rat.num_div_den x).symm
  have eq : y^2 = (n:ℚ)/((D^3:ℤ):ℚ) := by
    rw [h,xd]
    dsimp only [n,normForm]
    push_cast
    field_simp [D0] <;> ring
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
  have intEq : y.num^2 = normForm a ((b:ℤ)^2) := by
    have H := h
    rw [X,Y] at H
    field_simp [B0] at H
    have HH : (y.num:ℚ)^2=normForm (a:ℚ) ((b:ℚ)^2) := by
      dsimp [normForm]
      linear_combination H
    exact_mod_cast (show (y.num:ℚ)^2 = ((normForm a ((b:ℤ)^2):ℤ):ℚ) by
      push_cast [normForm]
      exact HH)
  refine ⟨a,b,y.num,by exact_mod_cast bp,?_,?_,?_,intEq⟩
  · apply cp.of_isCoprime_of_dvd_right
    refine ⟨b,?_⟩
    dsimp [D]
    exact_mod_cast (show x.den = b*b by simpa [pow_two] using hb)
  · simpa using X
  · simpa using Y


private def sum1 (u v w : ℚ) : ℚ := 3*u+2*v+4*w

private def sum2 (u v w : ℚ) : ℚ :=
  u*u+2*w*v + u*(u+2*v+4*w)-(-2*v-4*w)*w +
    u*(u+2*v+4*w)+2*w*(v+2*w)

private def sum3 (u v w : ℚ) : ℚ :=
  u*(u*(u+2*v+4*w)+2*w*(v+2*w)) +
    2*w*(v*(u+2*v+4*w)+2*w^2) + (-2*v-4*w)*(v*(v+2*w)-u*w)

/-- Elementary symmetric polynomials on the conjugates of a square. -/
private theorem invariants (u v w : ℚ) :
    let a := mulCoeffs (u,v,w) (u,v,w)
    sum1 a.1 a.2.1 a.2.2 = sum1 u v w ^ 2 - 2*sum2 u v w ∧
    sum2 a.1 a.2.1 a.2.2 = sum2 u v w ^ 2 - 2*sum1 u v w * sum3 u v w ∧
    sum3 a.1 a.2.1 a.2.2 = sum3 u v w ^ 2 := by
  dsimp only [mulCoeffs,sum1,sum2,sum3]
  constructor
  · ring
  constructor <;> ring

private theorem finite_invariants {x y u v w : ℚ}
    (hy : y^2 = x^3-4*x^2+16)
    (hs : mulCoeffs (u,v,w) (u,v,w) = (x,-2,0)) :
    ∃ s t : ℚ, s^2 = 3*x-4+2*t ∧ t^2+2*s*y = 3*x^2-8*x := by
  have H := invariants u v w
  dsimp only at H
  rw [hs] at H
  obtain ⟨H₁,H₂,H₃⟩ := H
  have n : sum3 u v w ^ 2 = y^2 := by
    rw [← H₃,hy]
    dsimp [sum3]
    ring
  have E₁ : sum1 u v w ^ 2 = 3*x-4+2*sum2 u v w := by
    dsimp [sum1] at H₁ ⊢
    linear_combination -H₁
  have E₂ : sum2 u v w ^ 2 - 2*sum1 u v w*sum3 u v w = 3*x^2-8*x := by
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


private theorem rational_square_coefficients {A B : ℤ} {X : ℚ} (B0 : B ≠ 0)
    (Q : X = (A:ℚ)/(B:ℚ)^2) {s : O} (h : numerator 2 A B = s^2) :
    ∃ u v w : ℚ, mulCoeffs (u,v,w) (u,v,w) = (X,-2,0) := by
  have H : numerator 2 A B = interpret root (mapCoeffs (Int.castRingHom O) (1,0,0))*s^2 := by
    simpa [mapCoeffs,interpret] using h
  obtain ⟨⟨u,v,w⟩,S⟩ := numeral_representation (1,0,0) H
  have S' : mulCoeffs (u,v,w) (u,v,w) = (A,-2*B^2,0) := by
    simpa [mulCoeffs] using S
  let f := Int.castRingHom ℚ
  have E : mapCoeffs f (mulCoeffs (u,v,w) (u,v,w)) = mapCoeffs f (A,-2*B^2,0) :=
    congrArg (mapCoeffs f) S'
  rw [map_mulCoeffs] at E
  have T (s : Coeffs ℤ) : mapCoeffs f s = ((s.1:ℚ),(s.2.1:ℚ),(s.2.2:ℚ)) := rfl
  simp only [T,Int.cast_mul,Int.cast_neg,Int.cast_pow,Int.cast_zero,Int.cast_ofNat] at E
  have Bq : (B:ℚ) ≠ 0 := by exact_mod_cast B0
  let p : Coeffs ℚ := ((u:ℚ)/B,(v:ℚ)/B,(w:ℚ)/B)
  refine ⟨p.1,p.2.1,p.2.2,?_⟩
  have scale : mulCoeffs p p =
      let k := mulCoeffs ((u:ℚ),(v:ℚ),(w:ℚ)) ((u:ℚ),(v:ℚ),(w:ℚ))
      (k.1/(B:ℚ)^2,k.2.1/(B:ℚ)^2,k.2.2/(B:ℚ)^2) := by
    simp only [p,mulCoeffs,Prod.mk.injEq]
    constructor
    · field_simp
    constructor <;> field_simp
  change mulCoeffs p p = _
  rw [scale,E,Q]
  simp only [zero_div,Prod.mk.injEq,true_and,and_true]
  field_simp

theorem half_abscissa {x z : ℚ} (h : z^2=4*x^3-4*x^2+1) :
    ∃ u v : ℚ, v^2=4*u^3-4*u^2+1 ∧ dup u=x := by
  let X := 4*x
  let Y := 4*z
  have hXY : Y^2=X^3-4*X^2+16 := by
    dsimp [X,Y]
    linear_combination 16*h
  obtain ⟨A,B,C,Bpos,cop,Q,_,N⟩ := primitive_coordinates hXY
  obtain ⟨s,S⟩ := numerator_square cop Bpos.ne' N
  obtain ⟨a,b,c,coeff⟩ := rational_square_coefficients Bpos.ne' Q S
  obtain ⟨p,q,F,G⟩ := finite_invariants hXY coeff
  let U := X+q
  let V := -Y-p*q
  have Vcurve : V^2=U^3-4*U^2+16 := by
    dsimp [U,V]
    linear_combination hXY+q^2*F+q*G
  have tangent : 3*U^2-8*U = -p*(2*V) := by
    dsimp [U,V]
    linear_combination -2*q*F-G
  have XX : p^2 = X+2*U-4 := by dsimp [U]; linarith only [F]
  have tangent_sq : (3*U^2-8*U)^2 = (X+2*U-4)*(2*V)^2 := by
    rw [tangent,mul_pow,neg_sq,XX]
  have xDup : 4*V^2*X = U^4-128*U+256 := by
    linear_combination -tangent_sq-4*(2*U-4)*Vcurve
  refine ⟨U/4,V/4,?_ ,?_⟩
  · linear_combination Vcurve/16
  · rw [dup_eq_formula]
    apply (div_eq_iff (by simpa [dupDen] using model_cubic_no_root (U/4))).mpr
    have Xeq : x=X/4 := by dsimp [X]; ring
    rw [Xeq]
    simp only [dupNum,dupDen]
    linear_combination -xDup/256+X*Vcurve/64

#print axioms primitive_coordinates
#print axioms half_abscissa
end HeavyCornerEleven

