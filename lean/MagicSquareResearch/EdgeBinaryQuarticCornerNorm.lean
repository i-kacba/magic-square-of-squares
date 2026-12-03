import MagicSquareResearch.EdgeFiniteIntegralModel
import MagicSquareResearch.EdgeBinaryQuarticLink

/-! Exact norms of the two corner sums in the homogeneous model. -/

namespace MagicSquareCenter.EdgeBinaryQuartic

open ThreePrimeResidual MagicSquares.Witness.EdgeSieve.FinitePole

/-- The diagonal quartics factor both signed sums of the corner numerators. -/
theorem corner_numerator_sums {s : Coordinates} (eq : s.equations) :
    s.L-s.M=9600*s.A^4*s.D^4 ∧ s.L+s.M=50*s.B^4*s.C^4 := by
  constructor
  · unfold Coordinates.L Coordinates.M
    ring
  · obtain ⟨hb,hc⟩ := eq
    unfold Coordinates.L Coordinates.M
    linear_combination 2*(77*s.A^4+3*s.D^4)*hc+10*s.C^4*hb

private theorem re_sq_product (w : G) : (w^2).re = plusRoot w * minusRoot w := by
  simp [plusRoot,minusRoot,pow_two,Zsqrtd.re_mul]
  ring

/-- For either orientation of the real parts, the norm of the corner
sum is the square of the corresponding half-sum of paired products. -/
theorem corner_sum_norm (w : Fin 4 → G) {X Y : G} {E : ℤ}
    (nx : normZ (w 0)=E) (ny : normZ (w 1)=E)
    (ix : X.im=offset (w 0)) (iy : Y.im=offset (w 1))
    {sx sy : ℤ} (sx2 : sx^2=1) (sy2 : sy^2=1)
    (rx : X.re=sx*(w 0^2).re) (ry : Y.re=sy*(w 1^2).re) :
    4*normZ (X+Y) = (minusCorners w+(sx*sy)*plusCorners w)^2 := by
  obtain ⟨p0,m0⟩ := word_square_roots (w 0)
  obtain ⟨p1,m1⟩ := word_square_roots (w 1)
  unfold minusCorners plusCorners
  simp only [normZ,Zsqrtd.re_add,Zsqrtd.im_add,rx,ry,ix,iy,re_sq_product]
  change normZ (w 0) = E at nx
  rw [nx] at p0 m0
  rw [ny] at p1 m1
  have P := congrArg₂ (·*·) p0 p1
  have M := congrArg₂ (·*·) m0 m1
  have A := congrArg₂ (·*·) p0 m0
  have B := congrArg₂ (·*·) p1 m1
  have plus_prod :
      (plusRoot (w 0)*plusRoot (w 1))^2 = (E+offset (w 0))*(E+offset (w 1)) := by
    simpa only [mul_pow] using P
  have minus_prod :
      (minusRoot (w 0)*minusRoot (w 1))^2 = (E-offset (w 0))*(E-offset (w 1)) := by
    simpa only [mul_pow] using M
  have re0 : (plusRoot (w 0)*minusRoot (w 0))^2 = E^2-(offset (w 0))^2 := by
    rw [mul_pow,p0,m0]
    ring
  have re1 : (plusRoot (w 1)*minusRoot (w 1))^2 = E^2-(offset (w 1))^2 := by
    rw [mul_pow,p1,m1]
    ring
  have S (x y : ℤ) : (sx*x+sy*y)^2 = x^2+y^2+2*sx*sy*x*y := by
    calc
      _ = sx^2*x^2+sy^2*y^2+2*sx*sy*x*y := by ring
      _ = _ := by rw [sx2,sy2,one_mul,one_mul]
  rw [S,re0,re1]
  have sq : (minusRoot (w 0)*minusRoot (w 1)*2+
      sx*sy*(plusRoot (w 0)*plusRoot (w 1)*2))^2 =
      4*(minusRoot (w 0)*minusRoot (w 1))^2 +
      4*(plusRoot (w 0)*plusRoot (w 1))^2 +
      8*sx*sy*(plusRoot (w 0)*minusRoot (w 0))*(plusRoot (w 1)*minusRoot (w 1)) := by
    linear_combination
      4*(sy^2*(plusRoot (w 0)*plusRoot (w 1))^2)*sx2+
      4*(plusRoot (w 0)*plusRoot (w 1))^2*sy2
  rw [show (2 * minusRoot (w 0) * minusRoot (w 1) +
      sx * sy * (2 * plusRoot (w 0) * plusRoot (w 1))) =
      minusRoot (w 0)*minusRoot (w 1)*2 +
      sx*sy*(plusRoot (w 0)*plusRoot (w 1)*2) by ring, sq, plus_prod,minus_prod]
  ring

#print axioms corner_numerator_sums
#print axioms corner_sum_norm

end MagicSquareCenter.EdgeBinaryQuartic
