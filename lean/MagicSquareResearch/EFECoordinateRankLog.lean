import Mathlib

namespace EFECoordinateRankLog

def quartic {R : Type*} [CommRing R] (x y z : R) : R :=
  5*y*z^3 + (4*y^2+2*x*y-7*x^2)*z^2 +
    (-9*y^3+10*x*y^2+4*x^2*y-6*x^3)*z + 3*x^2*y^2+2*x^3*y

def conic {R : Type*} [CommRing R] (x y z : R) : R :=
  24*x^2+41*z^2+36*x*y+14*x*z+y*z

/-- Two affine charts of the three lifted residual points. -/
theorem residual_points_mod49 :
    quartic (0 : ZMod 49) 8 1 = 0 ∧ conic (0 : ZMod 49) 8 1 = 0 ∧
    quartic (43 : ZMod 49) 20 1 = 0 ∧ conic (43 : ZMod 49) 20 1 = 0 ∧
    quartic (23 : ZMod 49) 1 0 = 0 ∧ conic (23 : ZMod 49) 1 0 = 0 := by
  decide

/-- The two normalized tiny logs and the normalized conic log have full rank. -/
theorem reduced_log_determinant :
    (!![0, 0, 4; 0, 4, 0; 1, 2, 4] : Matrix (Fin 3) (Fin 3) (ZMod 7)).det = 5 := by
  norm_num [Matrix.det_fin_three] <;> decide

#print axioms residual_points_mod49
#print axioms reduced_log_determinant

end EFECoordinateRankLog

