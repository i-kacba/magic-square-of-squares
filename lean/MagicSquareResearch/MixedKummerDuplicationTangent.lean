import MagicSquareResearch.MixedKummerDuplicationComposition

/-! Tangent interpolation on a quadratic Mumford chart, including the diagonal. -/
namespace MagicSquareCenter.MixedKummerDuplication
open Polynomial MixedCantorLog MixedCantorGeometry MixedMumfordNormal MixedMordellWeil
noncomputable section

def norm2 (s p a b : ℚ) := 2*(a^2+s*a*b+p*b^2)
def quot0 (s p b : ℚ) := s^3-16*s^2+126*s+80-4*s*p+32*p-b^2
def quot1 (s p : ℚ) := 3*s^2-32*s+126-2*p
def tangentL (s p a b : ℚ) := ((a+s*b)*quot0 s p b+p*b*quot1 s p)/norm2 s p a b
def tangentT (s p a b : ℚ) := (a*quot1 s p-b*quot0 s p b)/norm2 s p a b
def cubic (A : Chart) (l t : ℚ) : ℚ[X] := A.v+A.u*(C l+C t*X)
def residual (s b l t : ℚ) : ℚ[X] :=
  C (t^2)*X^2+C (2*t*l-1)*X+C (l^2+2*b*t+16-2*s)

/-- Dividing the interpolating graph by the doubled input leaves this explicit
linear or quadratic residual. The normalization never divides by the discriminant of u. -/
theorem tangent_residual {A : Chart} (H : Semi A) (deg : A.u.natDegree=2) {s p a b : ℚ}
    (S : -A.u.coeff 1=s) (P : A.u.coeff 0=p) (B : A.v.coeff 1=b) (F : A.v.coeff 0=a)
    (n : norm2 s p a b≠0) :
    let l := tangentL s p a b
    let t := tangentT s p a b
    (cubic A l t)^2-curve=A.u^2*residual s b l t := by
  let l := tangentL s p a b
  let t := tangentT s p a b
  have K : 2*(a*l-p*b*t)=quot0 s p b := by
    dsimp only [l,t,tangentL,tangentT]; field_simp [n]; unfold norm2; ring
  have J : 2*(a*t+b*l+s*b*t)=quot1 s p := by
    dsimp only [l,t,tangentL,tangentT]; field_simp [n]; unfold norm2; ring
  obtain ⟨R,Q⟩ := chart_relations H deg
  rw [S,P,F,B] at R Q
  have U : A.u=X^2-C s*X+C p := by
    rw [←S,←P]
    simpa using monic_quadratic_eq H.1 deg
  have V : A.v=C b*X+C a := by
    rw [←B,←F]
    exact eq_X_add_C_of_natDegree_le_one (by have := semi_natDegree H (by omega); omega)
  change (cubic A l t)^2-curve=A.u^2*residual s b l t
  unfold cubic residual
  rw [U,V]; apply Polynomial.funext; intro x
  simp only [eval_sub,eval_pow,eval_mul,eval_add,eval_X,eval_C,curve_eval]
  unfold MixedPairHalf.D rem0 rem1 quot0 quot1 at *
  linear_combination -(R+x*Q)+(x^2-s*x+p)*(K+x*J)

/-- Normalizing the residual and reducing its ordinate gives the actual
reduced representative of twice the input ideal class. -/
theorem tangent_output {A : Chart} (H : Semi A) (d : A.u.natDegree=2) {s p a b l t : ℚ}
    (U : A.u=X^2-C s*X+C p) (V : A.v=C b*X+C a) (n : norm2 s p a b≠0)
    {o : ℚ[X]} (M : o.Monic) (pos : 0<o.natDegree) (bound : o.natDegree≤2)
    {c : ℚ} (cn : c≠0) (E : (cubic A l t)^2-curve=C c*A.u^2*o) :
    reducedChart (2 • semiClass A H)=⟨o,(-(cubic A l t))%ₘ o⟩ := by
  let w := cubic A l t
  let z := (-w)%ₘ o
  have zz : o∣w+z := by simpa [sub_neg_eq_add,add_comm] using dvd_modByMonic_sub (-w) o
  have eq : curve-w^2=C (-c)*(A.u*A.u)*o := by
    change curve-(cubic A l t)^2=_
    rw [map_neg]; linear_combination -E
  have od : o∣curve-z^2 := by
    rw [show curve-z^2=(curve-w^2)+(w+z)*(w-z) by ring,eq]
    exact dvd_add (dvd_mul_left _ _) (zz.mul_right _)
  have so : Semi ⟨o,z⟩ := ⟨M,degree_modByMonic_lt _ M,od⟩
  have va := valid_of_semi H (by omega) (by omega)
  have vo := valid_of_semi so pos bound
  have Bez : C ((norm2 s p a b)⁻¹)*(C (a+s*b)-C b*X)*(C 2*A.v)+
              C (2*b^2/(norm2 s p a b))*A.u=1 := by
    rw [U,V]; apply Polynomial.funext; intro x
    simp only [eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C,eval_one]
    field_simp [n]; unfold norm2; ring
  have D : A.u∣w-A.v := by
    change A.u∣A.v+A.u*(C l+C t*X)-A.v
    simpa only [add_sub_cancel_left] using dvd_mul_right A.u (C l+C t*X)
  have wd : w.natDegree<(A.u*A.u).natDegree := by
    rw [natDegree_mul H.1.ne_zero H.1.ne_zero,d]
    have boundv := semi_natDegree H (by omega)
    have k : (C l+C t*X:ℚ[X]).natDegree≤1 :=
      (natDegree_add_le _ _).trans (max_le (by rw [natDegree_C]; decide) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
    have m := natDegree_mul_le (p:=A.u) (q:=C l+C t*X)
    have add := natDegree_add_le A.v (A.u*(C l+C t*X))
    change (A.v+A.u*(C l+C t*X)).natDegree<_
    omega
  have value := classOf_tangent (A:=A) (out:=⟨o,z⟩) ⟨va,vo,Bez,D,wd,neg_ne_zero.mpr cn,eq,zz⟩
  rw [←semiClass_of_valid so vo,←semiClass_of_valid H va,←two_nsmul] at value
  rw [←value,chart_of_class so bound]

#print axioms tangent_residual
#print axioms tangent_output
end
end MagicSquareCenter.MixedKummerDuplication
