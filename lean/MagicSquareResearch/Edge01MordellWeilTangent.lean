import MagicSquareResearch.Edge01MordellWeilCoefficients

/-! Tangent interpolation and the residual coordinates for the Edge01 double. -/
namespace MagicSquares.Witness.EdgeSieve.Edge01MordellWeil

open Polynomial Edge01Abel Edge01Abel.Cantor Edge01SelmerRank
open scoped nonZeroDivisors
noncomputable section

abbrev F : ℚ := 4620
abbrev B₃ : ℚ := -9651
abbrev D₁ : ℚ := 5040
def norm2 (s p a b : ℚ) := 2*(a^2+s*a*b+p*b^2)
def quot0 (s p b : ℚ) := F*(s^3-4*s*p)+B₃*s-b^2
def quot1 (s p : ℚ) := F*(3*s^2-2*p)+B₃
def rawL (s p a b : ℚ) := (a+s*b)*quot0 s p b+p*b*quot1 s p
def rawT (s p a b : ℚ) := a*quot1 s p-b*quot0 s p b
def tangentL (s p a b : ℚ) := rawL s p a b/norm2 s p a b
def tangentT (s p a b : ℚ) := rawT s p a b/norm2 s p a b
def cubic (A : Chart) (l t : ℚ) : ℚ[X] := A.v+A.u*(C l+C t*X)
def residual (s b l t : ℚ) : ℚ[X] :=
  C (t^2)*X^2+C (2*t*l-F)*X+C (l^2+2*b*t-2*F*s)

/-- Dividing the interpolating graph by the doubled input leaves this explicit
linear or quadratic residual. The normalization never divides by the discriminant of u. -/
theorem tangent_residual {A : Chart} (H : Reduced A) (deg : A.u.natDegree=2) {s p a b : ℚ}
    (S : -A.u.coeff 1=s) (P : A.u.coeff 0=p) (B : A.v.coeff 1=b) (Ac : A.v.coeff 0=a)
    (n : norm2 s p a b≠0) :
    let l := tangentL s p a b
    let t := tangentT s p a b
    (cubic A l t)^2-curve=A.u^2*residual s b l t := by
  let l := tangentL s p a b
  let t := tangentT s p a b
  have K : 2*(a*l-p*b*t)=quot0 s p b := by
    dsimp only [l,t,tangentL,tangentT]; field_simp [n]; unfold rawL rawT norm2; ring
  have J : 2*(a*t+b*l+s*b*t)=quot1 s p := by
    dsimp only [l,t,tangentL,tangentT]; field_simp [n]; unfold rawL rawT norm2; ring
  obtain ⟨R,Q⟩ := chart_relations H deg
  rw [S,P,Ac,B] at R Q
  have U : A.u=X^2-C s*X+C p := by
    rw [←S,←P]
    simpa using monic_quadratic_eq A.monic deg
  have V : A.v=C b*X+C a := by
    rw [←B,←Ac]
    exact eq_X_add_C_of_natDegree_le_one (by have := semi_natDegree H (by omega); omega)
  change (cubic A l t)^2-curve=A.u^2*residual s b l t
  unfold cubic residual
  rw [U,V]; apply Polynomial.funext; intro x
  simp only [eval_sub,eval_pow,eval_mul,eval_add,eval_X,eval_C,curve_eval]
  unfold modelValue rem0 rem1 quot0 quot1 F B₃ at *
  linear_combination -(R+x*Q)+(x^2-s*x+p)*(K+x*J)


theorem tangent_output {A : Chart} {l t : ℚ} {o : ℚ[X]} (M : o.Monic) (bound : o.natDegree≤2)
    {c : ℚ} (cn : c≠0) (E : (cubic A l t)^2-curve=C c*A.u^2*o) :
    ∃ Z : Chart, reducedChart (2 • chartClass A)=Z ∧ Z.u=o ∧ Z.v=(-cubic A l t)%ₘ o := by
  let w := cubic A l t
  let z := (-w)%ₘ o
  have zz : o∣w+z := by simpa [sub_neg_eq_add,add_comm] using dvd_modByMonic_sub (-w) o
  have eq : curve-w^2=C (-c)*(A.u*A.u)*o := by
    change curve-(cubic A l t)^2=_
    rw [map_neg]; linear_combination -E
  have od : o∣curve-z^2 := by
    rw [show curve-z^2=(curve-w^2)+(w+z)*(w-z) by ring,eq]
    exact dvd_add (dvd_mul_left _ _) (zz.mul_right _)
  let Z : Chart := ⟨o,z,M,od⟩
  have wv : A.u∣w-A.v := by
    simpa only [w,cubic,add_sub_cancel_left] using dvd_mul_right A.u (C l+C t*X)
  have e := reduced_class A A Z (neg_ne_zero.mpr cn) eq wv wv zz
  refine ⟨Z,?_,rfl,rfl⟩
  rw [two_nsmul,←e]
  exact reduced_of_chart ⟨bound,degree_modByMonic_lt _ M⟩

def outputS (l t : ℚ) := (F-2*t*l)/t^2
def outputP (s b l t : ℚ) := (l^2+2*b*t-2*F*s)/t^2
def slope (s p b l t h k : ℚ) := -(t*(h^2-k)+(l-t*s)*h+(b+p*t-l*s))
def compact (s p b l t : ℚ) :=
  ((l^2+(s*l-b)*t+p*t^2)/F+s)^2-6*s*l^2/F+2*l*b/F+2*p-B₃/F-6*l*p*t/F+2*B₃*l*t/F^2

theorem compact_quadratic (s p b l t : ℚ) (tn : t≠0) :
    (t^2/F)*fourth (outputS l t) (outputP s b l t)
      (slope s p b l t (outputS l t) (outputP s b l t))=compact s p b l t := by
  unfold outputS outputP slope fourth compact F B₃
  field_simp [tn]
  ring

theorem compact_linear {s p b l : ℚ} (h : 2*b*l=quot1 s p) :
    compact s p b l 0=((l^2-2*F*s)/F)^2 := by
  unfold compact quot1 F B₃ at *
  linear_combination h/4620

def rawFourth (s p a b : ℚ) :=
  let E := norm2 s p a b
  let L := rawL s p a b
  let T := rawT s p a b
  let J := (quot0 s p b^2+s*quot0 s p b*quot1 s p+p*quot1 s p^2)/2+s*F*E-b*T
  (J^2+F*(-6*s*L^2+2*L*b*E+F*(2*p-B₃/F)*E^2-6*L*p*T+2*(B₃/F)*L*T))/F^4

theorem rawFourth_eq {s p a b : ℚ} (n : norm2 s p a b≠0) :
    let l := tangentL s p a b
    let t := tangentT s p a b
    rawFourth s p a b=(norm2 s p a b)^2/F^2*compact s p b l t := by
  let l := tangentL s p a b
  let t := tangentT s p a b
  let E := norm2 s p a b
  have K : 2*(a*l-p*b*t)=quot0 s p b := by
    dsimp only [l,t,tangentL,tangentT]; field_simp [n]; unfold rawL rawT norm2; ring
  have J : 2*(a*t+b*l+s*b*t)=quot1 s p := by
    dsimp only [l,t,tangentL,tangentT]; field_simp [n]; unfold rawL rawT norm2; ring
  have N : (quot0 s p b^2+s*quot0 s p b*quot1 s p+p*quot1 s p^2)/2 =
      E*(l^2+s*l*t+p*t^2) := by rw [←K,←J]; dsimp only [E,norm2]; ring
  have EL : rawL s p a b=E*l := by
    change rawL s p a b=E*(rawL s p a b/E)
    field_simp [show E≠0 from n]
  have ET : rawT s p a b=E*t := by
    change rawT s p a b=E*(rawT s p a b/E)
    field_simp [show E≠0 from n]
  change rawFourth s p a b=E^2/F^2*compact s p b l t
  unfold rawFourth compact
  rw [N,EL,ET]
  dsimp only [E,F,B₃]
  ring

theorem residual_slope {A : Chart} {s p a b l t h k : ℚ}
    (U : A.u=X^2-C s*X+C p) (V : A.v=C b*X+C a) :
    let o : ℚ[X] := X^2+C (-h)*X+C k
    ((-cubic A l t)%ₘ o).coeff 1=slope s p b l t h k := by
  let o : ℚ[X] := X^2+C (-h)*X+C k
  let z : ℚ[X] := C (slope s p b l t h k)*X+C (-(a+p*l)+(l-t*s+t*h)*k)
  have D : o∣(-cubic A l t)-z := by
    refine ⟨C (-t)*X-C (l-t*s+t*h),?_⟩
    unfold o cubic z; rw [U,V]; apply Polynomial.funext; intro x
    simp only [eval_sub,eval_neg,eval_add,eval_mul,eval_pow,eval_X,eval_C]; unfold slope; ring
  have M : o.IsMonicOfDegree 2 := isMonicOfDegree_two_iff.mpr ⟨-h,k,rfl⟩
  have dz : z.degree<o.degree := by
    apply degree_lt_degree
    rw [M.natDegree_eq]
    exact lt_of_le_of_lt ((natDegree_add_le _ _).trans (max_le
      ((natDegree_C_mul_le _ _).trans natDegree_X_le) (by rw [natDegree_C]; decide))) (by decide : 1<2)
  change ((-cubic A l t)%ₘ o).coeff 1=_
  rw [modByMonic_eq_of_dvd_sub M.monic D,(modByMonic_eq_self_iff M.monic).mpr dz]
  simp [z]

#print axioms tangent_output
#print axioms tangent_residual
#print axioms rawFourth_eq
end
end MagicSquares.Witness.EdgeSieve.Edge01MordellWeil
