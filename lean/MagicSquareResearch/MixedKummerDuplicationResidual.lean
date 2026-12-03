import MagicSquareResearch.MixedKummerDuplicationForms
import MagicSquareResearch.MixedKummerDuplicationTangent

/-! Compact fourth coordinate of the residual divisor. -/
namespace MagicSquareCenter.MixedKummerDuplication
open Polynomial MixedCantorLog MixedCantorGeometry MixedMumfordNormal MixedMordellWeil
noncomputable section

def compactFourth (s p b l t : ℚ) : ℚ :=
  (l^2+s-16+(s*l-b)*t+p*t^2)^2+
  (64-6*s)*l^2+2*l*b+2*p-126-6*l*p*t+252*l*t-80*t^2

def outputS (l t : ℚ) := (1-2*t*l)/t^2
def outputP (s b l t : ℚ) := (l^2+2*b*t+16-2*s)/t^2
def slope (s p b l t h k : ℚ) := -(t*(h^2-k)+(l-t*s)*h+(b+p*t-l*s))

theorem compact_quadratic (s p b l t : ℚ) (tn : t≠0) :
    t^2*fourth (outputS l t) (outputP s b l t)
      (slope s p b l t (outputS l t) (outputP s b l t))=compactFourth s p b l t := by
  unfold outputS outputP slope fourth compactFourth; field_simp [tn]; ring

theorem compact_linear {s p b l : ℚ} (h : 2*b*l=quot1 s p) :
    compactFourth s p b l 0=(l^2+16-2*s)^2 := by
  unfold compactFourth; unfold quot1 at h; linear_combination h

def rawL (s p a b : ℚ) := (a+s*b)*quot0 s p b+p*b*quot1 s p
def rawT (s p a b : ℚ) := a*quot1 s p-b*quot0 s p b
def rawFourth (s p a b : ℚ) : ℚ :=
  let E := norm2 s p a b
  let L := rawL s p a b
  let T := rawT s p a b
  let J := (quot0 s p b^2+s*quot0 s p b*quot1 s p+p*quot1 s p^2)/2+(s-16)*E-b*T
  4*(J^2+(64-6*s)*L^2+2*L*b*E+(2*p-126)*E^2-6*L*p*T+252*L*T-80*T^2)

/-- The norm of 2v(l+tX) eliminates the two apparent powers of the
tangent denominator in the fourth coordinate. -/
theorem rawFourth_eq {s p a b : ℚ} (n : norm2 s p a b≠0) :
    let l := tangentL s p a b
    let t := tangentT s p a b
    rawFourth s p a b=4*(norm2 s p a b)^2*compactFourth s p b l t := by
  let l := tangentL s p a b
  let t := tangentT s p a b
  let E := norm2 s p a b
  have K : 2*(a*l-p*b*t)=quot0 s p b := by
    dsimp only [l,t,tangentL,tangentT]; field_simp [n]; unfold norm2; ring
  have J : 2*(a*t+b*l+s*b*t)=quot1 s p := by
    dsimp only [l,t,tangentL,tangentT]; field_simp [n]; unfold norm2; ring
  have N : (quot0 s p b^2+s*quot0 s p b*quot1 s p+p*quot1 s p^2)/2 =
      E*(l^2+s*l*t+p*t^2) := by rw [←K,←J]; dsimp only [E,norm2]; ring
  have EL : rawL s p a b=E*l := by
    change rawL s p a b=E*(rawL s p a b/E)
    field_simp [show E≠0 from n]
  have ET : rawT s p a b=E*t := by
    change rawT s p a b=E*(rawT s p a b/E)
    field_simp [show E≠0 from n]
  change rawFourth s p a b=4*E^2*compactFourth s p b l t
  unfold rawFourth compactFourth
  rw [N,EL,ET]
  dsimp only [E]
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

#print axioms compact_quadratic
#print axioms rawFourth_eq
#print axioms residual_slope
end
end MagicSquareCenter.MixedKummerDuplication
