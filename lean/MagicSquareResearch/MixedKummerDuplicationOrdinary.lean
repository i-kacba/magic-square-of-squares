import MagicSquareResearch.MixedKummerDuplicationResidual
import MagicSquareResearch.MixedKummerDuplicationIdentities
import MagicSquareResearch.MixedKummerDuplicationTheta

/-! Identification of the quartics with doubling on every ordinary quadratic chart. -/
namespace MagicSquareCenter.MixedKummerDuplication
open Polynomial MixedCantorLog MixedCantorGeometry MixedMumfordNormal MixedMordellWeil
noncomputable section

theorem ordinary_double {G : AffinePicard} (d : (reducedChart G).u.natDegree=2)
    (n : let A := reducedChart G
         norm2 (-A.u.coeff 1) (A.u.coeff 0) (A.v.coeff 0) (A.v.coeff 1)≠0) : agrees G := by
  let A := reducedChart G
  let s := -A.u.coeff 1
  let p := A.u.coeff 0
  let a := A.v.coeff 0
  let b := A.v.coeff 1
  let E := norm2 s p a b
  let l := tangentL s p a b
  let t := tangentT s p a b
  change A.u.natDegree=2 at d
  change E≠0 at n
  obtain ⟨_,H,cl⟩ := reducedChart_spec G
  change Semi A at H
  change semiClass A H=G at cl
  have U : A.u=X^2-C s*X+C p := by simpa [s,p] using monic_quadratic_eq H.1 d
  have V : A.v=C b*X+C a := eq_X_add_C_of_natDegree_le_one (by have := semi_natDegree H (by omega); omega)
  obtain ⟨R,J⟩ := chart_relations H d
  have Q := input_values (s:=s) (p:=p) (a:=a) (b:=b) R J
  have L : rawL s p a b=E*l := by
    change rawL s p a b=E*(rawL s p a b/E); field_simp [n]
  have T : rawT s p a b=E*t := by
    change rawT s p a b=E*(rawT s p a b/E); field_simp [n]
  have q : delta (coordinates A)=(4*E^2) •
      ![t^2,1-2*t*l,l^2+2*b*t+16-2*s,compactFourth s p b l t] := by
    have co : coordinates A=![1,s,p,fourth s p b] := by simp [coordinates,d,s,p,b]
    rw [co,Q,L,T,rawFourth_eq n]
    funext j; fin_cases j <;> simp [Pi.smul_apply,smul_eq_mul] <;> dsimp only [E,l,t] <;> ring
  have res := tangent_residual H d (s:=s) (p:=p) (a:=a) (b:=b) rfl rfl rfl rfl n
  change (cubic A l t)^2-curve=A.u^2*residual s b l t at res
  change ∃ k : ℚ, k≠0 ∧ delta (coordinates A)=k • coordinates (reducedChart (2 • G))
  rw [q]
  by_cases tn : t=0
  · let x := l^2+16-2*s
    let o : ℚ[X] := X-C x
    have eq : (cubic A l t)^2-curve=C (-1)*A.u^2*o := by
      rw [res,tn]; simp [residual,o,x] <;> ring
    have D : o.natDegree=1 := natDegree_X_sub_C _
    have out := tangent_output H d U V n (o:=o) (monic_X_sub_C _) (by omega) (by omega)
      (by norm_num : (-1:ℚ)≠0) eq
    rw [cl] at out
    have J₁ : 2*(a*t+b*l+s*b*t)=quot1 s p := by
      dsimp only [l,t,tangentL,tangentT]; field_simp [show norm2 s p a b≠0 from n]; unfold norm2; ring
    have J₂ : 2*b*l=quot1 s p := by rw [←J₁,tn]; ring
    refine ⟨4*E^2,mul_ne_zero (by norm_num) (pow_ne_zero 2 n),?_⟩
    have co : coordinates (reducedChart (2 • G))=![0,1,x,x^2] := by
      rw [out]; simp [coordinates,o]
    rw [co,tn,compact_linear J₂]
    funext j; fin_cases j <;> simp [x,Pi.smul_apply,smul_eq_mul] <;> ring
  · let h := outputS l t
    let k := outputP s b l t
    let o : ℚ[X] := X^2+C (-h)*X+C k
    have M : o.IsMonicOfDegree 2 := isMonicOfDegree_two_iff.mpr ⟨-h,k,rfl⟩
    have D := M.natDegree_eq
    have eq : (cubic A l t)^2-curve=C (t^2)*A.u^2*o := by
      rw [res]; apply Polynomial.funext; intro z
      simp only [residual,o,eval_add,eval_mul,eval_pow,eval_X,eval_C]
      dsimp only [h,k,outputS,outputP]; field_simp [tn]; ring
    have out := tangent_output H d U V n M.monic (by omega) (by omega) (pow_ne_zero 2 tn) eq
    rw [cl] at out
    let v := (-cubic A l t)%ₘ o
    have v₁ : v.coeff 1=slope s p b l t h k := residual_slope U V
    have sc : -o.coeff 1=h := by simp [o]
    have pc : o.coeff 0=k := by simp [o]
    have co : coordinates ⟨o,v⟩=![1,h,k,fourth h k (slope s p b l t h k)] := by
      simp only [coordinates,D,if_pos,sc,pc,v₁]
    have P := compact_quadratic s p b l t tn
    change t^2*fourth h k (slope s p b l t h k)=_ at P
    refine ⟨(4*E^2)*t^2,mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 n)) (pow_ne_zero 2 tn),?_⟩
    rw [out,co,←P]
    funext j; fin_cases j <;> simp [Pi.smul_apply,smul_eq_mul,h,k,outputS,outputP] <;> field_simp [tn] <;> ring

#print axioms ordinary_double
end
end MagicSquareCenter.MixedKummerDuplication
