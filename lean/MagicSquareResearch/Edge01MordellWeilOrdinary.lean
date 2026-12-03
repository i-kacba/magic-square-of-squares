import MagicSquareResearch.Edge01MordellWeilIdentities
import MagicSquareResearch.Edge01MordellWeilTheta

/-! Agreement of the specialized duplication quartics with all ordinary quadratic charts. -/
namespace MagicSquares.Witness.EdgeSieve.Edge01MordellWeil

open Polynomial Edge01Abel Edge01Abel.Cantor Edge01SelmerRank
open scoped nonZeroDivisors
noncomputable section

private theorem tangent_values {s p a b : ℚ} (R : rem0 s p=a^2-p*b^2)
    (Q : rem1 s p=2*a*b+s*b^2) (n : norm2 s p a b≠0) :
    let E := norm2 s p a b
    let l := tangentL s p a b
    let t := tangentT s p a b
    delta ![1,s,p,fourth s p b]=(4*factor*E^2/F^2) •
      ![t^2/F,1-2*t*l/F,(l^2+2*b*t-2*F*s)/F,compact s p b l t] := by
  let E := norm2 s p a b
  let l := tangentL s p a b
  let t := tangentT s p a b
  have L : rawL s p a b=E*l := by
    change rawL s p a b=E*(rawL s p a b/E)
    field_simp [show E≠0 from n]
  have T : rawT s p a b=E*t := by
    change rawT s p a b=E*(rawT s p a b/E)
    field_simp [show E≠0 from n]
  change delta _=(4*factor*E^2/F^2) • _
  funext j
  fin_cases j
  · change d0 1 s p (fourth s p b)=4*factor*E^2/F^2*(t^2/F)
    rw [ordinary_value0 R Q,T]; ring
  · change d1 1 s p (fourth s p b)=4*factor*E^2/F^2*(1-2*t*l/F)
    rw [ordinary_value1 R Q,T,L]; dsimp only [E,F]; ring
  · change d2 1 s p (fourth s p b)=4*factor*E^2/F^2*((l^2+2*b*t-2*F*s)/F)
    rw [ordinary_value2 R Q,T,L]; dsimp only [E,F]; ring
  · change d3 1 s p (fourth s p b)=4*factor*E^2/F^2*compact s p b l t
    rw [ordinary_value3 R Q,rawFourth_eq n]; dsimp only [E,l,t]; ring

theorem ordinary_double {G : DivisorClass} (d : (reducedChart G).u.natDegree=2)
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
  let S := 4*factor*E^2/F^2
  change A.u.natDegree=2 at d
  change E≠0 at n
  have sn : S≠0 := by dsimp only [S]; exact div_ne_zero (mul_ne_zero (by norm_num [factor]) (pow_ne_zero 2 n)) (by norm_num [F])
  obtain ⟨H,cl⟩ := reduced_spec G
  change Reduced A at H
  change chartClass A=G at cl
  have U : A.u=X^2-C s*X+C p := by simpa [s,p] using monic_quadratic_eq A.monic d
  have V : A.v=C b*X+C a := eq_X_add_C_of_natDegree_le_one (by have := semi_natDegree H (by omega); omega)
  obtain ⟨R,J⟩ := chart_relations H d
  have q : delta (coordinates A)=S •
      ![t^2/F,1-2*t*l/F,(l^2+2*b*t-2*F*s)/F,compact s p b l t] := by
    simp only [coordinates,if_pos d]
    exact tangent_values R J n
  have res := tangent_residual H d (s:=s) (p:=p) (a:=a) (b:=b) rfl rfl rfl rfl n
  change (cubic A l t)^2-curve=A.u^2*residual s b l t at res
  change ∃ k : ℚ, k≠0 ∧ delta (coordinates A)=k • coordinates (reducedChart (2 • G))
  rw [q]
  by_cases tn : t=0
  · let x := (l^2-2*F*s)/F
    let o : ℚ[X] := X-C x
    have eq : (cubic A l t)^2-curve=C (-F)*A.u^2*o := by
      rw [res,tn]
      apply Polynomial.funext; intro z
      simp only [residual,o,x,eval_mul,eval_pow,eval_sub,eval_add,eval_C,eval_X]
      dsimp only [F]; ring
    obtain ⟨Z,hZ,uZ,_⟩ := tangent_output (o:=o) (monic_X_sub_C _) (by simp [o]) (by norm_num [F]) eq
    rw [cl] at hZ
    have J₁ : 2*(a*t+b*l+s*b*t)=quot1 s p := by
      dsimp only [l,t,tangentL,tangentT]; field_simp [show norm2 s p a b≠0 from n]; unfold rawL rawT norm2; ring
    have J₂ : 2*b*l=quot1 s p := by rw [←J₁,tn]; ring
    refine ⟨S,sn,?_⟩
    rw [hZ,tn,compact_linear J₂]
    have co : coordinates Z=![0,1,x,x^2] := by simp [coordinates,uZ,o]
    rw [co]
    congr 1
    funext j; fin_cases j <;> simp [x]
  · let h := outputS l t
    let k := outputP s b l t
    let o : ℚ[X] := X^2+C (-h)*X+C k
    have M : o.IsMonicOfDegree 2 := isMonicOfDegree_two_iff.mpr ⟨-h,k,rfl⟩
    have D := M.natDegree_eq
    have eq : (cubic A l t)^2-curve=C (t^2)*A.u^2*o := by
      rw [res]; apply Polynomial.funext; intro z
      simp only [residual,o,eval_add,eval_mul,eval_pow,eval_X,eval_C]
      dsimp only [h,k,outputS,outputP]; field_simp [tn]; ring
    obtain ⟨Z,hZ,uZ,vZ⟩ := tangent_output M.monic (by omega) (pow_ne_zero 2 tn) eq
    rw [cl] at hZ
    have v₁ : Z.v.coeff 1=slope s p b l t h k := by rw [vZ]; exact residual_slope U V
    have sc : -Z.u.coeff 1=h := by simp [uZ,o]
    have pc : Z.u.coeff 0=k := by simp [uZ,o]
    have deg : Z.u.natDegree=2 := uZ ▸ D
    have co : coordinates Z=![1,h,k,fourth h k (slope s p b l t h k)] := by
      simp only [coordinates,if_pos deg,sc,pc,v₁]
    have P := compact_quadratic s p b l t tn
    change (t^2/F)*fourth h k (slope s p b l t h k)=_ at P
    refine ⟨S*(t^2/F),mul_ne_zero sn (div_ne_zero (pow_ne_zero 2 tn) (by norm_num [F])),?_⟩
    rw [hZ,co,←P]
    funext j; fin_cases j <;> simp [h,k,outputS,outputP,Pi.smul_apply] <;> field_simp [tn]

#print axioms ordinary_double
end
end MagicSquares.Witness.EdgeSieve.Edge01MordellWeil
