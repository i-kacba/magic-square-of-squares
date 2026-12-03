import MagicSquareResearch.Edge01MordellWeilTheta
import MagicSquareResearch.Edge01MordellWeilIdentities
import MagicSquareResearch.Edge01MordellWeilBezout

/-! Duplication at ramified quadratic charts, including both nonsplit Weierstrass pairs. -/
namespace MagicSquares.Witness.EdgeSieve.Edge01MordellWeil

open Polynomial Edge01Abel Edge01Abel.Cantor Edge01SelmerRank
open scoped nonZeroDivisors
noncomputable section

private theorem zero_ordinate_double {G : DivisorClass} (d : (reducedChart G).u.natDegree=2)
    (v : (reducedChart G).v=0) : agrees G := by
  let A := reducedChart G
  let s := -A.u.coeff 1
  let p := A.u.coeff 0
  have H : Reduced A := (reduced_spec G).1
  change A.u.natDegree=2 at d
  change A.v=0 at v
  obtain ⟨R,Q⟩ := chart_relations H d
  rw [v,coeff_zero,coeff_zero] at R Q
  have z0 := ordinary_value0 R Q
  have z1 := ordinary_value1 R Q
  have z2 := ordinary_value2 R Q
  let w := delta (coordinates A)
  have co : coordinates A=![1,s,p,fourth s p 0] := by simp [coordinates,d,s,p,v]
  have z : w 0=0 ∧ w 1=0 ∧ w 2=0 := by
    dsimp only [w]
    rw [co]
    change d0 1 s p (fourth s p 0)=0 ∧ d1 1 s p (fourth s p 0)=0 ∧ d2 1 s p (fourth s p 0)=0
    exact ⟨by simpa [s,p,rawT] using z0,by simpa [s,p,rawT,rawL,norm2] using z1,
      by simpa [s,p,rawT,rawL,norm2] using z2⟩
  have wn : w 3≠0 := by
    intro w3
    apply coordinates_ne_zero A
    apply no_base_points _ (surface_chart H)
    intro i
    fin_cases i
    exacts [z.1,z.2.1,z.2.2,w3]
  have zero := chart_two_torsion v
  rw [(reduced_spec G).2] at zero
  refine ⟨w 3,wn,?_⟩
  rw [zero,empty_coords]
  change w=w 3 • ![0,0,0,1]
  funext i; fin_cases i <;> simp [Pi.smul_apply,z.1,z.2.1,z.2.2]

private theorem branch_plus_point {G : DivisorClass} (s b : ℚ) (sn : s≠0)
    (U : (reducedChart G).u=X*(X-C s)) (V : (reducedChart G).v=C b*X)
    (K : s*fourth s 0 b=5040/4620) : agrees G := by
  let A := reducedChart G
  let y := b*s
  have ys := point_eq A (x:=s) (by simp [A,U])
  change (A.v.eval s)^2=modelValue s at ys
  change A.u=_ at U
  change A.v=_ at V
  rw [V,eval_mul,eval_C,eval_X] at ys
  let P : Chart := ⟨X-C s,C y,monic_X_sub_C _,dvd_iff_isRoot.mpr (by
    simp only [IsRoot,eval_sub,eval_pow,eval_C,curve_eval]
    exact sub_eq_zero.mpr ys.symm)⟩
  have PR : Reduced P := ⟨by simp [P], by
    apply degree_lt_degree
    simp [P]⟩
  have cls := unreduced_class branch P A U (by
    change X∣A.v-0
    rw [V,sub_zero]
    exact dvd_mul_left _ _) (by
    change X-C s∣A.v-C y
    rw [V]; change X-C s∣C b*X-C (b*s)
    rw [map_mul,←mul_sub]; exact dvd_mul_left _ _)
  have twice : 2 • G=2 • chartClass P := by
    rw [←(reduced_spec G).2,cls,nsmul_add,two_nsmul (chartClass branch),twice_branch,zero_add]
  have coP : coordinates (reducedChart (chartClass P))=![0,1,s,s^2] := by
    rw [reduced_of_chart PR]
    simp [P,coordinates]
  obtain ⟨c,cn,hc⟩ := theta_double (G:=chartClass P) (by rw [reduced_of_chart PR]; simp [P])
  rw [coP,←twice] at hc
  have co : s • coordinates A=![s,s^2,0,5040/4620] := by
    have deg : A.u.natDegree=2 := by rw [U,natDegree_mul X_ne_zero (monic_X_sub_C s).ne_zero,natDegree_X,natDegree_X_sub_C]
    have eq : A.u=X^2-C s*X := by rw [U]; ring
    have sc : -A.u.coeff 1=s := by simp [eq,coeff_sub]
    have pc : A.u.coeff 0=0 := by simp [U,coeff_zero_eq_eval_zero]
    have bc : A.v.coeff 1=b := by simp [V]
    funext j
    fin_cases j <;> simp [coordinates,deg,sc,pc,bc,Pi.smul_apply,K,pow_two]
  have eq : s^4 • delta (coordinates A)=(((5040/4620:ℚ)^2)*c) • coordinates (reducedChart (2 • G)) := by
    rw [←delta_scale,co,branch_values,hc,mul_smul]
  refine ⟨((5040/4620:ℚ)^2*c)/s^4,div_ne_zero (mul_ne_zero (by norm_num) cn) (pow_ne_zero _ sn),?_⟩
  funext j
  have h := congrFun eq j
  change s^4*_= _*_ at h
  change _=((5040/4620:ℚ)^2*c/s^4)*_
  rw [div_mul_eq_mul_div,eq_div_iff (pow_ne_zero 4 sn)]
  exact (mul_comm _ _).trans h

theorem ramified_double {G : DivisorClass} (d : (reducedChart G).u.natDegree=2)
    (n : let A := reducedChart G
         norm2 (-A.u.coeff 1) (A.u.coeff 0) (A.v.coeff 0) (A.v.coeff 1)=0) : agrees G := by
  let A := reducedChart G
  let s := -A.u.coeff 1
  let p := A.u.coeff 0
  let a := A.v.coeff 0
  let b := A.v.coeff 1
  change A.u.natDegree=2 at d
  change 2*(a^2+s*a*b+p*b^2)=0 at n
  have H : Reduced A := (reduced_spec G).1
  have U : A.u=X^2-C s*X+C p := by simpa [s,p] using monic_quadratic_eq A.monic d
  have V : A.v=C b*X+C a := eq_X_add_C_of_natDegree_le_one (by have := semi_natDegree H (by omega); omega)
  by_cases bn : b=0
  · have az : a=0 := by rw [bn] at n; nlinarith
    apply zero_ordinate_double d
    change A.v=0
    simp [V,az,bn]
  let x := -a/b
  have root : A.u.eval x=0 := by
    rw [U]; simp only [eval_sub,eval_add,eval_pow,eval_mul,eval_C,eval_X]
    dsimp [x]; field_simp [bn]; linear_combination n/2
  have v0 : A.v.eval x=0 := by
    rw [V]; simp only [eval_add,eval_mul,eval_C,eval_X]; dsimp [x]; field_simp [bn]; ring
  have f := point_eq A root
  have x0 : x=0 := curve_eval_zero (by rw [curve_eval,←f,v0]; norm_num)
  have az : a=0 := by rw [x0,V] at v0; simpa using v0
  have pz : p=0 := by rw [x0,U] at root; simpa using root
  obtain ⟨_,Q⟩ := chart_relations H d
  change rem1 s p=2*a*b+s*b^2 at Q
  rw [az,pz] at Q
  have sn : s≠0 := by intro z; norm_num [rem1,z] at Q
  apply branch_plus_point s b sn
  · change A.u=_; rw [U,pz,map_zero]; ring
  · change A.v=_; rw [V,az,map_zero,add_zero]
  · unfold rem1 at Q
    unfold fourth
    linear_combination -Q/4620

#print axioms ramified_double
end
end MagicSquares.Witness.EdgeSieve.Edge01MordellWeil
