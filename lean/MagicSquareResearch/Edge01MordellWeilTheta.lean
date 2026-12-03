import MagicSquareResearch.Edge01MordellWeilForms
import MagicSquareResearch.Edge01AbelCantorStarts
import MagicSquareResearch.Edge01SelmerRankTorsion

/-! The origin and theta divisor under physical duplication. -/
namespace MagicSquares.Witness.EdgeSieve.Edge01MordellWeil

open Polynomial Edge01Abel Edge01Abel.Cantor Edge01SelmerRank
open scoped nonZeroDivisors
noncomputable section
theorem curve_eval_zero {x : ℚ} (h : curve.eval x=0) : x=0 := by
  rw [curve_factorization] at h
  simp only [uA,uB,eval_mul,eval_C,eval_X,eval_sub,eval_pow] at h
  rcases mul_eq_zero.mp h with h₁|h₂
  · exact (mul_eq_zero.mp h₁).resolve_left (by norm_num)
  · rcases mul_eq_zero.mp h₂ with hA|hB
    · exact ((by decide +kernel : ¬IsSquare (21/20:ℚ))
        ((isSquare_iff_exists_sq _).mpr ⟨x,(sub_eq_zero.mp hA).symm⟩)).elim
    · exact ((by decide +kernel : ¬IsSquare (80/77:ℚ))
        ((isSquare_iff_exists_sq _).mpr ⟨x,(sub_eq_zero.mp hB).symm⟩)).elim


def agrees (G : DivisorClass) : Prop := ∃ k : ℚ, k≠0 ∧
  delta (coordinates (reducedChart G))=k • coordinates (reducedChart (2 • G))

theorem empty_coords : coordinates (reducedChart 0)=![0,0,0,1] := by
  let O : Chart := ⟨1,0,monic_one,one_dvd _⟩
  have E : chartClass O=0 := chart_degree_zero (by simp [O])
  rw [←E,reduced_of_chart (A:=O) (by simp [Reduced,O])]
  simp [coordinates,O]

theorem agrees_zero : agrees 0 := by
  refine ⟨factor,by norm_num [factor],?_⟩
  rw [smul_zero,empty_coords,at_origin]

theorem point_eq (A : Chart) {x : ℚ} (Z : A.u.eval x=0) :
    (A.v.eval x)^2=modelValue x := by
  obtain ⟨q,D⟩ := A.valid
  have P := congrArg (eval x) D
  rw [eval_sub,eval_pow,eval_mul,Z,zero_mul,curve_eval,sub_eq_zero] at P
  exact P.symm

theorem theta_double {G : DivisorClass} (deg : (reducedChart G).u.natDegree=1) : agrees G := by
  let A := reducedChart G
  let x := -A.u.coeff 0
  let y := A.v.coeff 0
  have cl : chartClass A=G := (reduced_spec G).2
  have H : Reduced A := (reduced_spec G).1
  change A.u.natDegree=1 at deg
  have U : A.u=X-C x := by simpa [x] using A.monic.eq_X_add_C deg
  have V : A.v=C y := by
    have d := semi_natDegree H (by omega)
    exact eq_C_of_natDegree_eq_zero (by omega)
  have Y := point_eq A (x:=x) (by simp [U])
  rw [V,eval_C] at Y
  have co : coordinates A=![0,1,x,x^2] := by simp [coordinates,deg,x]
  change ∃ k : ℚ, k≠0 ∧ delta (coordinates A)=k • coordinates (reducedChart (2 • G))
  rw [co,theta_values]
  by_cases z : y=0
  · have Z : modelValue x=0 := by simpa [z] using Y.symm
    have x0 := curve_eval_zero ((curve_eval x).trans Z)
    have dz := chart_two_torsion (A:=A) (by rw [V,z,map_zero])
    rw [cl] at dz
    refine ⟨factor*(derivativeAt 0/4620)^2,by norm_num [factor,derivativeAt],?_⟩
    rw [dz,empty_coords,Z,x0]
    funext j
    fin_cases j <;> simp [Pi.smul_apply]
  · let b := derivativeAt x/(2*y)
    have J : 2*y*b=derivativeAt x := by dsimp [b]; field_simp [z]
    let w : ℚ[X] := C y+C b*(X-C x)
    have I : (X-C x)^2∣curve-w^2 := by
      refine ⟨C 4620*(X^3+C (2*x)*X^2+C (3*x^2)*X+C (4*x^3))-C 9651*(X+C (2*x))-C (b^2),?_⟩
      apply Polynomial.funext
      intro t
      simp only [w,eval_sub,eval_pow,eval_mul,eval_add,eval_X,eval_C,curve_eval]
      unfold derivativeAt at J
      unfold modelValue at Y ⊢
      linear_combination -Y-(t-x)*J
    let T : Chart := ⟨(X-C x)^2,w,(monic_X_sub_C x).pow 2,I⟩
    have udeg : T.u.natDegree=2 := by simp [T]
    have wform : T.v=C b*X+C (y-b*x) := by
      change C y+C b*(X-C x)=_
      simp only [map_sub,map_mul]
      ring
    have wd : T.v.natDegree≤1 := by
      rw [wform]
      exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le) (by rw [natDegree_C]; decide))
    have R : Reduced T := ⟨by omega,by apply degree_lt_degree; omega⟩
    have same : A.u∣T.v-A.v := by
      rw [U,V]; change X-C x∣C y+C b*(X-C x)-C y; simp
    have E := unreduced_class A A T (by change (X-C x)^2=_; rw [U,pow_two]) same same
    rw [cl,←two_nsmul] at E
    have S : -T.u.coeff 1=2*x := by
      change -((X-C x)^2).coeff 1=_
      rw [show (X-C x)^2=X^2+C (-2*x)*X+C (x^2) by simp only [map_mul,map_neg,map_ofNat,map_pow]; ring]
      simp [-map_pow]
    have P : T.u.coeff 0=x^2 := by simp [T,coeff_zero_eq_eval_zero]
    have B : T.v.coeff 1=b := by simp [wform]
    have out : coordinates (reducedChart (2 • G))=![1,2*x,x^2,fourth (2*x) (x^2) b] := by
      rw [←E,reduced_of_chart R]; simp only [coordinates,if_pos udeg,S,P,B]
    have fne : modelValue x≠0 := Y ▸ pow_ne_zero 2 z
    refine ⟨factor*(4*modelValue x/4620),by exact mul_ne_zero (by norm_num [factor]) (div_ne_zero (mul_ne_zero (by norm_num) fne) (by norm_num)),?_⟩
    rw [out]
    funext j
    fin_cases j <;> simp [fourth,Pi.smul_apply,←J,←Y] <;> ring

#print axioms theta_double
end
end MagicSquares.Witness.EdgeSieve.Edge01MordellWeil
