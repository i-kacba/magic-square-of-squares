import MagicSquareResearch.Edge01MordellWeilHeight
import MagicSquareResearch.MixedMordellWeilPolynomialHeight

/-! Rational coefficient height bounds in the three reduced Edge01 charts. -/
namespace MagicSquares.Witness.EdgeSieve.Edge01MordellWeil

open Polynomial Edge01Abel Edge01Abel.Cantor Edge01SelmerRank
open scoped nonZeroDivisors
noncomputable section
open MagicSquareCenter.MixedMordellWeil (HeightControlled PolyHeightControlled)

def modelValue (x : ℚ) : ℚ := 4620*x^5-9651*x^3+5040*x

theorem curve_eval (x : ℚ) : curve.eval x=modelValue x := by
  rw [Edge01Abel.Cantor.curve,Edge01Abel.eval_curvePolynomial]
  unfold modelValue
  ring

def rem0 (s p : ℚ) := -p*(4620*(s^3-2*s*p)-9651*s)
def rem1 (s p : ℚ) := 4620*(s^4-3*s^2*p+p^2)-9651*(s^2-p)+5040

/-- Remainders of f-v² on division by X²-sX+p. No abscissa difference is inverted. -/
theorem chart_relations {A : Chart} (H : Reduced A) (deg : A.u.natDegree=2) :
    let s := -A.u.coeff 1
    let p := A.u.coeff 0
    let a := A.v.coeff 0
    let b := A.v.coeff 1
    rem0 s p=a^2-p*b^2 ∧ rem1 s p=2*a*b+s*b^2 := by
  let s := -A.u.coeff 1
  let p := A.u.coeff 0
  let a := A.v.coeff 0
  let b := A.v.coeff 1
  let L : ℚ[X] := C (rem0 s p-a^2+p*b^2)+C (rem1 s p-2*a*b-s*b^2)*X
  let q : ℚ[X] := C 4620*X^3+C (4620*s)*X^2+C (4620*(s^2-p)-9651)*X+C (4620*(s^3-2*s*p)-9651*s-b^2)
  have U : A.u=X^2-C s*X+C p := by simpa [s,p] using monic_quadratic_eq A.monic deg
  have V : A.v=C b*X+C a := eq_X_add_C_of_natDegree_le_one (by have := semi_natDegree H (by omega); omega)
  have E : curve-A.v^2=A.u*q+L := by
    rw [U,V]; apply Polynomial.funext; intro x
    simp [q,L,rem0,rem1,curve_eval,modelValue]
    ring
  have D : A.u∣L := (dvd_add_right (dvd_mul_right A.u q)).mp (E ▸ A.valid)
  have le : L.natDegree≤1 := (natDegree_add_le _ _).trans (max_le (by rw [natDegree_C]; decide)
    ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  have Z := eq_zero_of_dvd_of_natDegree_lt D (by omega)
  let A0 := rem0 s p-a^2+p*b^2
  let A1 := rem1 s p-2*a*b-s*b^2
  have zl : C A0+C A1*X=(0:ℚ[X]) := Z
  have R := congrArg (eval (0:ℚ)) zl
  have S := congrArg (eval (1:ℚ)) zl
  simp only [eval_add,eval_C,eval_mul,eval_X,eval_zero,mul_zero,add_zero,mul_one] at R S
  change rem0 s p=a^2-p*b^2 ∧ rem1 s p=2*a*b+s*b^2
  dsimp only [A0,A1] at R S
  exact ⟨by linear_combination R,by linear_combination S-R⟩

private abbrev k (i : Fin 4) (G : DivisorClass) := coordinates (reducedChart G) i
private abbrev s (G : DivisorClass) := -(reducedChart G).u.coeff 1
private abbrev p (G : DivisorClass) := (reducedChart G).u.coeff 0
private abbrev a (G : DivisorClass) := (reducedChart G).v.coeff 0
private abbrev b (G : DivisorClass) := (reducedChart G).v.coeff 1
private abbrev Controlled := HeightControlled kummerHeight

theorem coordinate_controlled (i : Fin 4) : Controlled (k i) := by
  refine ⟨1,0,by norm_num,fun G => ?_⟩
  rw [one_mul,add_zero,kummerHeight,kummer,Projectivization.logHeight_mk]
  obtain ⟨j,hj⟩ := coordinates_has_one (reducedChart G)
  let f : Fin 2 → Fin 4 := ![i,j]
  have E : coordinates (reducedChart G) ∘ f=![k i G,1] := by
    funext l
    fin_cases l <;> simp [f,hj]
  rw [Height.logHeight₁_eq_logHeight,←E]
  exact Height.logHeight_comp_le f _

private theorem leading_linear (G : DivisorClass) (eq : (reducedChart G).u.natDegree=1) :
    (reducedChart G).u.coeff 1=1 := by
  obtain ⟨H,_⟩ := reduced_spec G
  exact eq ▸ (reducedChart G).monic.coeff_natDegree

private theorem zero_chart (G : DivisorClass) (eq : (reducedChart G).u.natDegree=0) :
    (reducedChart G).u=1 ∧ (reducedChart G).v=0 := by
  obtain ⟨H,_⟩ := reduced_spec G
  exact semi_degree_zero H eq

private theorem p_controlled : Controlled p := by
  classical
  have E (G : DivisorClass) :
      p G=(if (reducedChart G).u.natDegree=2 then k 2 G else if (reducedChart G).u.natDegree=1 then -k 2 G else 1) := by
    by_cases two : (reducedChart G).u.natDegree=2
    · simp [k,coordinates,two]
    by_cases one : (reducedChart G).u.natDegree=1
    · simp [k,coordinates,one]
    have zero := (reduced_spec G).1.1
    have hu := (zero_chart G (by omega)).1
    simp [p,hu]
  simpa only [←E] using HeightControlled.ite kummerHeight_nonneg (fun G => (reducedChart G).u.natDegree=2)
    (coordinate_controlled 2) (HeightControlled.ite kummerHeight_nonneg (fun G => (reducedChart G).u.natDegree=1)
      (coordinate_controlled 2).neg (HeightControlled.const 1))

private theorem s_controlled : Controlled s := by
  classical
  have E (G : DivisorClass) :
      s G=(if (reducedChart G).u.natDegree=2 then k 1 G else if (reducedChart G).u.natDegree=1 then -1 else 0) := by
    by_cases two : (reducedChart G).u.natDegree=2
    · simp [s,k,coordinates,two]
    by_cases one : (reducedChart G).u.natDegree=1
    · simp [s,one,leading_linear G one]
    have zero := (reduced_spec G).1.1
    have hu := (zero_chart G (by omega)).1
    simp [s,hu,coeff_one]
  simpa only [←E] using HeightControlled.ite kummerHeight_nonneg (fun G => (reducedChart G).u.natDegree=2)
    (coordinate_controlled 1) (HeightControlled.ite kummerHeight_nonneg (fun G => (reducedChart G).u.natDegree=1)
      (HeightControlled.const (-1)) (HeightControlled.const 0))

private theorem b_controlled : Controlled b := by
  classical
  apply HeightControlled.of_sq
  have F : Controlled (fun G => 4620*(k 3 G-(9651/4620)*s G+s G^3-s G*p G)) :=
    (HeightControlled.const 4620).mul ((((coordinate_controlled 3).sub
      ((HeightControlled.const (9651/4620)).mul s_controlled)).add (s_controlled.pow 3)).sub
      (s_controlled.mul p_controlled))
  have E (G : DivisorClass) : b G^2=
      (if (reducedChart G).u.natDegree=2 then 4620*(k 3 G-(9651/4620)*s G+s G^3-s G*p G) else 0) := by
    obtain ⟨semi,_⟩ := reduced_spec G
    have bound := semi.1
    by_cases two : (reducedChart G).u.natDegree=2
    · simp [k,coordinates,two,fourth,b,s,p]
      ring
    by_cases one : (reducedChart G).u.natDegree=1
    · have h := semi_natDegree semi (by omega)
      have V : b G=0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [two,V]
    · have h := (zero_chart G (by omega)).2
      simp [b,two,h]
  simpa only [←E] using HeightControlled.ite kummerHeight_nonneg (fun G => (reducedChart G).u.natDegree=2) F
    (HeightControlled.const 0)

private theorem a_controlled : Controlled a := by
  classical
  apply HeightControlled.of_sq
  let c (r : ℚ) : Controlled (fun _ => r) := HeightControlled.const r
  let x (G : DivisorClass) := -p G
  have xc : Controlled x := p_controlled.neg
  have quadratic : Controlled (fun G => rem0 (s G) (p G)+p G*b G^2) := by
    unfold rem0
    exact (p_controlled.neg.mul (((c 4620).mul ((s_controlled.pow 3).sub
      (((c 2).mul s_controlled).mul p_controlled))).sub ((c 9651).mul s_controlled))).add
      (p_controlled.mul (b_controlled.pow 2))
  have linear : Controlled (fun G => modelValue (x G)) :=
    ((((c 4620).mul (xc.pow 5)).sub ((c 9651).mul (xc.pow 3))).add ((c 5040).mul xc))
  have eqlin (G : DivisorClass) (one : (reducedChart G).u.natDegree=1) : a G^2=modelValue (x G) := by
    obtain ⟨sa,_⟩ := reduced_spec G
    have vu := semi_natDegree sa (by omega)
    have V : (reducedChart G).v=C (a G) := eq_C_of_natDegree_eq_zero (by omega)
    have U : (reducedChart G).u=X-C (x G) := by
      simpa only [x,p,map_neg,sub_neg_eq_add] using (reducedChart G).monic.eq_X_add_C one
    obtain ⟨q,E⟩ := (reducedChart G).valid
    rw [U,V] at E
    have H := congrArg (eval (x G)) E
    simp only [eval_sub,eval_pow,eval_C,eval_mul,eval_X,sub_self,zero_mul,curve_eval] at H
    linear_combination -H
  have E (G : DivisorClass) : a G^2=
      (if (reducedChart G).u.natDegree=2 then rem0 (s G) (p G)+p G*b G^2
       else if (reducedChart G).u.natDegree=1 then modelValue (x G) else 0) := by
    obtain ⟨semi,_⟩ := reduced_spec G
    have bound := semi.1
    by_cases two : (reducedChart G).u.natDegree=2
    · rw [if_pos two]
      have R := (chart_relations semi two).1
      change rem0 (s G) (p G)=a G^2-p G*b G^2 at R
      linear_combination -R
    by_cases one : (reducedChart G).u.natDegree=1
    · simp only [if_neg two,if_pos one,eqlin G one]
    · have V := (zero_chart G (by omega)).2
      simp [two,one,a,V]
  simpa only [←E] using HeightControlled.ite kummerHeight_nonneg (fun G => (reducedChart G).u.natDegree=2)
    quadratic (HeightControlled.ite kummerHeight_nonneg (fun G => (reducedChart G).u.natDegree=1) linear
      (HeightControlled.const 0))

theorem abscissa_controlled : PolyHeightControlled kummerHeight (fun G => (reducedChart G).u) := by
  refine ⟨⟨2,fun G => (reduced_spec G).1.1⟩,fun i => ?_⟩
  rcases i with _|i
  · exact p_controlled
  rcases i with _|i
  · simpa only [neg_neg] using s_controlled.neg
  rcases i with _|i
  · have E (G : DivisorClass) : (reducedChart G).u.coeff 2=if (reducedChart G).u.natDegree=2 then 1 else 0 := by
      obtain ⟨H,_⟩ := reduced_spec G
      have bound := H.1
      by_cases eq : (reducedChart G).u.natDegree=2
      · rw [if_pos eq]
        exact eq ▸ (reducedChart G).monic.coeff_natDegree
      · rw [if_neg eq]
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    simpa only [←E] using HeightControlled.ite kummerHeight_nonneg (fun G => (reducedChart G).u.natDegree=2)
      (HeightControlled.const 1) (HeightControlled.const 0)
  · have E (G : DivisorClass) : (reducedChart G).u.coeff (i+3)=0 :=
      coeff_eq_zero_of_natDegree_lt ((reduced_spec G).1.1.trans_lt (by omega))
    simpa only [E] using HeightControlled.const (h:=kummerHeight) 0

theorem ordinate_controlled : PolyHeightControlled kummerHeight (fun G => (reducedChart G).v) := by
  have bound (G : DivisorClass) : (reducedChart G).v.natDegree≤1 := by
    obtain ⟨H,_⟩ := reduced_spec G
    have degree := H.1
    by_cases zero : (reducedChart G).u.natDegree=0
    · simp [(zero_chart G zero).2]
    · have hd := semi_natDegree H (by omega)
      omega
  refine ⟨⟨1,bound⟩,fun i => ?_⟩
  rcases i with _|i
  · exact a_controlled
  rcases i with _|i
  · exact b_controlled
  · have E (G : DivisorClass) : (reducedChart G).v.coeff (i+2)=0 :=
      coeff_eq_zero_of_natDegree_lt ((bound G).trans_lt (by omega))
    simpa only [E] using HeightControlled.const (h:=kummerHeight) 0

#print axioms abscissa_controlled
#print axioms ordinate_controlled

end
end MagicSquares.Witness.EdgeSieve.Edge01MordellWeil
