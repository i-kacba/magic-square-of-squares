import MagicSquareResearch.MixedMordellWeilPolynomialHeight
import MagicSquareResearch.MixedKummerDuplicationCharts

/-! The two descriptions of a reduced chart have comparable heights:
the normalized Kummer tuple bounds each Mumford coefficient. -/
namespace MagicSquareCenter.MixedMordellWeil

open Polynomial MixedCantorLog MixedCantorGeometry MixedMumfordNormal
open MixedKummerDuplication (rem0 chart_relations)
noncomputable section

private abbrev k (i : Fin 4) (G : AffinePicard) := coordinates (reducedChart G) i
private abbrev s (G : AffinePicard) := -(reducedChart G).u.coeff 1
private abbrev p (G : AffinePicard) := (reducedChart G).u.coeff 0
private abbrev a (G : AffinePicard) := (reducedChart G).v.coeff 0
private abbrev b (G : AffinePicard) := (reducedChart G).v.coeff 1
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

private theorem leading_linear (G : AffinePicard) (eq : (reducedChart G).u.natDegree=1) :
    (reducedChart G).u.coeff 1=1 := by
  obtain ⟨_,H,_⟩ := reducedChart_spec G
  exact eq ▸ H.1.coeff_natDegree

private theorem zero_chart (G : AffinePicard) (eq : (reducedChart G).u.natDegree=0) :
    (reducedChart G).u=1 ∧ (reducedChart G).v=0 := by
  obtain ⟨_,H,_⟩ := reducedChart_spec G
  exact semi_degree_zero H eq

private theorem p_controlled : Controlled p := by
  classical
  have E (G : AffinePicard) :
      p G=(if (reducedChart G).u.natDegree=2 then k 2 G else if (reducedChart G).u.natDegree=1 then -k 2 G else 1) := by
    by_cases two : (reducedChart G).u.natDegree=2
    · simp [k,coordinates,two]
    by_cases one : (reducedChart G).u.natDegree=1
    · simp [k,coordinates,one]
    have zero := (reducedChart_spec G).1
    have hu := (zero_chart G (by omega)).1
    simp [p,hu]
  simpa only [←E] using HeightControlled.ite kummerHeight_nonneg (fun G => (reducedChart G).u.natDegree=2)
    (coordinate_controlled 2) (HeightControlled.ite kummerHeight_nonneg (fun G => (reducedChart G).u.natDegree=1)
      (coordinate_controlled 2).neg (HeightControlled.const 1))

private theorem s_controlled : Controlled s := by
  classical
  have E (G : AffinePicard) :
      s G=(if (reducedChart G).u.natDegree=2 then k 1 G else if (reducedChart G).u.natDegree=1 then -1 else 0) := by
    by_cases two : (reducedChart G).u.natDegree=2
    · simp [s,k,coordinates,two]
    by_cases one : (reducedChart G).u.natDegree=1
    · simp [s,one,leading_linear G one]
    have zero := (reducedChart_spec G).1
    have hu := (zero_chart G (by omega)).1
    simp [s,hu,coeff_one]
  simpa only [←E] using HeightControlled.ite kummerHeight_nonneg (fun G => (reducedChart G).u.natDegree=2)
    (coordinate_controlled 1) (HeightControlled.ite kummerHeight_nonneg (fun G => (reducedChart G).u.natDegree=1)
      (HeightControlled.const (-1)) (HeightControlled.const 0))

private theorem b_controlled : Controlled b := by
  classical
  apply HeightControlled.of_sq
  have F : Controlled (fun G => k 3 G+80+126*s G-16*s G^2+s G^3-s G*p G) :=
    (((((coordinate_controlled 3).add (HeightControlled.const 80)).add
      ((HeightControlled.const 126).mul s_controlled)).sub
      ((HeightControlled.const 16).mul (s_controlled.pow 2))).add (s_controlled.pow 3)).sub
      (s_controlled.mul p_controlled)
  have E (G : AffinePicard) : b G^2=
      (if (reducedChart G).u.natDegree=2 then k 3 G+80+126*s G-16*s G^2+s G^3-s G*p G else 0) := by
    obtain ⟨bound,semi,_⟩ := reducedChart_spec G
    by_cases two : (reducedChart G).u.natDegree=2
    · simp [k,coordinates,two,fourth]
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
  let x (G : AffinePicard) := -p G
  have xc : Controlled x := p_controlled.neg
  have quadratic : Controlled (fun G => rem0 (s G) (p G)+p G*b G^2) := by
    unfold rem0
    exact (p_controlled.neg.mul
      (((((s_controlled.pow 3).sub (((c 2).mul s_controlled).mul p_controlled)).sub
        ((c 16).mul (s_controlled.pow 2))).add ((c 16).mul p_controlled)).add
          ((c 126).mul s_controlled) |>.add (c 80))).add (p_controlled.mul (b_controlled.pow 2))
  have linear : Controlled (fun G => mixedModel (x G)) :=
    xc.mul (((((xc.pow 4).sub ((c 16).mul (xc.pow 3))).add
      ((c 126).mul (xc.pow 2))).add ((c 80).mul xc)).add (c 1))
  have eqlin (G : AffinePicard) (one : (reducedChart G).u.natDegree=1) : a G^2=mixedModel (x G) := by
    obtain ⟨_,sa,_⟩ := reducedChart_spec G
    have vu := semi_natDegree sa (by omega)
    have V : (reducedChart G).v=C (a G) := eq_C_of_natDegree_eq_zero (by omega)
    have U : (reducedChart G).u=X-C (x G) := by
      simpa only [x,p,map_neg,sub_neg_eq_add] using sa.1.eq_X_add_C one
    obtain ⟨q,E⟩ := sa.2.2
    rw [U,V] at E
    have H := congrArg (eval (x G)) E
    simp only [eval_sub,eval_pow,eval_C,eval_mul,eval_X,sub_self,zero_mul,curve_eval] at H
    unfold MixedPairHalf.D at H
    unfold mixedModel
    linear_combination -H
  have E (G : AffinePicard) : a G^2=
      (if (reducedChart G).u.natDegree=2 then rem0 (s G) (p G)+p G*b G^2
       else if (reducedChart G).u.natDegree=1 then mixedModel (x G) else 0) := by
    obtain ⟨bound,semi,_⟩ := reducedChart_spec G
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
  refine ⟨⟨2,fun G => (reducedChart_spec G).1⟩,fun i => ?_⟩
  rcases i with _|i
  · exact p_controlled
  rcases i with _|i
  · simpa only [neg_neg] using s_controlled.neg
  rcases i with _|i
  · have E (G : AffinePicard) : (reducedChart G).u.coeff 2=if (reducedChart G).u.natDegree=2 then 1 else 0 := by
      obtain ⟨bound,H,_⟩ := reducedChart_spec G
      by_cases eq : (reducedChart G).u.natDegree=2
      · rw [if_pos eq]
        exact eq ▸ H.1.coeff_natDegree
      · rw [if_neg eq]
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    simpa only [←E] using HeightControlled.ite kummerHeight_nonneg (fun G => (reducedChart G).u.natDegree=2)
      (HeightControlled.const 1) (HeightControlled.const 0)
  · have E (G : AffinePicard) : (reducedChart G).u.coeff (i+3)=0 :=
      coeff_eq_zero_of_natDegree_lt ((reducedChart_spec G).1.trans_lt (by omega))
    simpa only [E] using HeightControlled.const (h:=kummerHeight) 0

theorem ordinate_controlled : PolyHeightControlled kummerHeight (fun G => (reducedChart G).v) := by
  have bound (G : AffinePicard) : (reducedChart G).v.natDegree≤1 := by
    obtain ⟨degree,H,_⟩ := reducedChart_spec G
    by_cases zero : (reducedChart G).u.natDegree=0
    · simp [(zero_chart G zero).2]
    · have hd := semi_natDegree H (by omega)
      omega
  refine ⟨⟨1,bound⟩,fun i => ?_⟩
  rcases i with _|i
  · exact a_controlled
  rcases i with _|i
  · exact b_controlled
  · have E (G : AffinePicard) : (reducedChart G).v.coeff (i+2)=0 :=
      coeff_eq_zero_of_natDegree_lt ((bound G).trans_lt (by omega))
    simpa only [E] using HeightControlled.const (h:=kummerHeight) 0

#print axioms abscissa_controlled
#print axioms ordinate_controlled

end
end MagicSquareCenter.MixedMordellWeil

