import MagicSquareResearch.Edge01MordellWeilReduced
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization

/-! The normalized rational Kummer height of the Edge01 divisor class group. -/
namespace MagicSquares.Witness.EdgeSieve.Edge01MordellWeil

open Polynomial Edge01Abel Edge01Abel.Cantor Edge01SelmerRank
open scoped nonZeroDivisors
noncomputable section
theorem semi_natDegree {A : Chart} (semi : Reduced A) (pos : 0<A.u.natDegree) :
    A.v.natDegree<A.u.natDegree := by
  by_cases hv : A.v=0
  · simpa only [hv,natDegree_zero] using pos
  · apply (natDegree_lt_iff_degree_lt hv).mpr
    simpa only [degree_eq_natDegree A.monic.ne_zero] using semi.2

theorem semi_degree_zero {A : Chart} (semi : Reduced A) (h : A.u.natDegree=0) :
    A.u=1 ∧ A.v=0 := by
  have first := A.monic.natDegree_eq_zero.mp h
  have second := (modByMonic_eq_self_iff A.monic).mpr semi.2
  rw [first,modByMonic_one] at second
  exact ⟨first,second.symm⟩

/-- The polar coordinate is divided by the leading coefficient of the quintic. -/
def fourth (s p b : ℚ) : ℚ := b^2/4620 + (9651/4620)*s-s^3+s*p

/-- Homogeneous Kummer coordinates, normalized in the first nonzero slot. -/
def coordinates (A : Chart) : Fin 4 → ℚ :=
  if A.u.natDegree=2 then
    ![1,-A.u.coeff 1,A.u.coeff 0,fourth (-A.u.coeff 1) (A.u.coeff 0) (A.v.coeff 1)]
  else if A.u.natDegree=1 then
    ![0,1,-A.u.coeff 0,(-A.u.coeff 0)^2]
  else ![0,0,0,1]

theorem coordinates_has_one (A : Chart) : ∃ i : Fin 4, coordinates A i=1 := by
  by_cases h₂ : A.u.natDegree=2
  · exact ⟨0,by simp [coordinates,h₂]⟩
  · by_cases h₁ : A.u.natDegree=1
    · exact ⟨1,by simp [coordinates,h₁]⟩
    · exact ⟨3,by simp [coordinates,h₂,h₁]⟩

theorem coordinates_ne_zero (A : Chart) : coordinates A≠0 := by
  obtain ⟨i,hi⟩ := coordinates_has_one A
  intro eq
  have H := congrFun eq i
  simp [hi] at H

def kummer (G : DivisorClass) : Projectivization ℚ (Fin 4 → ℚ) :=
  Projectivization.mk ℚ (coordinates (reducedChart G)) (coordinates_ne_zero _)

theorem monic_quadratic_eq {p : ℚ[X]} (hm : p.Monic) (hd : p.natDegree=2) :
    p=X^2+C (p.coeff 1)*X+C (p.coeff 0) := by
  obtain ⟨a,b,e⟩ := isMonicOfDegree_two_iff.mp ⟨hd,hm⟩
  have ha : p.coeff 1=a := by
    conv_lhs => rw [e]
    simp
  have hb : p.coeff 0=b := by
    conv_lhs => rw [e]
    simp
  rwa [ha,hb]

private theorem sq_sub_linear {v w : ℚ[X]}
    (hv : v.natDegree≤1) (hw : w.natDegree≤1) (h : (v.coeff 1)^2=(w.coeff 1)^2) :
    (v^2-w^2).natDegree≤1 := by
  have E : v^2-w^2=C ((v.coeff 0)^2-(w.coeff 0)^2)+
      C (2*(v.coeff 1*v.coeff 0-w.coeff 1*w.coeff 0))*X := by
    apply Polynomial.funext
    intro x
    simp only [eval_sub,eval_pow,eval_add,eval_C,eval_mul,eval_X]
    rw [show v.eval x=v.coeff 1*x+v.coeff 0 by
          conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hv]
          simp,
        show w.eval x=w.coeff 1*x+w.coeff 0 by
          conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hw]
          simp]
    linear_combination x^2*h
  rw [E]
  apply le_trans (natDegree_add_le _ _)
  apply max_le
  · rw [natDegree_C]
    exact Nat.zero_le _
  · exact (natDegree_C_mul_le _ _).trans natDegree_X_le

private theorem same_degree {A B : Chart}
    (ha : A.u.natDegree≤2) (hb : B.u.natDegree≤2) (e : coordinates A=coordinates B) :
    A.u.natDegree=B.u.natDegree := by
  have e₀ := congrFun e (0:Fin 4)
  have e₁ := congrFun e (1:Fin 4)
  by_cases a₂ : A.u.natDegree=2 <;> by_cases b₂ : B.u.natDegree=2
  · exact a₂.trans b₂.symm
  · by_cases b₁ : B.u.natDegree=1 <;> norm_num [coordinates,a₂,b₂,b₁] at e₀
  · by_cases a₁ : A.u.natDegree=1 <;> norm_num [coordinates,a₂,b₂,a₁] at e₀
  · by_cases a₁ : A.u.natDegree=1 <;> by_cases b₁ : B.u.natDegree=1
    · omega
    · norm_num [coordinates,a₂,b₂,a₁,b₁] at e₁
    · norm_num [coordinates,a₂,b₂,a₁,b₁] at e₁
    · omega

private theorem eq_u_and_square {A B : Chart} (sa : Reduced A) (sb : Reduced B)
    (ha : A.u.natDegree≤2) (hb : B.u.natDegree≤2) (e : coordinates A=coordinates B) :
    A.u=B.u ∧ A.v^2=B.v^2 := by
  have de := same_degree ha hb e
  have e₁ := congrFun e (1:Fin 4)
  have e₂ := congrFun e (2:Fin 4)
  have e₃ := congrFun e (3:Fin 4)
  by_cases a₂ : A.u.natDegree=2
  · have b₂ : B.u.natDegree=2 := de.symm.trans a₂
    have hc₁ : A.u.coeff 1=B.u.coeff 1 := by simpa [coordinates,a₂,b₂] using e₁
    have hc₀ : A.u.coeff 0=B.u.coeff 0 := by simpa [coordinates,a₂,b₂] using e₂
    have ue : A.u=B.u := by
      conv_lhs => rw [monic_quadratic_eq A.monic a₂]
      conv_rhs => rw [monic_quadratic_eq B.monic b₂]
      rw [hc₁,hc₀]
    have height_eq : (A.v.coeff 1)^2=(B.v.coeff 1)^2 := by
      simp only [coordinates,if_pos a₂,if_pos b₂] at e₃
      change fourth (-A.u.coeff 1) (A.u.coeff 0) (A.v.coeff 1)=
        fourth (-B.u.coeff 1) (B.u.coeff 0) (B.v.coeff 1) at e₃
      rw [hc₁,hc₀] at e₃
      unfold fourth at e₃
      linarith
    have da := semi_natDegree sa (by omega)
    have db := semi_natDegree sb (by omega)
    have F := dvd_sub A.valid (ue.symm ▸ B.valid)
    rw [show (curve-A.v^2)-(curve-B.v^2)=B.v^2-A.v^2 by ring] at F
    have Z := eq_zero_of_dvd_of_natDegree_lt F
      (show (B.v^2-A.v^2).natDegree<A.u.natDegree by
        rw [a₂]
        exact (sq_sub_linear (by omega) (by omega) height_eq.symm).trans_lt (by decide))
    exact ⟨ue,(sub_eq_zero.mp Z).symm⟩
  · have b₂ : B.u.natDegree≠2 := by omega
    by_cases a₁ : A.u.natDegree=1
    · have b₁ : B.u.natDegree=1 := de.symm.trans a₁
      have hc : A.u.coeff 0=B.u.coeff 0 := by simpa [coordinates,a₂,b₂,a₁,b₁] using e₂
      have ue : A.u=B.u := by
        conv_lhs => rw [A.monic.eq_X_add_C a₁]
        conv_rhs => rw [B.monic.eq_X_add_C b₁]
        rw [hc]
      have da := semi_natDegree sa (by omega)
      have db := semi_natDegree sb (by omega)
      have F := dvd_sub A.valid (ue.symm ▸ B.valid)
      rw [show (curve-A.v^2)-(curve-B.v^2)=B.v^2-A.v^2 by ring] at F
      have deg := natDegree_sub_le (B.v^2) (A.v^2)
      rw [natDegree_pow,natDegree_pow] at deg
      have Z := eq_zero_of_dvd_of_natDegree_lt F (by omega)
      exact ⟨ue,(sub_eq_zero.mp Z).symm⟩
    · obtain ⟨ua,va⟩ := semi_degree_zero sa (by omega)
      obtain ⟨ub,vb⟩ := semi_degree_zero sb (by omega)
      simp [ua,ub,va,vb]

/-- Equality of these normalized Kummer coordinates gives equality of the
class or its negative. This includes repeated abscissae. -/
theorem coordinates_class_eq_or_neg {A B : Chart} (sa : Reduced A) (sb : Reduced B)
    (ha : A.u.natDegree≤2) (hb : B.u.natDegree≤2) (e : coordinates A=coordinates B) :
    chartClass A=chartClass B ∨ chartClass A= -chartClass B := by
  obtain ⟨u,v⟩ := eq_u_and_square sa sb ha hb e
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp v with v|v
  · have E : A=B := by cases A; cases B; simp_all
    left
    subst B
    rfl
  · have E : A=conjugate B := by cases A; cases B; simp_all [conjugate]
    right
    rw [E]
    exact eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using class_conjugate B)

theorem reduced_coordinates_eq_or_neg {G H : DivisorClass}
    (e : coordinates (reducedChart G)=coordinates (reducedChart H)) : G=H ∨ G= -H := by
  obtain ⟨sg,hg⟩ := reduced_spec G
  obtain ⟨sh,hh⟩ := reduced_spec H
  simpa only [hg,hh] using coordinates_class_eq_or_neg sg sh sg.1 sh.1 e

def kummerHeight (G : DivisorClass) : ℝ := Projectivization.logHeight (kummer G)

theorem kummerHeight_nonneg (G : DivisorClass) : 0≤kummerHeight G :=
  Projectivization.logHeight_nonneg _

theorem coordinate_height_le (A : Chart) (i : Fin 4) :
    Height.logHeight₁ (coordinates A i) ≤ Height.logHeight (coordinates A) := by
  obtain ⟨j,hj⟩ := coordinates_has_one A
  let f : Fin 2 → Fin 4 := ![i,j]
  have E : coordinates A ∘ f = ![coordinates A i,1] := by
    funext k
    fin_cases k <;> simp [f,hj]
  rw [Height.logHeight₁_eq_logHeight,←E]
  exact Height.logHeight_comp_le f _

private theorem finite_coordinate_fiber (v : Fin 4 → ℚ) :
    {G : DivisorClass | coordinates (reducedChart G)=v}.Finite := by
  let S := {G : DivisorClass | coordinates (reducedChart G)=v}
  change S.Finite
  by_cases hn : S.Nonempty
  · obtain ⟨G,hG⟩ := hn
    have H : ({G,-G} : Set DivisorClass).Finite := by simp
    apply H.subset
    intro W hW
    have E : coordinates (reducedChart W)=coordinates (reducedChart G) :=
      hW.trans hG.symm
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using reduced_coordinates_eq_or_neg E
  · rw [Set.not_nonempty_iff_eq_empty.mp hn]
    exact Set.finite_empty

/-- Bounded Kummer height leaves only finitely many rational Jacobian classes.
The projective tuple has a coordinate equal to one, so each rational
coordinate has bounded one-coordinate height. -/
theorem northcott_kummerHeight : Northcott kummerHeight where
  finite_le bound := by
    let B : Set ℚ := {q | Height.logHeight₁ q≤bound}
    have finiteB : B.Finite := Northcott.finite_le (h := Height.logHeight₁ (K:=ℚ)) bound
    let _ : Finite B := finiteB.to_subtype
    let S := {G : DivisorClass | kummerHeight G≤bound}
    let f (G : DivisorClass) := coordinates (reducedChart G)
    let values (v : Fin 4 → B) : Fin 4 → ℚ := fun i => v i
    have imageFinite : (f '' S).Finite := by
      apply (Set.finite_range values).subset
      rintro _ ⟨G,hG,rfl⟩
      change kummerHeight G≤bound at hG
      rw [kummerHeight,kummer,Projectivization.logHeight_mk] at hG
      have bounded (i : Fin 4) : f G i∈B :=
        (coordinate_height_le (reducedChart G) i).trans hG
      exact ⟨fun i => ⟨f G i,bounded i⟩,rfl⟩
    exact Set.Finite.of_finite_fibers f imageFinite
      (fun v _ => (finite_coordinate_fiber v).inter_of_right _)

#print axioms northcott_kummerHeight

end
end MagicSquares.Witness.EdgeSieve.Edge01MordellWeil
