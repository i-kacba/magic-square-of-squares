import MagicSquareResearch.MixedMumfordNormalUnique
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.LinearAlgebra.Projectivization.Basic

/-! Kummer coordinates of the mixed odd quintic, using its reduced charts. -/
namespace MagicSquareCenter.MixedMordellWeil

open Polynomial MixedCantorLog MixedCantorGeometry MixedMumfordNormal
noncomputable section

def reducedChart (G : AffinePicard) : Chart :=
  (exists_unique_reduced G).exists.choose

theorem reducedChart_spec (G : AffinePicard) :
    (reducedChart G).u.natDegree≤2 ∧ ∃ sa : Semi (reducedChart G), semiClass _ sa=G :=
  (exists_unique_reduced G).exists.choose_spec

def fourth {B : Type*} [CommRing B] (s p b : B) : B :=
  b^2-80-126*s+16*s^2-s^3+s*p

def polar {B : Type*} [CommRing B] (s p : B) : B :=
  s+160*p+126*s*p-32*p^2+s*p^2

def mixedModel {B : Type*} [CommRing B] (x : B) : B :=
  x*(x^4-16*x^3+126*x^2+80*x+1)

/-- The polynomial fourth coordinate agrees with the usual polar formula
after multiplying by the square of the difference of the abscissae. -/
theorem fourth_polar_identity {B : Type*} [CommRing B] {x z a b : B}
    (hx : (a+b*x)^2=mixedModel x) (hz : (a+b*z)^2=mixedModel z) :
    (x-z)^2*fourth (x+z) (x*z) b=polar (x+z) (x*z)-2*(a+b*x)*(a+b*z) := by
  unfold fourth polar mixedModel at *
  linear_combination hx+hz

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

def kummer (G : AffinePicard) : Projectivization ℚ (Fin 4 → ℚ) :=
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

private theorem eq_u_and_square {A B : Chart} (sa : Semi A) (sb : Semi B)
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
      conv_lhs => rw [monic_quadratic_eq sa.1 a₂]
      conv_rhs => rw [monic_quadratic_eq sb.1 b₂]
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
    have F := dvd_sub sa.2.2 (ue.symm ▸ sb.2.2)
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
        conv_lhs => rw [sa.1.eq_X_add_C a₁]
        conv_rhs => rw [sb.1.eq_X_add_C b₁]
        rw [hc]
      have da := semi_natDegree sa (by omega)
      have db := semi_natDegree sb (by omega)
      have F := dvd_sub sa.2.2 (ue.symm ▸ sb.2.2)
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
theorem coordinates_class_eq_or_neg {A B : Chart} (sa : Semi A) (sb : Semi B)
    (ha : A.u.natDegree≤2) (hb : B.u.natDegree≤2) (e : coordinates A=coordinates B) :
    semiClass A sa=semiClass B sb ∨ semiClass A sa= -semiClass B sb := by
  obtain ⟨u,v⟩ := eq_u_and_square sa sb ha hb e
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp v with v|v
  · have E : A=B := by cases A; cases B; simp_all
    left
    subst B
    rfl
  · have E : A=conjugate B := by cases A; cases B; simp_all [conjugate]
    by_cases p : 0<B.u.natDegree
    · have va := valid_of_semi sa (by simpa only [u] using p) ha
      have vb := valid_of_semi sb p hb
      right
      rw [semiClass_of_valid sa va,semiClass_of_valid sb vb,E]
      exact eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using classOf_add_conjugate vb)
    · have hB := (semi_degree_zero sb (by omega)).1
      rw [semiClass_of_u_eq_one sa (u.trans hB),semiClass_of_u_eq_one sb hB]
      exact Or.inl rfl

theorem reduced_coordinates_eq_or_neg {G H : AffinePicard}
    (e : coordinates (reducedChart G)=coordinates (reducedChart H)) : G=H ∨ G= -H := by
  obtain ⟨bg,sg,hg⟩ := reducedChart_spec G
  obtain ⟨bh,sh,hh⟩ := reducedChart_spec H
  simpa only [hg,hh] using coordinates_class_eq_or_neg sg sh bg bh e

#print axioms fourth_polar_identity
#print axioms reduced_coordinates_eq_or_neg

end
end MagicSquareCenter.MixedMordellWeil

