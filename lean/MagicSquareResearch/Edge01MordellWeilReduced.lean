import MagicSquareResearch.Edge01SelmerRankHalfGeometry
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! Unique reduced representatives of the Edge01 rational affine divisor classes. -/
namespace MagicSquares.Witness.EdgeSieve.Edge01MordellWeil

open Polynomial Edge01Abel Edge01Abel.Cantor Edge01SelmerRank
open scoped nonZeroDivisors
noncomputable section
abbrev R := ℚ[X]
private abbrev Y := ordinate
def Reduced (A : Chart) : Prop := A.u.natDegree≤2 ∧ A.v.degree<A.u.degree

theorem base_ne_zero {u : R} (h : u≠0) : base u≠0 :=
  fun z => h (QuadraticAlgebra.algebraMap_injective (z.trans (map_zero base).symm))

private theorem conjugation_mumford (A : Chart) :
    (mumford A).map (starRingEnd Affine)=mumford (conjugate A) := by
  have b (p : ℚ[X]) : star (base p)=base p := by
    apply QuadraticAlgebra.ext <;> simp [base,QuadraticAlgebra.re_star,QuadraticAlgebra.im_star]
  have y : star ordinate = -ordinate := by
    apply QuadraticAlgebra.ext <;> simp [ordinate,QuadraticAlgebra.re_star,QuadraticAlgebra.im_star]
  simp only [mumford,Ideal.map_span,Set.image_pair,conjugate,map_neg,sub_neg_eq_add]
  rw [map_sub]
  change Ideal.span {star (base A.u),star ordinate-star (base A.v)}=_
  rw [b,b,y]
  rw [show -ordinate-base A.v= -(ordinate+base A.v) by ring,Ideal.span_pair_neg]

private theorem ordinates_mumford (A : Chart) : ordinates (mumford A)=⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  refine mem_ordinates.mpr ⟨Y-base A.v,Ideal.subset_span (by simp),?_⟩
  simp [Y,base,ordinate]

private theorem ordinates_scalar (q : R) (I : Ideal Affine) :
    ordinates (principal (base q)*I)=Ideal.span {q}*ordinates I := by
  ext r
  rw [mem_ordinates,Ideal.mem_span_singleton_mul]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨z,hz,rfl⟩ := Ideal.mem_span_singleton_mul.mp hx
    exact ⟨z.im,mem_ordinates.mpr ⟨z,hz,rfl⟩,by simp [base,QuadraticAlgebra.im_mul]⟩
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨z,hz,rfl⟩ := mem_ordinates.mp hs
    exact ⟨base q*z,Ideal.mem_span_singleton_mul.mpr ⟨z,hz,rfl⟩,by simp [base,QuadraticAlgebra.im_mul]⟩

private theorem comap_principal (q : R) :
    Ideal.comap base (principal (base q))=Ideal.span {q} := by
  ext r
  change base r∈principal (base q) ↔ r∈Ideal.span ({q} : Set R)
  simp only [Ideal.mem_span_singleton,base,QuadraticAlgebra.algebraMap_dvd_iff_dvd]

private theorem norm_degree_of_im_ne_zero {z : Affine} (hz : z.im≠0) : 5≤z.norm.natDegree := by
  have E : z.norm=z.re^2-curve*z.im^2 := by
    simp only [QuadraticAlgebra.norm_def,zero_mul,add_zero]
    ring
  have hcurve : curve≠0 := by
    intro h
    have H : curve.natDegree=5 := curve_degree
    rw [h,natDegree_zero] at H
    contradiction
  have D : (curve*z.im^2).natDegree=5+2*z.im.natDegree := by
    rw [natDegree_mul hcurve (pow_ne_zero _ hz),curve_degree,natDegree_pow]
  have N : (z.re^2).natDegree=2*z.re.natDegree := natDegree_pow _ _
  rcases lt_trichotomy (z.re^2).natDegree (curve*z.im^2).natDegree with h|h|h
  · rw [E,natDegree_sub_eq_right_of_natDegree_lt h,D]
    omega
  · omega
  · rw [E,natDegree_sub_eq_left_of_natDegree_lt h]
    omega

private theorem same_ideal_of_reduced_class {A B : Chart} (ha : A.u.natDegree≤2) (hb : B.u.natDegree≤2)
    (e : chartClass A=chartClass B) : mumford A=mumford B := by
  obtain ⟨x,y,hx,_,eq⟩ := (ClassGroup.mk_eq_mk_of_coe_ideal (chart_value A) (chart_value B)).mp e
  let I := mumford A
  let H := mumford B
  let J := I*mumford (conjugate B)
  have ja : principal x*J=principal (y*base B.u) := by
    calc
      _ = (principal x*I)*mumford (conjugate B) := by rw [mul_assoc]
      _ = (principal y*H)*mumford (conjugate B) := by
        change (principal x*mumford A)*mumford (conjugate B)=_
        rw [eq]
      _ = _ := by
        rw [mul_assoc]
        change principal y*(mumford B*mumford (conjugate B))=_
        rw [mumford_mul_conjugate B.valid,Ideal.span_singleton_mul_span_singleton]
  have mem : y*base B.u∈principal x*J := ja.symm ▸ Ideal.subset_span (by simp)
  obtain ⟨z,_,hz⟩ := Ideal.mem_span_singleton_mul.mp mem
  have jz : J=principal z := by
    apply (Ideal.span_singleton_mul_right_inj hx).mp
    rw [ja,Ideal.span_singleton_mul_span_singleton,hz]
  have doubleConj (A : Chart) : conjugate (conjugate A)=A := by
    cases A
    simp [conjugate]
  have conjugateJ : Ideal.map (starRingEnd Affine) J=mumford (conjugate A)*H := by
    change Ideal.map (starRingEnd Affine) (mumford A*mumford (conjugate B))=
      mumford (conjugate A)*mumford B
    rw [Ideal.map_mul,conjugation_mumford,conjugation_mumford,doubleConj]
  have jsp : Ideal.map (starRingEnd Affine) J=principal (star z) := by
    rw [jz]
    change Ideal.map (starRingEnd Affine) (Ideal.span {z})=_
    rw [Ideal.map_span,Set.image_singleton,starRingEnd_apply]
  have normIdeal : principal (base z.norm)=principal (base (A.u*B.u)) := by
    calc
      _ = J * Ideal.map (starRingEnd Affine) J := by
        rw [jsp,jz,Ideal.span_singleton_mul_span_singleton]
        exact congrArg principal (QuadraticAlgebra.algebraMap_norm_eq_mul_star z)
      _ = (mumford A*mumford (conjugate A))*(mumford B*mumford (conjugate B)) := by
        rw [conjugateJ]
        change (mumford A*mumford (conjugate B))*(mumford (conjugate A)*mumford B)=_
        ac_rfl
      _ = _ := by
        rw [mumford_mul_conjugate A.valid,mumford_mul_conjugate B.valid,
          Ideal.span_singleton_mul_span_singleton,map_mul]
  have normDvd : z.norm∣A.u*B.u :=
    (Ideal.span_singleton_eq_span_singleton.mp
      (by simpa only [comap_principal] using congrArg (Ideal.comap base) normIdeal)).dvd
  have deg : z.norm.natDegree≤4 := by
    have D := natDegree_le_of_dvd normDvd (mul_ne_zero A.monic.ne_zero B.monic.ne_zero)
    rw [natDegree_mul A.monic.ne_zero B.monic.ne_zero] at D
    omega
  have zim : z.im=0 := by
    by_contra h
    have D := norm_degree_of_im_ne_zero h
    omega
  have zbase : z=base z.re := by
    exact QuadraticAlgebra.ext rfl zim
  have main : principal (base z.re)*H=principal (base B.u)*I := by
    calc
      _ = J*H := by rw [jz,←zbase]
      _ = I*(mumford B*mumford (conjugate B)) := by
        change (mumford A*mumford (conjugate B))*mumford B=_
        ac_rfl
      _ = _ := by rw [mumford_mul_conjugate B.valid,mul_comm]
  have pp : Ideal.span ({z.re}:Set R)=Ideal.span {B.u} := by
    have E := congrArg ordinates main
    simpa only [ordinates_scalar,I,H,ordinates_mumford,Ideal.mul_top] using E
  have ppa : principal (base z.re)=principal (base B.u) := by
    simpa only [Ideal.map_span,Set.image_singleton] using congrArg (Ideal.map base) pp
  rw [ppa] at main
  exact ((Ideal.span_singleton_mul_right_inj (base_ne_zero B.monic.ne_zero)).mp main).symm

private theorem ordinate_congruence {A : Chart} (valid : A.u∣curve-A.v^2)
    {w : Affine} (hw : w∈mumford A) : A.u∣w.re+A.v*w.im := by
  obtain ⟨s,t,e⟩ := Ideal.mem_span_pair.mp hw
  have E := congrArg (fun z : Affine => z.re+A.v*z.im) e
  have eq : w.re+A.v*w.im = A.u*(s.re+A.v*s.im)+(curve-A.v^2)*t.im := by
    rw [←E]
    simp [base,ordinate,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
    ring
  rw [eq]
  exact dvd_add (dvd_mul_right _ _) (valid.mul_right _)

private theorem eq_of_same_ideal {A B : Chart} (sa : Reduced A) (sb : Reduced B)
    (e : mumford A=mumford B) : A=B := by
  have baseB : base B.u∈mumford A := e.symm ▸ Ideal.subset_span (by simp)
  have baseA : base A.u∈mumford B := e ▸ Ideal.subset_span (by simp)
  have du : A.u∣B.u := by simpa [base] using ordinate_congruence A.valid baseB
  have eu : B.u∣A.u := by simpa [base] using ordinate_congruence B.valid baseA
  have ueq : A.u=B.u := eq_of_monic_of_associated A.monic B.monic (dvd_dvd_iff_associated.mp ⟨du,eu⟩)
  have hw : Y-base B.v∈mumford A := e.symm ▸ Ideal.subset_span (by simp)
  have vdiv : A.u∣A.v-B.v := by
    simpa [base,Y,ordinate,sub_eq_add_neg,add_comm] using ordinate_congruence A.valid hw
  have veq : A.v=B.v := by
    have E := modByMonic_eq_of_dvd_sub A.monic vdiv
    have hB := (modByMonic_eq_self_iff B.monic).mpr sb.2
    rw [(modByMonic_eq_self_iff A.monic).mpr sa.2,ueq,hB] at E
    exact E
  cases A
  cases B
  simp_all

def reduceOrdinate (A : Chart) : Chart :=
  ⟨A.u,A.v %ₘ A.u,A.monic,by
    have H := dvd_modByMonic_sub A.v A.u
    have E : curve-(A.v %ₘ A.u)^2=curve-A.v^2-(A.v %ₘ A.u-A.v)*(A.v %ₘ A.u+A.v) := by
      ring
    rw [E]
    exact dvd_sub A.valid (H.mul_right _)⟩

theorem reduceOrdinate_class (A : Chart) :
    chartClass (reduceOrdinate A)=chartClass A := by
  have H := mumford_congr (A:=A) (dvd_modByMonic_sub A.v A.u)
  have E : chartIdeal (reduceOrdinate A)=chartIdeal A := Units.ext (by
    rw [chart_value,chart_value]
    exact congrArg (fun I : Ideal Affine => (I:FractionalIdeal Affine⁰ FunctionField)) H.symm)
  simp only [chartClass,E]

theorem reduced_unique {A B : Chart} (a : Reduced A) (b : Reduced B)
    (e : chartClass A=chartClass B) : A=B :=
  eq_of_same_ideal a b (same_ideal_of_reduced_class a.1 b.1 e)

theorem exists_reduced (G : DivisorClass) : ∃ A : Chart, Reduced A ∧ chartClass A=G := by
  obtain ⟨A,eq,le⟩ := exists_small_chart G
  exact ⟨reduceOrdinate A,⟨le,degree_modByMonic_lt _ A.monic⟩,(reduceOrdinate_class A).trans eq⟩

def reducedChart (G : DivisorClass) : Chart := (exists_reduced G).choose

theorem reduced_spec (G : DivisorClass) :
    Reduced (reducedChart G) ∧ chartClass (reducedChart G)=G := (exists_reduced G).choose_spec

theorem reduced_of_chart {A : Chart} (h : Reduced A) : reducedChart (chartClass A)=A :=
  reduced_unique (reduced_spec _).1 h (reduced_spec _).2

#print axioms reduced_of_chart
end
end MagicSquares.Witness.EdgeSieve.Edge01MordellWeil
