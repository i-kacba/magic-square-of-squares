import MagicSquareResearch.MixedMumfordNormal
import MagicSquareResearch.MixedCantorGeometryCoordinate

/-! Uniqueness of the reduced Mumford chart in a given affine class. -/
namespace MagicSquareCenter.MixedMumfordNormal

open Polynomial MixedCantorLog MixedCantorGeometry
noncomputable section

private theorem ordinates_mumford (A : Chart) : ordinates (mumford A)=⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  refine mem_ordinates.mpr ⟨Y-base A.v,Ideal.subset_span (by simp),?_⟩
  simp [Y,base]

private theorem ordinates_scalar (q : R) (I : Ideal Affine) :
    ordinates (principal (base q)*I)=Ideal.span {q}*ordinates I := by
  ext r
  rw [mem_ordinates,Ideal.mem_span_singleton_mul]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨z,hz,rfl⟩ := Ideal.mem_span_singleton_mul.mp hx
    exact ⟨z.im,mem_ordinates.mpr ⟨z,hz,rfl⟩,by simp [base]⟩
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨z,hz,rfl⟩ := mem_ordinates.mp hs
    exact ⟨base q*z,Ideal.mem_span_singleton_mul.mpr ⟨z,hz,rfl⟩,by simp [base]⟩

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
    have H := curve_degree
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

private theorem same_ideal_of_reduced_class {A B : Chart}
    (sa : Semi A) (sb : Semi B) (ha : A.u.natDegree≤2) (hb : B.u.natDegree≤2)
    (e : semiClass A sa=semiClass B sb) : mumford A=mumford B := by
  obtain ⟨x,y,hx,_,eq⟩ := (idealClass_eq (mumford_isUnit sa.1 sa.2.2)
    (mumford_isUnit sb.1 sb.2.2)).mp e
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
        rw [mumford_mul_conjugate sb.2.2,Ideal.span_singleton_mul_span_singleton]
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
        rw [mumford_mul_conjugate sa.2.2,mumford_mul_conjugate sb.2.2,
          Ideal.span_singleton_mul_span_singleton,map_mul]
  have normDvd : z.norm∣A.u*B.u :=
    (Ideal.span_singleton_eq_span_singleton.mp
      (by simpa only [comap_principal] using congrArg (Ideal.comap base) normIdeal)).dvd
  have deg : z.norm.natDegree≤4 := by
    have D := natDegree_le_of_dvd normDvd (mul_ne_zero sa.1.ne_zero sb.1.ne_zero)
    rw [natDegree_mul sa.1.ne_zero sb.1.ne_zero] at D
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
      _ = _ := by rw [mumford_mul_conjugate sb.2.2,mul_comm]
  have pp : Ideal.span ({z.re}:Set R)=Ideal.span {B.u} := by
    have E := congrArg ordinates main
    simpa only [ordinates_scalar,I,H,ordinates_mumford,Ideal.mul_top] using E
  have ppa : principal (base z.re)=principal (base B.u) := by
    simpa only [Ideal.map_span,Set.image_singleton] using congrArg (Ideal.map base) pp
  rw [ppa] at main
  exact ((Ideal.span_singleton_mul_right_inj (base_ne_zero sb.1.ne_zero)).mp main).symm

private theorem ordinate_congruence {A : Chart} (valid : A.u∣curve-A.v^2)
    {w : Affine} (hw : w∈mumford A) : A.u∣w.re+A.v*w.im := by
  obtain ⟨s,t,e⟩ := Ideal.mem_span_pair.mp hw
  have E := congrArg (fun z : Affine => z.re+A.v*z.im) e
  have eq : w.re+A.v*w.im = A.u*(s.re+A.v*s.im)+(curve-A.v^2)*t.im := by
    rw [←E]
    simp [base,Y]
    ring
  rw [eq]
  exact dvd_add (dvd_mul_right _ _) (valid.mul_right _)

private theorem eq_of_same_ideal {A B : Chart} (sa : Semi A) (sb : Semi B)
    (e : mumford A=mumford B) : A=B := by
  have baseB : base B.u∈mumford A := e.symm ▸ Ideal.subset_span (by simp)
  have baseA : base A.u∈mumford B := e ▸ Ideal.subset_span (by simp)
  have du : A.u∣B.u := by simpa [base] using ordinate_congruence sa.2.2 baseB
  have eu : B.u∣A.u := by simpa [base] using ordinate_congruence sb.2.2 baseA
  have ueq : A.u=B.u := eq_of_monic_of_associated sa.1 sb.1 (dvd_dvd_iff_associated.mp ⟨du,eu⟩)
  have hw : Y-base B.v∈mumford A := e.symm ▸ Ideal.subset_span (by simp)
  have vdiv : A.u∣A.v-B.v := by
    simpa [base,Y,sub_eq_add_neg,add_comm] using ordinate_congruence sa.2.2 hw
  have veq : A.v=B.v := by
    have E := modByMonic_eq_of_dvd_sub sa.1 vdiv
    have hB := (modByMonic_eq_self_iff sb.1).mpr sb.2.1
    rw [(modByMonic_eq_self_iff sa.1).mpr sa.2.1,ueq,hB] at E
    exact E
  cases A
  cases B
  simp_all

/-- Two semireduced charts of degree at most two with the same ideal class
have equal abscissa and ordinate polynomials, including the identity chart. -/
theorem reduced_unique {A B : Chart} (sa : Semi A) (sb : Semi B)
    (ha : A.u.natDegree≤2) (hb : B.u.natDegree≤2)
    (e : semiClass A sa=semiClass B sb) : A=B :=
  eq_of_same_ideal sa sb (same_ideal_of_reduced_class sa sb ha hb e)

theorem valid_class_injective {A B : Chart} (ha : Valid A) (hb : Valid B)
    (e : classOf A=classOf B) : A=B := by
  refine reduced_unique (semi_of_valid ha) (semi_of_valid hb) ha.2.2.1 hb.2.2.1 ?_
  rwa [semiClass_of_valid _ ha,semiClass_of_valid _ hb]

def emptyChart : Chart := ⟨1,0⟩

theorem emptyChart_semi : Semi emptyChart := by
  exact ⟨monic_one,by simp [emptyChart],one_dvd _⟩

theorem valid_class_ne_zero {A : Chart} (ha : Valid A) : classOf A≠0 := by
  intro e
  have eq : semiClass A (semi_of_valid ha)=semiClass emptyChart emptyChart_semi := by
    rwa [semiClass_of_valid _ ha,semiClass_of_u_eq_one emptyChart_semi rfl]
  have H := reduced_unique (semi_of_valid ha) emptyChart_semi ha.2.2.1 (by simp [emptyChart]) eq
  have pos := ha.2.1
  rw [H] at pos
  simp [emptyChart] at pos

/-- The reduced chart of each affine class exists and is unique. -/
theorem exists_unique_reduced (G : AffinePicard) :
    ∃! A : Chart, A.u.natDegree≤2 ∧ ∃ semi : Semi A, semiClass A semi=G := by
  have E : ∃ A : Chart, A.u.natDegree≤2 ∧ ∃ semi : Semi A, semiClass A semi=G := by
    rcases zero_or_valid_chart G with hz|⟨A,ha,e⟩
    · exact ⟨emptyChart,by simp [emptyChart],emptyChart_semi,
        (semiClass_of_u_eq_one emptyChart_semi rfl).trans hz.symm⟩
    · exact ⟨A,ha.2.2.1,semi_of_valid ha,(semiClass_of_valid _ ha).trans e⟩
  obtain ⟨A,ha,sa,e⟩ := E
  refine ⟨A,⟨ha,sa,e⟩,?_⟩
  rintro B ⟨hb,sb,f⟩
  exact reduced_unique sb sa hb ha (f.trans e.symm)

#print axioms exists_unique_reduced
#print axioms reduced_unique
#print axioms valid_class_injective
#print axioms valid_class_ne_zero

end
end MagicSquareCenter.MixedMumfordNormal

