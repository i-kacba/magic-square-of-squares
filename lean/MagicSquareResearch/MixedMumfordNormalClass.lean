import MagicSquareResearch.MixedCantorGeometry

/-! Classes of semireduced charts of arbitrary degree. -/
namespace MagicSquareCenter.MixedMumfordNormal

open Polynomial MixedCantorLog MixedCantorGeometry
open scoped nonZeroDivisors
noncomputable section

abbrev K := FractionRing Affine
abbrev FI := FractionalIdeal Affine⁰ K

/-- Monic abscissa, reduced ordinate and the Mumford divisibility condition.
WithBot degrees include the chart (1,0) for the identity. -/
def Semi (A : Chart) : Prop :=
  A.u.Monic ∧ A.v.degree<A.u.degree ∧ A.u∣curve-A.v^2

theorem semi_of_valid {A : Chart} (valid : Valid A) : Semi A := by
  refine ⟨valid.1,?_,valid.2.2.2.2⟩
  rw [degree_eq_natDegree valid.1.ne_zero]
  by_cases hv : A.v=0
  · simp [hv]
  · exact (natDegree_lt_iff_degree_lt hv).mp valid.2.2.2.1

theorem semi_natDegree {A : Chart} (semi : Semi A) (pos : 0<A.u.natDegree) :
    A.v.natDegree<A.u.natDegree := by
  by_cases hv : A.v=0
  · simpa only [hv,natDegree_zero] using pos
  · apply (natDegree_lt_iff_degree_lt hv).mpr
    simpa only [degree_eq_natDegree semi.1.ne_zero] using semi.2.1

theorem valid_of_semi {A : Chart} (semi : Semi A) (pos : 0<A.u.natDegree)
    (bound : A.u.natDegree≤2) : Valid A :=
  ⟨semi.1,pos,bound,semi_natDegree semi pos,semi.2.2⟩

theorem semi_degree_zero {A : Chart} (semi : Semi A) (h : A.u.natDegree=0) :
    A.u=1 ∧ A.v=0 := by
  have first := semi.1.natDegree_eq_zero.mp h
  have second := (modByMonic_eq_self_iff semi.1).mpr semi.2.1
  rw [first,modByMonic_one] at second
  exact ⟨first,second.symm⟩

def idealClass (I : Ideal Affine) (unit : IsUnit (I:FI)) : AffinePicard :=
  Additive.ofMul (ClassGroup.mk K unit.unit)

theorem idealClass_eq {I J : Ideal Affine} (hI : IsUnit (I:FI)) (hJ : IsUnit (J:FI)) :
    idealClass I hI=idealClass J hJ ↔
      ∃ x y : Affine, x≠0 ∧ y≠0 ∧ principal x*I=principal y*J :=
  ClassGroup.mk_eq_mk_of_coe_ideal hI.unit_spec hJ.unit_spec

theorem idealClass_eq_zero {I : Ideal Affine} (hI : IsUnit (I:FI)) :
    idealClass I hI=0 ↔ ∃ x : Affine, x≠0 ∧ I=principal x :=
  ClassGroup.mk_eq_one_of_coe_ideal hI.unit_spec

private theorem principal_isUnit {x : Affine} (hx : x≠0) : IsUnit (principal x:FI) := by
  let xK : Kˣ := Units.mk0 (algebraMap Affine K x) ((fun h => hx (IsFractionRing.to_map_eq_zero_iff.mp h)))
  refine ⟨toPrincipalIdeal Affine K xK,?_⟩
  rw [coe_toPrincipalIdeal]
  exact (FractionalIdeal.coeIdeal_span_singleton x).symm

theorem mumford_isUnit {A : Chart} (hm : A.u.Monic) (hd : A.u∣curve-A.v^2) :
    IsUnit (mumford A:FI) := by
  apply isUnit_of_mul_isUnit_left (y := ((mumford (conjugate A)):FI))
  rw [←FractionalIdeal.coeIdeal_mul,mumford_mul_conjugate hd]
  exact principal_isUnit (base_ne_zero hm.ne_zero)

def semiClass (A : Chart) (semi : Semi A) : AffinePicard :=
  idealClass (mumford A) (mumford_isUnit semi.1 semi.2.2)

theorem semiClass_of_valid {A : Chart} (semi : Semi A) (valid : Valid A) :
    semiClass A semi=classOf A := by
  classical
  unfold classOf
  rw [dif_pos valid]
  rfl

theorem mumford_of_u_eq_one {A : Chart} (h : A.u=1) : mumford A=principal 1 := by
  rw [mumford,h,map_one,Ideal.span_pair_eq_span_left_iff_dvd]
  exact one_dvd _

theorem semiClass_of_u_eq_one {A : Chart} (semi : Semi A) (h : A.u=1) :
    semiClass A semi=0 :=
  (idealClass_eq_zero _).mpr ⟨1,one_ne_zero,mumford_of_u_eq_one h⟩

theorem exists_integral_class (G : AffinePicard) :
    ∃ (I : Ideal Affine) (hI : IsUnit (I:FI)), idealClass I hI=G := by
  refine ClassGroup.induction K
    (P := fun G => ∃ (I : Ideal Affine) (hI : IsUnit (I:FI)), idealClass I hI=Additive.ofMul G)
    ?_ (Additive.toMul G)
  intro U
  let L : FI := U
  have unit : IsUnit (L.num:FI) := FractionalIdeal.isUnit_num.mpr U.isUnit
  refine ⟨L.num,unit,?_⟩
  change ClassGroup.mk K unit.unit=ClassGroup.mk K U
  symm
  apply ClassGroup.mk_eq_mk.mpr
  let d : Kˣ := Units.mk0 (algebraMap Affine K L.den)
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors L.den.prop)
  refine ⟨d,Units.ext ?_⟩
  rw [Units.val_mul, unit.unit_spec, coe_toPrincipalIdeal, mul_comm]
  exact FractionalIdeal.den_mul_self_eq_num' _ _ L

#print axioms semiClass_of_valid
#print axioms exists_integral_class

end
end MagicSquareCenter.MixedMumfordNormal

