import MagicSquareResearch.MixedMordellWeilCoordinates
import MagicSquareResearch.MixedCantorGeneral

/-! A rational arithmetic formula for the reduced chart of a sum.
The ordinate is identified using the existing product-ideal theorem. -/
namespace MagicSquareCenter.MixedMordellWeil

open Polynomial MixedCantorLog MixedCantorGeometry MixedMumfordNormal
open MixedKummerAddition (commonFactor composed composition_factorization composed_monic)
open scoped nonZeroDivisors
noncomputable section

def commonRaw (A B : Chart) : ℚ[X] :=
  EuclideanDomain.gcd (EuclideanDomain.gcd A.u B.u) (A.v+B.v)

theorem commonFactor_eq_normalize_raw (A B : Chart) :
    commonFactor A.u A.v B.u B.v=normalize (commonRaw A B) := by
  unfold commonFactor
  apply normalize_eq_normalize
  · have L := (gcd_dvd_left (gcd A.u B.u) (A.v+B.v)).trans (gcd_dvd_left A.u B.u)
    have R := (gcd_dvd_left (gcd A.u B.u) (A.v+B.v)).trans (gcd_dvd_right A.u B.u)
    exact EuclideanDomain.dvd_gcd (EuclideanDomain.dvd_gcd L R) (gcd_dvd_right _ _)
  · have L := (EuclideanDomain.gcd_dvd_left
      (EuclideanDomain.gcd A.u B.u) (A.v+B.v)).trans (EuclideanDomain.gcd_dvd_left A.u B.u)
    have R := (EuclideanDomain.gcd_dvd_left
      (EuclideanDomain.gcd A.u B.u) (A.v+B.v)).trans (EuclideanDomain.gcd_dvd_right A.u B.u)
    exact dvd_gcd (dvd_gcd L R) (EuclideanDomain.gcd_dvd_right _ _)

def sumOrdinate (A B : Chart) : ℚ[X] :=
  let c := EuclideanDomain.gcd A.u B.u
  let d := commonFactor A.u A.v B.u B.v
  let μ := C (commonRaw A B).leadingCoeff⁻¹
  let k := μ*EuclideanDomain.gcdA c (A.v+B.v)
  let e := k*EuclideanDomain.gcdA A.u B.u
  let f := k*EuclideanDomain.gcdB A.u B.u
  let h := μ*EuclideanDomain.gcdB c (A.v+B.v)
  e*(A.u/d)*B.v+f*(B.u/d)*A.v+h*((curve+A.v*B.v)/d)

def composedChart (A B : Chart) : Chart :=
  reduceOrdinate ⟨composed A.u A.v B.u B.v,sumOrdinate A B⟩

private theorem ordinate_mem {A : Chart} (valid : A.u∣curve-A.v^2)
    {z : Affine} (hz : z∈mumford A) : A.u∣z.re+A.v*z.im := by
  obtain ⟨s,t,e⟩ := Ideal.mem_span_pair.mp hz
  have E := congrArg (fun w : Affine => w.re+A.v*w.im) e
  have eq : z.re+A.v*z.im=A.u*(s.re+A.v*s.im)+(curve-A.v^2)*t.im := by
    rw [←E]
    simp [base,Y]
    ring
  rw [eq]
  exact dvd_add (dvd_mul_right _ _) (valid.mul_right _)

private theorem add_of_product {A B O : Chart} (sa : Semi A) (sb : Semi B) (so : Semi O)
    {d : ℚ[X]} (dn : d≠0)
    (H : mumford A*mumford B=principal (base d)*mumford O) :
    semiClass O so=semiClass A sa+semiClass B sb := by
  let a := (mumford_isUnit sa.1 sa.2.2).unit
  let b := (mumford_isUnit sb.1 sb.2.2).unit
  have ha : (a : FI)=(mumford A:FI) := (mumford_isUnit sa.1 sa.2.2).unit_spec
  have hb : (b : FI)=(mumford B:FI) := (mumford_isUnit sb.1 sb.2.2).unit_spec
  let o := (mumford_isUnit so.1 so.2.2).unit
  have ho : (o : FI)=(mumford O:FI) := (mumford_isUnit so.1 so.2.2).unit_spec
  have hab : ((a*b:FIˣ):FI)=(mumford A*mumford B:Ideal Affine) := by
    rw [Units.val_mul,ha,hb,FractionalIdeal.coeIdeal_mul]
  change ClassGroup.mk K o=ClassGroup.mk K a*ClassGroup.mk K b
  rw [←map_mul]
  exact (ClassGroup.mk_eq_mk_of_coe_ideal ho hab).mpr
    ⟨base d,1,base_ne_zero dn,one_ne_zero,by rw [←H,Ideal.span_singleton_one,Ideal.top_mul]⟩

set_option maxHeartbeats 650000 in
theorem composedChart_spec {A B : Chart} (sa : Semi A) (sb : Semi B)
    (da : A.u.natDegree≤2) (db : B.u.natDegree≤2) :
    ∃ so : Semi (composedChart A B), (composedChart A B).u.natDegree≤4 ∧
      semiClass (composedChart A B) so=semiClass A sa+semiClass B sb := by
  let c := EuclideanDomain.gcd A.u B.u
  let g := commonRaw A B
  let d := commonFactor A.u A.v B.u B.v
  let μ := C g.leadingCoeff⁻¹
  let k := μ*EuclideanDomain.gcdA c (A.v+B.v)
  let e := k*EuclideanDomain.gcdA A.u B.u
  let f := k*EuclideanDomain.gcdB A.u B.u
  let h := μ*EuclideanDomain.gcdB c (A.v+B.v)
  let W := sumOrdinate A B
  let u := composed A.u A.v B.u B.v
  have gd : g∣A.u := (EuclideanDomain.gcd_dvd_left _ _).trans (EuclideanDomain.gcd_dvd_left _ _)
  have gn : g≠0 := by intro z; exact sa.1.ne_zero (zero_dvd_iff.mp (z ▸ gd))
  have dg : d=normalize g := commonFactor_eq_normalize_raw A B
  have dn : d≠0 := by rw [dg]; exact fun z => gn (normalize_eq_zero.mp z)
  have dal : d∣A.u := dg.symm ▸ normalize_dvd_iff.mpr gd
  have dbr : d∣B.u := dg.symm ▸ normalize_dvd_iff.mpr
    ((EuclideanDomain.gcd_dvd_left _ _).trans (EuclideanDomain.gcd_dvd_right _ _))
  have dv : d∣A.v+B.v := dg.symm ▸ normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right _ _)
  have dN : d∣curve+A.v*B.v := by
    have H := dvd_add (dal.trans sa.2.2) (dv.mul_left A.v)
    convert H using 1
    ring
  have hd : d=e*A.u+f*B.u+h*(A.v+B.v) := by
    have cg := EuclideanDomain.gcd_eq_gcd_ab A.u B.u
    have gg := EuclideanDomain.gcd_eq_gcd_ab c (A.v+B.v)
    change c=_ at cg
    change g=_ at gg
    have eq : d=g*μ := by rw [dg,normalize_apply,coe_normUnit_of_ne_zero gn]
    dsimp only [e,f,h,k]
    linear_combination eq+μ*gg+μ*EuclideanDomain.gcdA c (A.v+B.v)*cg
  have hy : d*W=e*A.u*B.v+f*B.u*A.v+h*(curve+A.v*B.v) := by
    change d*(e*(A.u/d)*B.v+f*(B.u/d)*A.v+h*((curve+A.v*B.v)/d))=_
    rw [show d*(e*(A.u/d)*B.v+f*(B.u/d)*A.v+h*((curve+A.v*B.v)/d))=
        e*(d*(A.u/d))*B.v+f*(d*(B.u/d))*A.v+h*(d*((curve+A.v*B.v)/d)) by ring,
      EuclideanDomain.mul_div_cancel' dn dal,EuclideanDomain.mul_div_cancel' dn dbr,
      EuclideanDomain.mul_div_cancel' dn dN]
  have prodmem : base d*(Y-base W)∈mumford A*mumford B := by
    have cross : (Y-base A.v)*(Y-base B.v)=base (curve+A.v*B.v)-base (A.v+B.v)*Y := by
      simp only [map_add,map_mul]
      linear_combination Y_mul_Y
    have eq : base d*(Y-base W)=
        base e*(base A.u*(Y-base B.v))+base f*((Y-base A.v)*base B.u)-
        base h*((Y-base A.v)*(Y-base B.v)) := by
      rw [cross]
      have hd' := congrArg base hd
      have hy' := congrArg base hy
      simp only [map_add,map_mul] at hd' hy' ⊢
      linear_combination Y*hd'-hy'
    have U (C : Chart) : base C.u∈mumford C := Ideal.subset_span (by simp)
    have V (C : Chart) : Y-base C.v∈mumford C := Ideal.subset_span (by simp)
    rw [eq]
    let I := mumford A*mumford B
    exact I.sub_mem (I.add_mem (I.mul_mem_left _ (Ideal.mul_mem_mul (U A) (V B)))
      (I.mul_mem_left _ (Ideal.mul_mem_mul (V A) (U B))))
      (I.mul_mem_left _ (Ideal.mul_mem_mul (V A) (V B)))
  obtain ⟨w,wd,I⟩ := MixedCantorGeneral.exists_composition sa.1.ne_zero sa.2.2 sb.2.2
  change u∣curve-w^2 at wd
  change mumford A*mumford B=principal (base d)*mumford ⟨u,w⟩ at I
  rw [I] at prodmem
  obtain ⟨z,hz,ze⟩ := Ideal.mem_span_singleton_mul.mp prodmem
  have ze' : z=Y-base W := mul_left_cancel₀ (base_ne_zero dn) ze
  have C : u∣W-w := by
    rw [ze'] at hz
    have H := ordinate_mem (A := ⟨u,w⟩) wd hz
    change u∣(Y-base W).re+w*(Y-base W).im at H
    have E : -((Y-base W).re+w*(Y-base W).im)=W-w := by
      simp [base,Y]
      ring
    rw [←E]
    exact dvd_neg.mpr H
  have WW : u∣curve-W^2 := by
    rw [show curve-W^2=(curve-w^2)-(W-w)*(W+w) by ring]
    exact dvd_sub wd (C.mul_right _)
  have um : u.Monic := composed_monic sa.1 sb.1
  have so : Semi (composedChart A B) := reduceOrdinate_semi um WW
  have Ie : mumford A*mumford B=principal (base d)*mumford (composedChart A B) := by
    rw [I,mumford_congr (A:=⟨u,w⟩) C]
    rw [composedChart,reduceOrdinate_ideal]
    rfl
  refine ⟨so,?_,add_of_product sa sb so dn Ie⟩
  have E := congrArg natDegree (composition_factorization (v₁:=A.v) (u₂:=B.u)
    (v₂:=B.v) sa.1.ne_zero)
  change (A.u*B.u).natDegree=(d^2*u).natDegree at E
  rw [sa.1.natDegree_mul sb.1,natDegree_mul (pow_ne_zero _ dn) um.ne_zero] at E
  change u.natDegree≤4
  omega

def reducedOnce (A : Chart) : Chart :=
  if A.u.natDegree≤2 then A else
    let q := (curve-A.v^2)/A.u
    reduceOrdinate ⟨q*C q.leadingCoeff⁻¹,-A.v⟩

theorem reducedOnce_spec {A : Chart} (sa : Semi A) (d : A.u.natDegree≤4) :
    ∃ sb : Semi (reducedOnce A), (reducedOnce A).u.natDegree≤2 ∧
      semiClass (reducedOnce A) sb=semiClass A sa := by
  by_cases small : A.u.natDegree≤2
  · rw [reducedOnce,if_pos small]
    exact ⟨sa,small,rfl⟩
  let q := (curve-A.v^2)/A.u
  let b := q*C q.leadingCoeff⁻¹
  let B := reduceOrdinate ⟨b,-A.v⟩
  have eq : curve-A.v^2=A.u*q :=
    (EuclideanDomain.mul_div_cancel' sa.1.ne_zero sa.2.2).symm
  have nz : curve-A.v^2≠0 := by
    intro z
    have E := congrArg natDegree (sub_eq_zero.mp z)
    rw [curve_degree,natDegree_pow] at E
    omega
  have qn : q≠0 := fun z => nz (by rw [eq,z,mul_zero])
  have lc : q.leadingCoeff≠0 := leadingCoeff_ne_zero.mpr qn
  have bm : b.Monic := monic_mul_leadingCoeff_inv qn
  have bd : b∣curve-(-A.v)^2 := by
    refine ⟨A.u*C q.leadingCoeff,?_⟩
    rw [neg_sq,eq,show b*(A.u*C q.leadingCoeff)=
      A.u*q*(C q.leadingCoeff⁻¹*C q.leadingCoeff) by dsimp [b]; ring,
      ←map_mul,inv_mul_cancel₀ lc,map_one,mul_one]
  have sb : Semi B := reduceOrdinate_semi bm bd
  have f : curve-A.v^2=C q.leadingCoeff*(A.u*b)*1 := by
    rw [eq,show C q.leadingCoeff*(A.u*b)*1=
      A.u*q*(C q.leadingCoeff⁻¹*C q.leadingCoeff) by dsimp [b]; ring,
      ←map_mul,inv_mul_cancel₀ lc,map_one,mul_one]
  have E : mumford A*mumford (conjugate B)=principal (Y-base A.v) := by
    have H := interpolation_ideal (u:=A.u) (v:=b) (z:=1) lc f
    have top : pair (base 1) (Y-base A.v)=⊤ := by
      apply (Ideal.eq_top_iff_one _).mpr
      rw [map_one]
      exact Ideal.subset_span (by simp)
    rw [top,Ideal.mul_top] at H
    have D : (conjugate B).u∣A.v-(conjugate B).v := by
      simpa only [conjugate,B,reduceOrdinate,sub_neg_eq_add,add_comm] using dvd_modByMonic_sub (-A.v) b
    rw [mumford_congr D]
    exact H
  have classes : semiClass B sb=semiClass A sa := by
    symm
    apply (idealClass_eq (mumford_isUnit sa.1 sa.2.2) (mumford_isUnit sb.1 sb.2.2)).mpr
    refine ⟨base B.u,Y-base A.v,base_ne_zero sb.1.ne_zero,Y_sub_ne_zero _,?_⟩
    rw [←mumford_mul_conjugate sb.2.2,←E]
    ac_rfl
  have degree := natDegree_sub_le curve (A.v^2)
  rw [eq,natDegree_mul sa.1.ne_zero qn,curve_degree,natDegree_pow] at degree
  have vdeg := semi_natDegree sa (by omega)
  have bound : B.u.natDegree≤2 := by
    change (q*C q.leadingCoeff⁻¹).natDegree≤2
    rw [natDegree_mul_C (inv_ne_zero lc)]
    omega
  simpa only [reducedOnce,if_neg small] using Exists.intro sb (And.intro bound classes)

theorem reduced_sum_formula (x y : AffinePicard) :
    reducedChart (x+y)=reducedOnce (composedChart (reducedChart x) (reducedChart y)) := by
  obtain ⟨dx,sx,hx⟩ := reducedChart_spec x
  obtain ⟨dy,sy,hy⟩ := reducedChart_spec y
  obtain ⟨sc,dc,hc⟩ := composedChart_spec sx sy dx dy
  obtain ⟨s,ds,eq⟩ := reducedOnce_spec sc dc
  exact (exists_unique_reduced (x+y)).unique (reducedChart_spec (x+y))
    ⟨ds,s,by rw [eq,hc,hx,hy]⟩

#print axioms reduced_sum_formula

end
end MagicSquareCenter.MixedMordellWeil

