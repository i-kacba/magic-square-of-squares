import MagicSquareResearch.MixedCantorGeneralComposition

/-! A Cantor sum uses at most one reduction on the mixed genus-two curve. -/
namespace MagicSquareCenter.MixedCantorGeneral

open Polynomial MixedCantorLog MixedCantorGeometry
open MixedKummerAddition (commonFactor composed composition_factorization composed_monic CantorOutput)
open scoped nonZeroDivisors

noncomputable section

def neutral : Chart := ⟨1,0⟩

/-- The neutral chart is kept alongside the positive-degree reduced charts. -/
abbrev Reduced (A : Chart) : Prop := Valid A ∨ A=neutral

private theorem neutral_not_valid : ¬ Valid neutral := by simp [Valid,neutral]

private theorem mumford_neutral : mumford neutral=⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  apply Ideal.subset_span
  simp [neutral]

private theorem reduced_facts {A : Chart} (h : Reduced A) :
    A.u.Monic ∧ A.u.natDegree≤2 ∧ A.u∣curve-A.v^2 := by
  rcases h with h|rfl
  · exact ⟨h.1,h.2.2.1,h.2.2.2.2⟩
  · simp [neutral]

private abbrev K := FractionRing Affine
private abbrev FI := FractionalIdeal Affine⁰ K

private theorem mumford_invertible (A : Chart) (h : Reduced A) :
    IsUnit (↑(mumford A):FI) := by
  apply isUnit_of_mul_isUnit_left (y := (↑(mumford (conjugate A)):FI))
  rw [←FractionalIdeal.coeIdeal_mul,mumford_mul_conjugate (reduced_facts h).2.2]
  let z := base A.u
  let zK : Kˣ := Units.mk0 (algebraMap Affine K z)
    (fun e => base_ne_zero (reduced_facts h).1.ne_zero
      (IsFractionRing.injective Affine K (e.trans (map_zero _).symm)))
  refine ⟨toPrincipalIdeal Affine K zK, ?_⟩
  rw [coe_toPrincipalIdeal]
  exact (FractionalIdeal.coeIdeal_span_singleton z).symm

private def chartUnit (A : Chart) (h : Reduced A) : FIˣ :=
  (mumford_invertible A h).unit

private theorem chartUnit_val (A : Chart) (h : Reduced A) :
    (chartUnit A h:FI)=(↑(mumford A):FI) := (mumford_invertible A h).unit_spec

private theorem classOf_mk {A : Chart} (h : Reduced A) :
    classOf A=Additive.ofMul (ClassGroup.mk K (chartUnit A h)) := by
  classical
  rcases h with valid|rfl
  · unfold classOf
    rw [dif_pos valid] <;> rfl
  · have E : chartUnit neutral (Or.inr rfl)=1 := by
      apply Units.ext
      calc
        (chartUnit neutral (Or.inr rfl):FI) = (↑(mumford neutral):FI) :=
          chartUnit_val neutral (Or.inr rfl)
        _ = (1:FIˣ).val := by rw [mumford_neutral,FractionalIdeal.coeIdeal_top] <;> rfl
    unfold classOf
    rw [dif_neg neutral_not_valid,E,map_one] <;> rfl

private theorem class_of_scaled_product {A B O : Chart} {d : ℚ[X]}
    (hA : Reduced A) (hB : Reduced B) (hO : Reduced O) (dn : d≠0)
    (prod : mumford A*mumford B=principal (base d)*mumford O) :
    classOf O=classOf A+classOf B := by
  rw [classOf_mk hO,classOf_mk hA,classOf_mk hB]
  change ClassGroup.mk K (chartUnit O hO)=ClassGroup.mk K (chartUnit A hA)*ClassGroup.mk K (chartUnit B hB)
  rw [←map_mul]
  have E : ((chartUnit A hA*chartUnit B hB:FIˣ):FI)=(↑(mumford A*mumford B):FI) := by
    rw [Units.val_mul,chartUnit_val,chartUnit_val,FractionalIdeal.coeIdeal_mul]
  apply (ClassGroup.mk_eq_mk_of_coe_ideal (chartUnit_val O hO) E).mpr
  refine ⟨base d,1,base_ne_zero dn,one_ne_zero,?_⟩
  rw [←prod, Ideal.span_singleton_one, Ideal.top_mul]

private theorem class_of_scaled_reduction {A B O : Chart} {d W : ℚ[X]}
    (hA : Reduced A) (hB : Reduced B) (hO : Valid O) (dn : d≠0)
    (prod : mumford A*mumford B*mumford (conjugate O)=principal (base d*(Y-base W))) :
    classOf O=classOf A+classOf B := by
  have HC : Reduced (conjugate O) := Or.inl (conjugate_valid hO)
  have H : classOf A+classOf B+classOf (conjugate O)=0 := by
    rw [classOf_mk hA,classOf_mk hB,classOf_mk HC]
    change ClassGroup.mk K (chartUnit A hA)*ClassGroup.mk K (chartUnit B hB)*
      ClassGroup.mk K (chartUnit (conjugate O) HC)=1
    rw [←map_mul,←map_mul]
    have E : (((chartUnit A hA*chartUnit B hB)*chartUnit (conjugate O) HC:FIˣ):FI)=
        (↑(mumford A*mumford B*mumford (conjugate O)):FI) := by
      rw [Units.val_mul,Units.val_mul,chartUnit_val,chartUnit_val,chartUnit_val,
        ←FractionalIdeal.coeIdeal_mul,←FractionalIdeal.coeIdeal_mul]
    exact (ClassGroup.mk_eq_one_of_coe_ideal E).mpr
      ⟨_,mul_ne_zero (base_ne_zero dn) (Y_sub_ne_zero W),prod⟩
  exact add_right_cancel ((classOf_add_conjugate hO).trans H.symm)

private theorem curve_eq : curve=MixedKummerReal.curve ℚ := by
  apply Polynomial.funext
  intro x
  simp only [MixedCantorLog.curve_eval,MixedKummerReal.curve,eval_mul,eval_X]
  congr 1
  exact (MixedQuarticOrder.poly_eval₂ (RingHom.id ℚ) x).symm

private theorem replace_ordinate_dvd {u v w : ℚ[X]}
    (D : u∣w-v) (G : u∣curve-v^2) : u∣curve-w^2 := by
  rw [show curve-w^2=(curve-v^2)-(w-v)*(w+v) by ring]
  exact dvd_sub G (D.mul_right _)

private theorem reduce_large {u W : ℚ[X]} (M : u.Monic)
    (low : 3≤u.natDegree) (high : u.natDegree≤4)
    (Wdeg : W.natDegree<u.natDegree) (D : u∣curve-W^2) :
    ∃ (O : Chart) (c : ℚ), Valid O ∧ c≠0 ∧
      curve-W^2=C c*u*O.u ∧ O.u∣W+O.v := by
  let F := curve-W^2
  obtain ⟨Q,eq⟩ := D
  have bounds : 5≤F.natDegree ∧ F.natDegree≤u.natDegree+2 := by
    obtain ⟨five,six⟩ := MixedChabautyAbel.divisor_degree_and_leading curve W
      (curve_eq.symm ▸ MixedKummerAddition.curve_monic) MixedCantorGeometry.curve_degree (by omega)
    by_cases h : W.coeff 3=0
    · change 5≤(curve-W^2).natDegree ∧ _
      rw [(five h).1]
      exact ⟨le_rfl,by omega⟩
    · have h3 := le_natDegree_of_ne_zero h
      change 5≤(curve-W^2).natDegree ∧ _
      rw [(six h).1]
      exact ⟨by decide,by omega⟩
  have qn : Q≠0 := by
    intro H
    rw [show F=u*Q from eq,H,mul_zero,natDegree_zero] at bounds
    omega
  let c := Q.leadingCoeff
  let v := Q*C c⁻¹
  have cn : c≠0 := leadingCoeff_ne_zero.mpr qn
  have VM : v.Monic := monic_mul_leadingCoeff_inv qn
  have H : curve-W^2=C c*u*v := by
    rw [eq]
    dsimp only [v]
    rw [show C c*u*(Q*C c⁻¹)=u*Q*(C c*C c⁻¹) by ring,←map_mul,mul_inv_cancel₀ cn,map_one,mul_one]
  have ds : F.natDegree=u.natDegree+v.natDegree := by
    change (curve-W^2).natDegree=_
    rw [H,natDegree_mul (mul_ne_zero (C_ne_zero.mpr cn) M.ne_zero) VM.ne_zero,natDegree_C_mul cn]
  have Vpos : 0<v.natDegree := by omega
  have V2 : v.natDegree≤2 := by omega
  let z := (-W)%ₘ v
  have zn : v≠1 := by intro e; rw [e,natDegree_one] at Vpos; omega
  have zd : z.natDegree<v.natDegree := natDegree_modByMonic_lt _ VM zn
  have zcong : v∣z-(-W) := dvd_modByMonic_sub _ _
  have Vd : v∣curve-(-W)^2 := by
    rw [neg_sq,H]
    exact dvd_mul_left _ _
  refine ⟨⟨v,z⟩,c,⟨VM,Vpos,V2,zd,replace_ordinate_dvd zcong Vd⟩,cn,H,?_⟩
  simpa only [sub_neg_eq_add,add_comm] using zcong

/-- The reduced chart of the sum in the actual affine ideal class group.
The same chart supplies the arithmetic certificate for the Kummer map. -/
theorem exists_reduced_sum {A B : Chart} (hA : Reduced A) (hB : Reduced B) :
    ∃ O : Chart, Reduced O ∧ classOf O=classOf A+classOf B ∧
      CantorOutput A.u A.v B.u B.v O.u := by
  obtain ⟨AM,A2,AV⟩ := reduced_facts hA
  obtain ⟨BM,B2,BV⟩ := reduced_facts hB
  let d := commonFactor A.u A.v B.u B.v
  let u := composed A.u A.v B.u B.v
  have F : A.u*B.u=d^2*u := composition_factorization AM.ne_zero
  have dn : d≠0 := by
    intro H
    exact mul_ne_zero AM.ne_zero BM.ne_zero (by simpa only [H,zero_pow (by decide : 2≠0),zero_mul] using F)
  have M : u.Monic := composed_monic AM BM
  have high : u.natDegree≤4 := by
    have H := congrArg natDegree F
    rw [natDegree_mul AM.ne_zero BM.ne_zero,natDegree_mul (pow_ne_zero 2 dn) M.ne_zero] at H
    omega
  obtain ⟨w,D,I⟩ := exists_composition AM.ne_zero AV BV
  change u∣curve-w^2 at D
  change mumford A*mumford B=principal (base d)*mumford ⟨u,w⟩ at I
  let W := w%ₘ u
  have WC : u∣W-w := dvd_modByMonic_sub _ _
  have WD : u∣curve-W^2 := replace_ordinate_dvd WC D
  have IE : mumford ⟨u,w⟩=mumford ⟨u,W⟩ := mumford_congr (A:=⟨u,w⟩) WC
  rw [IE] at I
  by_cases small : u.natDegree≤2
  · have H : Reduced ⟨u,W⟩ := by
      by_cases one : u=1
      · exact Or.inr (by simp [neutral,W,one])
      · have positive : 0<u.natDegree :=
          Nat.pos_of_ne_zero (fun e => one (M.natDegree_eq_zero.mp e))
        exact Or.inl ⟨M,positive,small,natDegree_modByMonic_lt _ M one,WD⟩
    exact ⟨_,H,class_of_scaled_product hA hB H dn I,Or.inl rfl⟩
  · have Wdeg : W.natDegree<u.natDegree :=
      natDegree_modByMonic_lt _ M (fun e => small (by simp [e]))
    obtain ⟨O,c,VO,cn,G,OD⟩ := reduce_large M (by omega) high Wdeg WD
    have GO : mumford ⟨u,W⟩*mumford (conjugate O)=principal (Y-base W) := by
      have OD' : (conjugate O).u∣W-(conjugate O).v := by
        simpa only [conjugate,sub_neg_eq_add] using OD
      rw [mumford_congr OD']
      have E := interpolation_ideal (v:=(1:ℚ[X])) cn
        (show curve-W^2=C c*(u*1)*O.u by simpa only [mul_one] using G)
      have top : pair (base 1) (Y-base W)=1 := by
        rw [map_one,Ideal.one_eq_top]
        exact (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span (by simp))
      rw [top,mul_one] at E
      exact E
    have IP : mumford A*mumford B*mumford (conjugate O)=principal (base d*(Y-base W)) := by
      rw [I,mul_assoc,GO,Ideal.span_singleton_mul_span_singleton]
    refine ⟨O,Or.inl VO,class_of_scaled_reduction hA hB VO dn IP,Or.inr ⟨W,c,cn,by omega,?_⟩⟩
    rw [←curve_eq]
    exact G

#print axioms exists_reduced_sum

end
end MagicSquareCenter.MixedCantorGeneral
