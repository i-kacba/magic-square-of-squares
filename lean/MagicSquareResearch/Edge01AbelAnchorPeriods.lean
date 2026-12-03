import MagicSquareResearch.Edge01AbelLocal
import MagicSquareResearch.Edge01AbelAnchorChart
import MagicSquareResearch.Edge01SquareDiskAnchor

/-! Regular branch forms and actual periods of the translated anchor charts. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel

open Edge01SquareDisk Polynomial
open scoped PowerSeries
noncomputable section

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local notation "O" => ℤ_[43]
local notation "K" => ℚ_[43]
local notation "T" => (PowerSeries.X : Series)

structure BranchChart where
  x : Series
  A : Series
  B : Series
  center : x.constantCoeff=0
  equation : Polynomial.aeval x (curvePolynomial O)=T^2
  first_form : A*Polynomial.aeval x (curvePolynomial O).derivative=1
  second_form : B=x*A
  first_residue : reduce43 A.constantCoeff=1/5040
  second_residue : reduce43 B.constantCoeff=0

theorem branch_chart : Nonempty BranchChart := by
  let f := curvePolynomial O
  let g : Series := f
  have f0 : f.coeff 0=0 := by rw [coeff_zero_eq_eval_zero,eval_curvePolynomial]; simp
  have f1 : f.coeff 1=5040 := by
    have H : f=(3*(21-20*(X:O[X])^2)*(80-77*(X:O[X])^2))*X := by
      unfold f curvePolynomial
      ring
    rw [H]
    change ((3*(21-20*(X:O[X])^2)*(80-77*(X:O[X])^2))*X).coeff (0+1)=5040
    rw [coeff_mul_X,coeff_zero_eq_eval_zero]
    norm_num
  have g0 : g.constantCoeff=0 := by
    rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply]
    change PowerSeries.coeff 0 (f:Series)=0
    exact (Polynomial.coeff_coe f 0).trans f0
  have g1 : IsUnit (g.coeff 1) := by
    change IsUnit (PowerSeries.coeff 1 (f:Series))
    rw [Polynomial.coeff_coe,f1]
    apply unit_of_residue
    rw [map_ofNat]
    decide +kernel
  let H := g.substInvOfIsUnit g1
  let x : Series := H.subst (T^2)
  have x0 : x.constantCoeff=0 := by
    have q0 : (T^2).constantCoeff=0 := by simp
    exact PowerSeries.constantCoeff_subst_eq_zero q0 _ (by simp [H])
  have Xe : aeval x f=T^2 := by
    rw [←PowerSeries.subst_coe (.of_constantCoeff_zero x0)]
    change g.subst (H.subst (T^2))=T^2
    rw [←PowerSeries.subst_comp_subst_apply
      (PowerSeries.HasSubst.substInvOfIsUnit _ _)
      (PowerSeries.HasSubst.X_pow (by decide : 2≠0)),
      g.subst_substInvOfIsUnit_right g0 g1,PowerSeries.subst_X
        (PowerSeries.HasSubst.X_pow (by decide : 2≠0))]
  let D := aeval x f.derivative
  have D0 : D.constantCoeff=5040 := by
    let c : Series →ₐ[O] O := { PowerSeries.constantCoeff with
      commutes' := fun a => PowerSeries.constantCoeff_C a }
    have E := (Polynomial.aeval_algHom_apply c x f.derivative).symm
    change D.constantCoeff=f.derivative.eval x.constantCoeff at E
    rw [x0,←coeff_zero_eq_eval_zero,coeff_derivative] at E
    simpa only [zero_add,Nat.cast_zero,Nat.cast_one,one_mul,mul_one,f1] using E
  have tUnit : IsUnit D.constantCoeff := by
    change IsUnit (PowerSeries.constantCoeff D)
    rw [D0]
    apply unit_of_residue
    rw [map_ofNat]
    decide +kernel
  let A := PowerSeries.invOfUnit D tUnit.unit
  have DA : A*D=1 := PowerSeries.invOfUnit_mul _ _ tUnit.unit_spec.symm
  let B := x*A
  have hA := congrArg (reduce43.comp PowerSeries.constantCoeff) DA
  simp only [map_mul,map_one,RingHom.comp_apply,D0,map_ofNat] at hA
  refine ⟨⟨x,A,B,x0,Xe,DA,rfl,(eq_div_iff (by decide : (5040:ZMod 43)≠0)).mpr hA,?_⟩⟩
  simp [B,x0]

def formCoefficients (F : Series) (i : ℕ) : O := PowerSeries.coeff i F

/-- The constants (36,14) come from the periods of the four specified local
forms along the two endpoints of the lifted Mumford chart. -/
theorem normalized_anchor_of_chart (P : OrdinaryChart) (W : BranchChart)
    {a b c d : O} (ha : residue1849 a=0) (hb : residue1849 b=85)
    (hc : residue1849 c=1118) (hd : residue1849 d=1551)
    (valid : X^2+C b*X+C a ∣ curvePolynomial O-(C d*X+C c)^2) :
    ∃ (x y z w L₀ L₁ : O),
      y=d*x+c ∧ w=d*z+c ∧
      y^2=(curvePolynomial O).eval x ∧ w^2=(curvePolynomial O).eval z ∧
      residue1849 x=1764 ∧ residue1849 y=562 ∧
      residue1849 z=0 ∧ residue1849 w=1118 ∧
      reduce43 L₀=36 ∧ reduce43 L₁=14 ∧
      (L₀:K)=(primitive (formCoefficients P.A) ((x-1:O):K)+
        primitive (formCoefficients W.A) (w:K))/43 ∧
      (L₁:K)=(primitive (formCoefficients P.B) ((x-1:O):K)+
        primitive (formCoefficients W.B) (w:K))/43 ∧
      x^2+b*x+a=0 ∧ z^2+b*z+a=0 := by
  obtain ⟨x,y,z,w,α,β,hx,hz,yq,wq,x49,y49,z49,w49,e₀,e₁,r₀,r₁,hxr,hzr⟩ :=
    translated_anchor_points ha hb hc hd valid
  obtain ⟨pA,pB⟩ := chart_first_residue P
  obtain ⟨L₀,L₁,l₀,l₁,h₀,h₁⟩ := anchor_period_residues (formCoefficients P.A)
    (formCoefficients P.B) (formCoefficients W.A) (formCoefficients W.B) α β r₀ r₁
    (by simpa only [formCoefficients,PowerSeries.coeff_zero_eq_constantCoeff_apply] using pA)
    (by simpa only [formCoefficients,PowerSeries.coeff_zero_eq_constantCoeff_apply] using pB)
    (by simpa only [formCoefficients,PowerSeries.coeff_zero_eq_constantCoeff_apply] using W.first_residue)
    (by simpa only [formCoefficients,PowerSeries.coeff_zero_eq_constantCoeff_apply] using W.second_residue)
  refine ⟨x,y,z,w,L₀,L₁,hx,hz,yq,wq,x49,y49,z49,w49,l₀,l₁,?_,?_,hxr,hzr⟩
  · simpa only [e₀,e₁,PadicInt.coe_mul,show ((43:O):K)=(43:K) from rfl] using h₀
  · simpa only [e₀,e₁,PadicInt.coe_mul,show ((43:O):K)=(43:K) from rfl] using h₁

#print axioms branch_chart
#print axioms normalized_anchor_of_chart

end
end MagicSquares.Witness.EdgeSieve.Edge01Abel

