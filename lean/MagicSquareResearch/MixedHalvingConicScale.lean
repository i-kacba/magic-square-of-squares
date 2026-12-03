import MagicSquareResearch.MixedHalvingConic
import MagicSquareResearch.MixedKummerHalving
import MagicSquareResearch.MixedHalvingTangent

/-! Scale selection in the quotient by the monic quadratic. -/
namespace MagicSquareCenter.MixedHalvingConic

open Polynomial
open MixedQuarticOrder (K theta)
open MixedKummerReal (curve)
open MixedKummerHalving (choose_quadratic_scale)
noncomputable section

theorem u_monic (b c : ℚ) : (u b c).Monic := by
  unfold u w
  monicity; decide

theorem u_degree (b c : ℚ) : (u b c).natDegree=2 := by
  unfold u w
  compute_degree!

abbrev Residue (c : ℚ) := QuadraticAlgebra ℚ c 0

def reduce (b c : ℚ) : ℚ[X] →+* Residue c :=
  eval₂RingHom (algebraMap ℚ _) (QuadraticAlgebra.omega-algebraMap ℚ _ b)

@[simp] theorem reduce_C (b c q : ℚ) : reduce b c (C q)=algebraMap ℚ _ q := by
  simp [reduce]

@[simp] theorem reduce_X (b c : ℚ) :
    reduce b c X=QuadraticAlgebra.omega-algebraMap ℚ _ b := by
  change (X : ℚ[X]).eval₂ (algebraMap ℚ (Residue c))
    (QuadraticAlgebra.omega-algebraMap ℚ (Residue c) b)=_
  rw [eval₂_X]

@[simp] theorem reduce_w (b c : ℚ) : reduce b c (w b)=QuadraticAlgebra.omega := by
  simp [w]

@[simp] theorem reduce_u (b c : ℚ) : reduce b c (u b c)=0 := by
  rw [u,map_sub,map_pow,reduce_w,reduce_C,pow_two]
  exact sub_eq_zero.mpr QuadraticAlgebra.omega_mul_omega_eq_mk

theorem reduce_eq_zero_iff (b c : ℚ) (P : ℚ[X]) : reduce b c P=0 ↔ u b c∣P := by
  constructor
  · intro Hp
    apply (modByMonic_eq_zero_iff_dvd (u_monic b c)).mp
    let T := P %ₘ u b c
    change T=0
    by_contra T0
    have d := degree_modByMonic_lt P (u_monic b c)
    change T.degree<(u b c).degree at d
    rw [degree_eq_natDegree T0,degree_eq_natDegree (u_monic b c).ne_zero,u_degree] at d
    have D : T.natDegree<2 := by exact_mod_cast d
    have form := eq_X_add_C_of_natDegree_le_one (p:=T) (by omega)
    have E : reduce b c T=0 := by
      have H := congrArg (reduce b c) (modByMonic_add_div P (u b c))
      simpa only [map_add,map_mul,reduce_u,zero_mul,add_zero,Hp] using H
    have H := congrArg (reduce b c) form
    rw [E,map_add,map_mul,reduce_C,reduce_X,reduce_C] at H
    have A := congrArg QuadraticAlgebra.im H
    have B := congrArg QuadraticAlgebra.re H
    simp at A B
    have A0 : T.coeff 1=0 := by linarith
    have B0 : T.coeff 0=0 := by simpa [A0] using B.symm
    exact T0 (by simpa [A0,B0] using form)
  · rintro ⟨T,E⟩
    rw [E,map_mul,reduce_u,zero_mul]

theorem curve_eq_cantor : curve ℚ=MixedCantorLog.curve := by
  apply Polynomial.funext
  intro x
  rw [MixedCantorLog.curve_eval]
  simp [curve,MixedQuarticOrder.poly,MixedPairHalf.D]

private theorem complementary_degree {b c : ℚ} {A B : ℚ[X]}
    (dA : A.natDegree≤3) (dB : B.natDegree≤2)
    (I : A^2-u b c*B^2=curve ℚ) : B.natDegree=2 := by
  by_contra hn
  have B1 : B.natDegree≤1 := by omega
  have B2 : (B^2).natDegree≤2 := natDegree_pow_le_of_le 2 B1
  have U : (u b c*B^2).natDegree≤4 := by
    have H := natDegree_mul_le (p:=u b c) (q:=B^2)
    rw [u_degree] at H
    omega
  have C : (curve ℚ).natDegree=5 := by rw [curve_eq_cantor,MixedCantorGeometry.curve_degree]
  by_cases a2 : A.natDegree≤2
  · have A2 : (A^2).natDegree≤4 := natDegree_pow_le_of_le 2 a2
    have H := natDegree_sub_le (A^2) (u b c*B^2)
    rw [I,C] at H
    omega
  · have d : A.natDegree=3 := by omega
    have A2 : (A^2).natDegree=6 := by rw [natDegree_pow,d]
    have H : (A^2-u b c*B^2).natDegree=(A^2).natDegree :=
      natDegree_sub_eq_left_of_natDegree_lt (by omega)
    rw [I,C,A2] at H
    omega

theorem scale_identity {b c k q : ℚ} {R S V : ℚ[X]} (qn : q≠0) (kq : k=q^2)
    (dR : R.natDegree≤3) (dS : S.natDegree≤2) (id : R^2-u b c*S^2=C k*curve ℚ)
    (val : reduce b c R=algebraMap ℚ (Residue c) q*reduce b c V) :
    ∃ (A B : ℚ[X]), A.natDegree≤3 ∧ B.natDegree=2 ∧
      curve ℚ-A^2= -(u b c*B^2) ∧ u b c∣A-V := by
  let A := C q⁻¹*R
  let B := C q⁻¹*S
  have E : (C q⁻¹)^2*C k=1 := by
    rw [kq,←C_pow,←C_mul,←mul_pow,inv_mul_cancel₀ qn,one_pow,C_1]
  have I : A^2-u b c*B^2=curve ℚ := by
    calc
      _ = (C q⁻¹)^2*(R^2-u b c*S^2) := by dsimp [A,B]; ring
      _ = _ := by rw [id,←mul_assoc,E,one_mul]
  have a3 : A.natDegree≤3 := le_trans (natDegree_C_mul_le _ _) dR
  have b2 : B.natDegree≤2 := le_trans (natDegree_C_mul_le _ _) dS
  refine ⟨A,B,a3,complementary_degree a3 b2 I,?_,?_⟩
  · linear_combination -I
  · apply (reduce_eq_zero_iff b c _).mp
    have E : algebraMap ℚ (Residue c) q⁻¹*algebraMap ℚ (Residue c) q=1 := by
      rw [←map_mul,inv_mul_cancel₀ qn,map_one]
    rw [map_sub,show A=C q⁻¹*R from rfl,map_mul,reduce_C,val,←mul_assoc,E,one_mul,sub_self]

private theorem shift_identity (b : ℚ) {c : ℚ} (cn : c≠0) (R S : ℚ[X]) :
    (C c⁻¹*(w b*R-u b c*S))^2-u b c*(C c⁻¹*(w b*S-R))^2=
      C c⁻¹*(R^2-u b c*S^2) := by
  have E : w b^2-u b c=C c := by simp [u]
  have Cc : (C c⁻¹)^2*C c=C c⁻¹ := by
    rw [pow_two,mul_assoc,←C_mul,inv_mul_cancel₀ cn,C_1,mul_one]
  calc
    _ = (C c⁻¹)^2*(w b^2-u b c)*(R^2-u b c*S^2) := by ring
    _ = _ := by rw [E,Cc]

private theorem shifted_degrees (b : ℚ) {c : ℚ} (cn : c≠0) (L : ℚ[X]) :
    (C c⁻¹*(w b*realPart b c L-u b c*imagPart b c L)).natDegree≤3 ∧
    (C c⁻¹*(w b*imagPart b c L-realPart b c L)).natDegree≤2 := by
  let W := w b
  let U := u b c
  have chart : W^2-U=C c := by simp [W,U,u]
  have Ec : C c⁻¹*C c=(1:ℚ[X]) := by rw [←C_mul,inv_mul_cancel₀ cn,C_1]
  have R : W*realPart b c L-U*imagPart b c L=
      C c*(W^2+U+C (L.coeff 4)*W+C (L.coeff 3))+
        C (L.coeff 2)*W+C (L.coeff 1)*C c⁻¹*(W^2+U)+
        C (L.coeff 0)*(C c⁻¹)^2*(W^3+C 3*W*U) := by
    change W*(W^3+C 3*W*U+C (L.coeff 4)*(W^2+U)+C (L.coeff 3)*W+C (L.coeff 2)+
      C (L.coeff 1)*C c⁻¹*W+C (L.coeff 0)*(C c⁻¹)^2*(W^2+U))-
      U*(C 3*W^2+U+C (L.coeff 4)*C 2*W+C (L.coeff 3)-
        C (L.coeff 1)*C c⁻¹-C (L.coeff 0)*(C c⁻¹)^2*C 2*W)=_
    simp only [map_ofNat]
    linear_combination (W^2+U+C (L.coeff 4)*W+C (L.coeff 3))*chart
  have S : W*imagPart b c L-realPart b c L=
      C c*(C 2*W+C (L.coeff 4))-C (L.coeff 2)-C 2*C (L.coeff 1)*C c⁻¹*W-
        C (L.coeff 0)*(C c⁻¹)^2*(C 3*W^2+U) := by
    change W*(C 3*W^2+U+C (L.coeff 4)*C 2*W+C (L.coeff 3)-
       C (L.coeff 1)*C c⁻¹-C (L.coeff 0)*(C c⁻¹)^2*C 2*W)-
      (W^3+C 3*W*U+C (L.coeff 4)*(W^2+U)+C (L.coeff 3)*W+C (L.coeff 2)+
        C (L.coeff 1)*C c⁻¹*W+C (L.coeff 0)*(C c⁻¹)^2*(W^2+U))=_
    simp only [map_ofNat]
    linear_combination (2*W+C (L.coeff 4))*chart
  change (C c⁻¹*(W*realPart b c L-U*imagPart b c L)).natDegree≤3 ∧
    (C c⁻¹*(W*imagPart b c L-realPart b c L)).natDegree≤2
  rw [R,S]
  simp only [mul_add,mul_sub,←mul_assoc,Ec,one_mul]
  constructor <;> dsimp only [W,U,u,w] <;> compute_degree!

/-- Unit case of the scale calculation. The norm is the norm of the
class of v in Q[w]/(w²-c), so this includes either split sign pattern. -/
theorem finish_unit {b c k : ℚ} {R S V : ℚ[X]} (cn : c≠0) (kn : k≠0)
    (vn : QuadraticAlgebra.norm (reduce b c V)≠0)
    (dR : R.natDegree≤3) (dS : S.natDegree≤2)
    (dR' : (C c⁻¹*(w b*R-u b c*S)).natDegree≤3)
    (dS' : (C c⁻¹*(w b*S-R)).natDegree≤2)
    (id : R^2-u b c*S^2=C k*curve ℚ) (fit : u b c∣curve ℚ-V^2) :
    ∃ (A B : ℚ[X]), A.natDegree≤3 ∧ B.natDegree=2 ∧
      curve ℚ-A^2= -(u b c*B^2) ∧ u b c∣A-V := by
  let RR := reduce b c R
  let VV := reduce b c V
  have G := (reduce_eq_zero_iff b c _).mpr fit
  have GG : reduce b c (curve ℚ)=VV^2 := by
    rw [map_sub,map_pow] at G
    exact sub_eq_zero.mp G
  have E : RR^2=(algebraMap ℚ (Residue c) k)*VV^2 := by
    simpa only [map_sub,map_mul,map_pow,reduce_u,zero_mul,sub_zero,reduce_C,GG,RR,VV] using
      congrArg (reduce b c) id
  have C0 : RR.re^2+c*RR.im^2=k*(VV.re^2+c*VV.im^2) := by
    have H := congrArg QuadraticAlgebra.re E
    simp only [pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] at H
    simpa [pow_two,mul_comm,mul_left_comm,mul_assoc] using H
  have C1 : 2*RR.re*RR.im=k*(2*VV.re*VV.im) := by
    have H := congrArg QuadraticAlgebra.im E
    simp [pow_two] at H
    linear_combination H
  have V0 : VV.re^2-c*VV.im^2≠0 := by
    simpa [VV,QuadraticAlgebra.norm_def,pow_two,mul_assoc] using vn
  obtain ⟨q,qn,A|A⟩ := choose_quadratic_scale kn V0 C0 C1
  · obtain ⟨kq,e0,e1⟩ := A
    apply scale_identity qn kq dR dS id
    apply QuadraticAlgebra.ext
    · simpa [RR,VV] using e0
    · simpa [RR,VV] using e1
  · obtain ⟨kq,e0,e1⟩ := A
    let R' := C c⁻¹*(w b*R-u b c*S)
    let S' := C c⁻¹*(w b*S-R)
    have N : R'^2-u b c*S'^2=C (q^2)*curve ℚ := by
      change (C c⁻¹*(w b*R-u b c*S))^2-u b c*(C c⁻¹*(w b*S-R))^2=_
      rw [shift_identity b cn,id,←mul_assoc,←C_mul,kq,←mul_assoc,inv_mul_cancel₀ cn,one_mul]
    apply scale_identity qn rfl dR' dS' N
    have F : reduce b c R'=algebraMap ℚ (Residue c) c⁻¹*(QuadraticAlgebra.omega*RR) := by
      simp [R',RR]
    rw [F]
    apply QuadraticAlgebra.ext
    · simp [e1]
      field_simp [cn]
      rfl
    · simp [e0]
      field_simp [cn]
      rfl

/-- The conic construction and scale choice with the exact input needed
by the function-divisor halving argument in the unit case. -/
theorem halving_identity_unit {b c r₀ : ℚ} {r : K} {V : ℚ[X]} (cn : c≠0)
    (h₀ : r₀^2=b^2-c) (hθ : r^2=(theta+algebraMap ℚ K b)^2-algebraMap ℚ K c)
    (vn : QuadraticAlgebra.norm (reduce b c V)≠0) (fit : u b c∣curve ℚ-V^2) :
    ∃ (A B : ℚ[X]), A.natDegree≤3 ∧ B.natDegree=2 ∧
      curve ℚ-A^2= -(u b c*B^2) ∧ u b c∣A-V := by
  let L := branchPolynomial b r₀ r
  let R := realPart b c L
  let S := imagPart b c L
  have kn : normConstant b c r₀ r≠0 :=
    div_ne_zero (numeratorConstant_ne_zero cn h₀ hθ) (pow_ne_zero 2 cn)
  have I := scaled_norm cn h₀ hθ
  rw [scaled_coordinates b cn (branchPolynomial_monic _ _ _) (branchPolynomial_degree _ _ _)] at I
  have id : R^2-u b c*S^2=C (normConstant b c r₀ r)*curve ℚ := by
    simpa [R,S,L,QuadraticAlgebra.norm_def,pow_two,mul_assoc] using I
  obtain ⟨r3,s2⟩ := shifted_degrees b cn L
  exact finish_unit cn kn vn (realPart_degree b c L) (imagPart_degree b c L) r3 s2 id fit

theorem doubles_of_conic_unit {J : Type*} [AddCommGroup J]
    {cl : MixedCantorLog.Chart → J} (H : MixedCantorLog.CantorInterpretation cl)
    {out : MixedCantorLog.Chart} (valid : MixedCantorLog.Valid out)
    {b c r₀ : ℚ} {r : K} (hu : out.u=u b c) (cn : c≠0)
    (h₀ : r₀^2=b^2-c) (hθ : r^2=(theta+algebraMap ℚ K b)^2-algebraMap ℚ K c)
    (vn : QuadraticAlgebra.norm (reduce b c out.v)≠0) :
    ∃ B : MixedCantorLog.Chart, MixedCantorLog.Valid B ∧ cl out=2 • cl B := by
  have fit : u b c∣curve ℚ-out.v^2 := by
    rw [←hu,curve_eq_cantor]
    exact valid.2.2.2.2
  obtain ⟨A,B,dA,dB,I,cong⟩ := halving_identity_unit cn h₀ hθ vn fit
  refine MixedKummerHalving.doubles_of_halving H valid (by norm_num : (-1:ℚ)≠0) dA dB ?_ ?_
  · simpa only [curve_eq_cantor,←hu,map_neg,map_one,neg_mul,mul_assoc,one_mul] using I
  · simpa only [←hu] using cong

#print axioms halving_identity_unit
#print axioms doubles_of_conic_unit
end
end MagicSquareCenter.MixedHalvingConic
