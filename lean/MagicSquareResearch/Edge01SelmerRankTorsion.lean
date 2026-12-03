import MagicSquareResearch.Edge01AbelCantorGeometry

/-! The two independent Weierstrass classes on the exact affine curve. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01SelmerRank

open Edge01Abel Edge01Abel.Cantor Polynomial
open scoped nonZeroDivisors
noncomputable section

def uA : ℚ[X] := X^2-C (21/20)
def uB : ℚ[X] := X^2-C (80/77)

theorem curve_factorization : curve=C (4620:ℚ)*X*(uA*uB) := by
  apply Polynomial.funext
  intro x
  simp only [curve,Edge01SquareDisk.curvePolynomial,uA,uB,
    eval_mul,eval_C,eval_X,eval_pow,eval_sub,eval_ofNat]
  ring

private theorem uA_monic : uA.Monic := monic_X_pow_sub_C _ (by decide)
private theorem uB_monic : uB.Monic := monic_X_pow_sub_C _ (by decide)

private def rootChart (p : ℚ[X]) (M : p.Monic) (h : p∣curve) : Chart :=
  ⟨p,0,M,by simpa only [zero_pow (by decide : 2≠0),sub_zero] using h⟩

def chartA : Chart := rootChart uA uA_monic
  (by rw [curve_factorization]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)

def chartB : Chart := rootChart uB uB_monic
  (by rw [curve_factorization]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _)

def chartAB : Chart := rootChart (uA*uB) (uA_monic.mul uB_monic)
  (by rw [curve_factorization]; exact dvd_mul_left _ _)

def torsionA : DivisorClass := chartClass chartA
def torsionB : DivisorClass := chartClass chartB

private theorem conjugate_self {A : Chart} (v : A.v=0) : conjugate A=A := by
  rcases A with ⟨u,v',M,h⟩
  change v'=0 at v
  subst v'
  unfold conjugate
  simp

theorem chart_two_torsion {A : Chart} (v : A.v=0) : 2 • chartClass A=0 := by
  simpa only [two_nsmul,conjugate_self v] using class_conjugate A

private theorem degree_im_le_norm {z : Affine} (h : z.im≠0) :
    5+2*z.im.natDegree≤(QuadraticAlgebra.norm z).natDegree := by
  let p := z.re^2
  let q := curve*z.im^2
  have E : QuadraticAlgebra.norm z=p-q := by
    simp only [QuadraticAlgebra.norm_def,zero_mul,add_zero,p,q]
    ring
  have gn : curve≠0 := by
    intro e
    have d := curve_degree
    rw [show Edge01SquareDisk.curvePolynomial ℚ=curve from rfl,e,natDegree_zero] at d
    omega
  have qn : q≠0 := mul_ne_zero gn (pow_ne_zero _ h)
  have pd : p.natDegree=2*z.re.natDegree := natDegree_pow _ _
  have qd : q.natDegree=5+2*z.im.natDegree := by
    dsimp only [q]
    rw [natDegree_mul gn (pow_ne_zero _ h),curve_degree,natDegree_pow]
  rcases lt_trichotomy p.natDegree q.natDegree with L|E'|R
  · rw [E,natDegree_sub_eq_right_of_natDegree_lt L,qd]
  · omega
  · rw [E,natDegree_sub_eq_left_of_natDegree_lt R]
    omega

/-- A nonempty proper Weierstrass sum of affine degree below five cannot
be principal. This uses the norm and the actual ideal containing Y. -/
theorem chart_nonzero {A : Chart} (v : A.v=0) (pos : 0<A.u.natDegree)
    (small : A.u.natDegree<5) : chartClass A≠0 := by
  intro Z
  change ClassGroup.mk FunctionField (chartIdeal A)=1 at Z
  obtain ⟨a,an,eq⟩ := (ClassGroup.mk_eq_one_of_coe_ideal (chart_value A)).mp Z
  have sq : (Ideal.span {a^2}:Ideal Affine)=Ideal.span {base A.u} := by
    have H := mumford_mul_conjugate A.valid
    rw [conjugate_self v,eq,Ideal.span_singleton_mul_span_singleton,←pow_two] at H
    exact H
  have asso := (Ideal.span_singleton_eq_span_singleton.mp sq).map QuadraticAlgebra.norm
  rw [map_pow] at asso
  change Associated ((QuadraticAlgebra.norm a)^2) (QuadraticAlgebra.norm (algebraMap ℚ[X] Affine A.u)) at asso
  rw [QuadraticAlgebra.norm_algebraMap] at asso
  have hnorm : QuadraticAlgebra.norm a≠0 := by
    intro E
    have e := asso.dvd
    rw [E,zero_pow (by decide : 2≠0),zero_dvd_iff] at e
    exact (pow_ne_zero 2 A.monic.ne_zero) e
  have deg : (QuadraticAlgebra.norm a).natDegree=A.u.natDegree := by
    have h₀ := natDegree_le_of_dvd asso.dvd (pow_ne_zero 2 A.monic.ne_zero)
    have h₁ := natDegree_le_of_dvd asso.symm.dvd (pow_ne_zero 2 hnorm)
    rw [natDegree_pow,natDegree_pow] at h₀ h₁
    omega
  have ai : a.im=0 := by
    by_contra H
    have L := degree_im_le_norm H
    omega
  have aby : ordinate∈mumford A := by
    unfold mumford
    rw [v,map_zero,sub_zero]
    exact Ideal.subset_span (by simp)
  have div : a∣ordinate := Ideal.mem_span_singleton.mp (eq ▸ aby)
  obtain ⟨w,hw⟩ := div
  have H := congrArg QuadraticAlgebra.im hw
  change (1:ℚ[X])=a.re*w.im+a.im*w.re+0*a.im*w.im at H
  rw [ai,zero_mul,zero_mul,zero_mul,add_zero,add_zero] at H
  have rd : a.re.natDegree=0 := by
    have H₀ := natDegree_le_of_dvd (show a.re∣1 from ⟨w.im,H⟩) one_ne_zero
    rw [natDegree_one] at H₀
    exact Nat.eq_zero_of_le_zero H₀
  have E : QuadraticAlgebra.norm a=a.re^2 := by simp [QuadraticAlgebra.norm_def,ai,pow_two]
  rw [E,natDegree_pow,rd,mul_zero] at deg
  omega

theorem torsionA_double : 2 • torsionA=0 := chart_two_torsion rfl
theorem torsionB_double : 2 • torsionB=0 := chart_two_torsion rfl

theorem torsionA_nonzero : torsionA≠0 := by
  apply chart_nonzero rfl
  · change 0<uA.natDegree
    simp [uA]
  · change uA.natDegree<5
    simp [uA]

theorem torsionB_nonzero : torsionB≠0 := by
  apply chart_nonzero rfl
  · change 0<uB.natDegree
    simp [uB]
  · change uB.natDegree<5
    simp [uB]

theorem torsion_sum_nonzero : torsionA+torsionB≠0 := by
  have eq : chartClass chartAB=torsionA+torsionB := by
    exact unreduced_class chartA chartB chartAB rfl (by change uA∣(0:ℚ[X])-0; simp)
      (by change uB∣(0:ℚ[X])-0; simp)
  rw [←eq]
  apply chart_nonzero rfl
  · change 0<(uA*uB).natDegree
    rw [uA_monic.natDegree_mul uB_monic]
    simp [uA,uB]
  · change (uA*uB).natDegree<5
    rw [uA_monic.natDegree_mul uB_monic]
    simp [uA,uB]

theorem torsion_distinct : torsionA≠torsionB := by
  intro E
  apply torsion_sum_nonzero
  rw [E,←two_nsmul,torsionB_double]

def twoTorsion : AddSubgroup DivisorClass :=
  (nsmulAddMonoidHom (α:=DivisorClass) 2).ker

set_option maxHeartbeats 650000 in
/-- The four explicit classes are distinct in the same class group used
by the disk proof. -/
def fourWeierstrass : Fin 4 ↪ twoTorsion where
  toFun j := ⟨(![0,torsionA,torsionB,torsionA+torsionB] : Fin 4 → DivisorClass) j,by
    change 2 • (![0,torsionA,torsionB,torsionA+torsionB] : Fin 4 → DivisorClass) j=0
    fin_cases j <;> simp [torsionA_double,torsionB_double]⟩
  inj' := by
    intro i j e
    have H := congrArg Subtype.val e
    have A : torsionB≠torsionA+torsionB := by
      intro E
      exact torsionA_nonzero (add_right_cancel (by simpa only [zero_add] using E.symm))
    have B : torsionA≠torsionA+torsionB := by
      intro E
      exact torsionB_nonzero (add_left_cancel (by simpa only [add_zero] using E.symm))
    fin_cases i <;> fin_cases j <;>
      first | rfl | simp [torsionA_nonzero,torsionB_nonzero,torsion_sum_nonzero,torsion_distinct,A,B,eq_comm] at H

#print axioms chart_nonzero
#print axioms fourWeierstrass

end
end MagicSquares.Witness.EdgeSieve.Edge01SelmerRank
