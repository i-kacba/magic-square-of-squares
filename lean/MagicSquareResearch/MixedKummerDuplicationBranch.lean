import MagicSquareResearch.MixedKummerDuplicationTheta
import MagicSquareResearch.MixedHalvingConicBranch

/-! Quadratic charts containing the rational ramification point (0,0). -/
namespace MagicSquareCenter.MixedKummerDuplication
open Polynomial MixedCantorLog MixedCantorGeometry MixedMumfordNormal MixedKummerAddition MixedMordellWeil
noncomputable section

theorem delta_scale (c : ℚ) (v : Fin 4 → ℚ) : delta (c • v)=c^4 • delta v := by
  funext j
  fin_cases j <;> simp [delta,delta1,delta2,delta3,delta4,Pi.smul_apply,smul_eq_mul] <;> ring

theorem branch_values (s : ℚ) :
    delta ![s,s^2,0,1]=delta ![0,1,s,s^2] := by
  funext j; fin_cases j <;> simp [delta,delta1,delta2,delta3,delta4] <;> ring

private theorem branch_composed {A : Chart} (H : Semi A) {s b : ℚ}
    (U : A.u=X*(X-C s)) (V : A.v=C b*X) (bn : b≠0) :
    composed A.u A.v A.u A.v=(X-C s)^2 := by
  let d := commonFactor A.u A.v A.u A.v
  have vu : A.v+A.v=C (2*b)*X := by
    rw [V,show (2*b:ℚ)=b+b by ring,map_add]; ring
  have xb : (X:ℚ[X])∣A.v+A.v := vu ▸ dvd_mul_left _ _
  have xd : (X:ℚ[X])∣d := (dvd_normalize_iff).mpr (dvd_gcd (dvd_gcd (U ▸ dvd_mul_right _ _)
      (U ▸ dvd_mul_right _ _)) xb)
  have dx : d∣(X:ℚ[X]) := by
    have H₁ : d∣A.v+A.v := (normalize_dvd_iff).mpr (gcd_dvd_right _ _)
    rw [vu] at H₁
    have un : IsUnit (C (2*b):ℚ[X]) := (isUnit_iff_ne_zero.mpr (mul_ne_zero (by norm_num) bn)).map C
    exact un.dvd_mul_left.mp H₁
  have gn : gcd (gcd A.u A.u) (A.v+A.v)≠0 := by
    intro z
    have D := (gcd_dvd_left (gcd A.u A.u) (A.v+A.v)).trans (gcd_dvd_left A.u A.u)
    exact H.1.ne_zero (zero_dvd_iff.mp (z ▸ D))
  have D : d=X := eq_of_monic_of_associated (monic_normalize gn) monic_X
    (associated_of_dvd_dvd dx xd)
  have E := composition_factorization (v₁:=A.v) (u₂:=A.u) (v₂:=A.v) H.1.ne_zero
  change A.u*A.u=d^2*_ at E
  rw [D] at E
  apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero: (X:ℚ[X])≠0))
  rw [←E,U]
  ring

/-- Cancellation of the branch point before doubling preserves the correct
projective value even though v is a zero divisor modulo u. -/
theorem branch_double {G : AffinePicard} {s b : ℚ}
    (U : (reducedChart G).u=X*(X-C s)) (V : (reducedChart G).v=C b*X) (bn : b≠0) : agrees G := by
  let A := reducedChart G
  change A.u=_ at U
  change A.v=_ at V
  obtain ⟨_,H,cl⟩ := reducedChart_spec G
  change Semi A at H
  change semiClass A H=G at cl
  have U' : A.u=X^2-C s*X := by rw [U]; ring
  have ic : -A.u.coeff 1=s := by rw [U']; simp
  have pc : A.u.coeff 0=0 := by rw [U']; simp
  have bc : A.v.coeff 1=b := by rw [V]; simp
  have ac : A.v.coeff 0=0 := by rw [V]; simp
  have deg : A.u.natDegree=2 := by
    rw [U,natDegree_mul X_ne_zero (X_sub_C_ne_zero _),natDegree_X,natDegree_X_sub_C]
  have r := (chart_relations H deg).2
  rw [ic,pc,bc,ac] at r
  have K : s*fourth s 0 b=1 := by unfold fourth; unfold rem1 at r; linear_combination -r
  have sn : s≠0 := by intro z; simp [z] at K
  have co : s • coordinates A=![s,s^2,0,1] := by
    funext j; fin_cases j <;> simp [coordinates,deg,ic,pc,bc,Pi.smul_apply,smul_eq_mul,K,pow_two]
  have E := branch_composed H U V bn
  have d := small_double H (by rw [E,natDegree_pow,natDegree_X_sub_C])
  rw [E,cl] at d
  obtain ⟨_,h₂,_⟩ := reducedChart_spec (2 • G)
  obtain ⟨tangent,out⟩ := diag_fourth h₂ d
  have Y := point_eq H (x:=s) (by simp [U])
  rw [V,eval_mul,eval_C,eval_X] at Y
  have dn : 4*mixedModel s≠0 := mul_ne_zero (by norm_num) (Y ▸ pow_ne_zero 2 (mul_ne_zero bn sn))
  have Q : s^4 • delta (coordinates A) = (4*mixedModel s) • coordinates (reducedChart (2 • G)) := by
    rw [←delta_scale,co,branch_values,theta_values,out]
    funext j; fin_cases j <;> simp [fourth] <;> linear_combination -tangent
  refine ⟨(4*mixedModel s)/s^4,div_ne_zero dn (pow_ne_zero 4 sn),?_⟩
  funext j
  have e := congrFun Q j
  change s^4*_= _*_ at e
  change _=((4*mixedModel s)/s^4)*_
  field_simp [sn]
  linear_combination e

/-- A common zero of the quadratic abscissa and its linear ordinate forces
the unique rational branch on this quintic. -/
theorem branch_of_zero_norm {G : AffinePicard} (d : (reducedChart G).u.natDegree=2)
    (n : let A := reducedChart G
         let s := -A.u.coeff 1
         let p := A.u.coeff 0
         let a := A.v.coeff 0
         let b := A.v.coeff 1
         a^2+s*a*b+p*b^2=0) : agrees G := by
  let A := reducedChart G
  let s := -A.u.coeff 1
  let p := A.u.coeff 0
  let a := A.v.coeff 0
  let b := A.v.coeff 1
  change a^2+s*a*b+p*b^2=0 at n
  obtain ⟨_,H,_⟩ := reducedChart_spec G
  change Semi A at H
  change A.u.natDegree=2 at d
  have U : A.u=X^2-C s*X+C p := by simpa [s,p] using monic_quadratic_eq H.1 d
  have V : A.v=C b*X+C a := eq_X_add_C_of_natDegree_le_one (by have := semi_natDegree H (by omega); omega)
  have bn : b≠0 := by
    intro ez
    have az : a=0 := by rw [ez] at n; nlinarith
    have vz : A.v=0 := by simp [V,az,ez]
    have div : A.u∣MixedKummerReal.curve ℚ := by
      rw [MixedHalvingConic.curve_eq_cantor]
      simpa [vz] using H.2.2
    have cp : IsCoprime A.u (MixedQuarticOrder.poly ℚ) := by
      apply IsCoprime.symm
      apply MixedQuarticOrder.poly_irreducible.coprime_iff_not_dvd.mpr
      intro h
      have dm := natDegree_le_of_dvd h H.1.ne_zero
      rw [MixedQuarticOrder.poly_natDegree,d] at dm
      omega
    have x : A.u∣(X:ℚ[X]) := cp.dvd_of_dvd_mul_right div
    have dm := natDegree_le_of_dvd x X_ne_zero
    rw [d,natDegree_X] at dm
    omega
  let x := -a/b
  have root : A.u.eval x=0 := by
    rw [U]; simp only [eval_sub,eval_add,eval_pow,eval_mul,eval_C,eval_X]
    dsimp [x]; field_simp [bn]; linear_combination n
  have v0 : A.v.eval x=0 := by
    rw [V]; simp only [eval_add,eval_mul,eval_C,eval_X]; dsimp [x]; field_simp [bn] <;> ring
  have F := point_eq H root
  have fx : mixedModel x=0 := by simpa [v0] using F.symm
  have z : x=0 := by
    apply (mul_eq_zero.mp fx).resolve_right
    intro h
    have R : (MixedQuarticOrder.poly ℚ).IsRoot x :=
      (MixedQuarticOrder.poly_eval₂ (RingHom.id ℚ) x).trans h
    exact MixedQuarticOrder.poly_irreducible.not_isRoot_of_natDegree_ne_one
      (by rw [MixedQuarticOrder.poly_natDegree]; decide) R
  have az : a=0 := by rw [z,V] at v0; simpa using v0
  have pz : p=0 := by rw [z,U] at root; simpa using root
  apply branch_double (s:=s) (b:=b) _ _ bn
  · change A.u=_
    rw [U,pz,map_zero]; ring
  · change A.v=_
    rw [V,az,map_zero,add_zero]

#print axioms branch_of_zero_norm
#print axioms branch_double
end
end MagicSquareCenter.MixedKummerDuplication
