import MagicSquareResearch.MixedKummerReal
import MagicSquareResearch.MixedDyadicDivisorsRows
import MagicSquareResearch.MixedChabautyAbelInfinity

/-! The second Kummer class under Mumford composition and reduction. -/

namespace MagicSquareCenter.MixedKummerAddition

open Polynomial MixedQuarticOrder MixedKummerReal
open MixedDyadicDivisors (SquareClasses squareClass class_remove_square)

noncomputable section

abbrev beta := mumfordValue

theorem beta_ne_zero {u : ℚ[X]} (monic : u.Monic) (deg : u.natDegree<4) :
    beta u≠0 := by
  apply mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  exact AdjoinRoot.mk_ne_zero_of_natDegree_lt (poly_monic ℚ) monic.ne_zero (by rwa [poly_natDegree])

@[simp] theorem beta_one : beta (1:ℚ[X])=1 := by simp [mumfordValue]

theorem beta_mul {u v : ℚ[X]} (un : u≠0) (vn : v≠0) :
    beta (u*v)=beta u*beta v := by
  simp only [beta,mumfordValue,natDegree_mul un vn,pow_add,map_mul]
  ring

theorem class_one : squareClass (1:K) one_ne_zero=1 := by
  unfold squareClass
  rw [show Units.mk0 (1:K) one_ne_zero=(1:Kˣ) from Units.ext rfl,map_one]

theorem class_mul {a b : K} (ha : a≠0) (hb : b≠0) :
    squareClass (a*b) (mul_ne_zero ha hb)=squareClass a ha*squareClass b hb := by
  have H : Units.mk0 (a*b) (mul_ne_zero ha hb)=Units.mk0 a ha*Units.mk0 b hb :=
    Units.ext rfl
  simp only [squareClass,H,map_mul]

theorem class_eq_one_iff {a : K} (ha : a≠0) :
    squareClass a ha=1 ↔ ∃ z : K, z^2=a := by
  constructor
  · intro H
    obtain ⟨u,hu⟩ := (QuotientGroup.eq_one_iff _).mp H
    change u^2=Units.mk0 a ha at hu
    exact ⟨(u:K),by
      simpa only [Units.val_pow_eq_pow_val,Units.val_mk0] using
        (congrArg (fun z : Kˣ => (z:K)) hu)⟩
  · rintro ⟨z,hz⟩
    have nz : z≠0 := by intro h; exact ha (by simp [←hz,h])
    apply (class_remove_square one_ne_zero nz ha (by simp [hz])).trans class_one

theorem class_sq {a : K} (ha : a≠0) : (squareClass a ha)^2=1 := by
  rw [pow_two,←class_mul ha ha]
  exact (class_eq_one_iff _).mpr ⟨a,pow_two a⟩

abbrev betaClass (u : ℚ[X]) (h : beta u≠0) := squareClass (beta u) h

/-- The factor removed by Cantor composition, normalized to be monic. -/
def commonFactor (u₁ v₁ u₂ v₂ : ℚ[X]) : ℚ[X] :=
  normalize (gcd (gcd u₁ u₂) (v₁+v₂))

def composed (u₁ v₁ u₂ v₂ : ℚ[X]) : ℚ[X] :=
  (u₁*u₂)/(commonFactor u₁ v₁ u₂ v₂)^2

private theorem common_dvd_left (u₁ v₁ u₂ v₂ : ℚ[X]) :
    commonFactor u₁ v₁ u₂ v₂∣u₁ := by
  unfold commonFactor
  rw [normalize_dvd_iff]
  exact (gcd_dvd_left _ _).trans (gcd_dvd_left _ _)

private theorem common_dvd_right (u₁ v₁ u₂ v₂ : ℚ[X]) :
    commonFactor u₁ v₁ u₂ v₂∣u₂ := by
  unfold commonFactor
  rw [normalize_dvd_iff]
  exact (gcd_dvd_left _ _).trans (gcd_dvd_right _ _)

theorem composition_factorization {u₁ v₁ u₂ v₂ : ℚ[X]} (un : u₁≠0) :
    u₁*u₂=(commonFactor u₁ v₁ u₂ v₂)^2*composed u₁ v₁ u₂ v₂ := by
  have H : (commonFactor u₁ v₁ u₂ v₂)^2∣u₁*u₂ := by
    rw [pow_two]
    exact mul_dvd_mul (common_dvd_left ..) (common_dvd_right ..)
  have dn : commonFactor u₁ v₁ u₂ v₂≠0 := by
    intro E
    exact un (zero_dvd_iff.mp (E ▸ common_dvd_left u₁ v₁ u₂ v₂))
  exact (EuclideanDomain.mul_div_cancel' (pow_ne_zero 2 dn) H).symm

theorem composed_monic {u₁ v₁ u₂ v₂ : ℚ[X]} (M₁ : u₁.Monic) (M₂ : u₂.Monic) :
    (composed u₁ v₁ u₂ v₂).Monic := by
  have gne : gcd (gcd u₁ u₂) (v₁+v₂)≠0 := by
    intro E
    have D := (gcd_dvd_left (gcd u₁ u₂) (v₁+v₂)).trans (gcd_dvd_left u₁ u₂)
    rw [E,zero_dvd_iff] at D
    exact M₁.ne_zero D
  have dmonic : (commonFactor u₁ v₁ u₂ v₂).Monic := monic_normalize gne
  have E := congrArg leadingCoeff (composition_factorization (v₁:=v₁) (u₂:=u₂) (v₂:=v₂) M₁.ne_zero)
  rw [(M₁.mul M₂).leadingCoeff,leadingCoeff_mul,(dmonic.pow 2).leadingCoeff,one_mul] at E
  exact E.symm

set_option maxHeartbeats 650000 in
/-- Composition removes a nonzero square, including when the inputs have
common factors or are the same Mumford pair. -/
theorem composition_value {u₁ v₁ u₂ v₂ : ℚ[X]} (M₁ : u₁.Monic) (M₂ : u₂.Monic)
    (n₁ : beta u₁≠0) (n₂ : beta u₂≠0) :
    beta (composed u₁ v₁ u₂ v₂)≠0 ∧ ∃ q : K, q≠0 ∧
      beta u₁*beta u₂=beta (composed u₁ v₁ u₂ v₂)*q^2 := by
  let d := commonFactor u₁ v₁ u₂ v₂
  let U := composed u₁ v₁ u₂ v₂
  have d0 : d≠0 := by
    intro E
    exact M₁.ne_zero (zero_dvd_iff.mp (E ▸ common_dvd_left u₁ v₁ u₂ v₂))
  have U0 : U≠0 := (composed_monic (v₁:=v₁) (v₂:=v₂) M₁ M₂).ne_zero
  have D : beta (d^2)=(beta d)^2 := by simpa only [pow_two] using beta_mul d0 d0
  have e : beta u₁*beta u₂=beta U*(beta d)^2 := by
    calc
      _ = beta (u₁*u₂) := (beta_mul M₁.ne_zero M₂.ne_zero).symm
      _ = beta (d^2*U) := congrArg beta
        (composition_factorization (v₁:=v₁) (u₂:=u₂) (v₂:=v₂) M₁.ne_zero)
      _ = _ := by rw [beta_mul (pow_ne_zero 2 d0) U0,D,mul_comm]
  have e0 : beta U*(beta d)^2≠0 := e ▸ mul_ne_zero n₁ n₂
  exact ⟨(mul_ne_zero_iff.mp e0).1,beta d,fun h => (mul_ne_zero_iff.mp e0).2 (by simp [h]),e⟩

theorem curve_monic : (MixedKummerReal.curve ℚ).Monic :=
  monic_X.mul (poly_monic ℚ)

theorem curve_degree : (MixedKummerReal.curve ℚ).natDegree=5 := by
  rw [MixedKummerReal.curve,natDegree_mul X_ne_zero (poly_monic ℚ).ne_zero,natDegree_X,poly_natDegree]

theorem curve_at_theta : aeval theta (MixedKummerReal.curve ℚ)=0 := by
  rw [MixedKummerReal.curve,map_mul,show aeval theta (poly ℚ)=0 from
    AdjoinRoot.aeval_eq (f:=poly ℚ) _ |>.trans AdjoinRoot.mk_self,mul_zero]

/-- At the branch root a Cantor reduction produces a square after including
both the degrees' signs and the actual leading coefficient. -/
theorem reduction_product_square {U V W : ℚ[X]} {c : ℚ}
    (UM : U.Monic) (VM : V.Monic) (cne : c≠0) (limit : W.natDegree≤3)
    (relation : MixedKummerReal.curve ℚ-W^2=C c*U*V) :
    ∃ q : K, beta U*beta V=q^2 := by
  let G := MixedKummerReal.curve ℚ
  have L : (G-W^2).leadingCoeff=c := by
    rw [relation,leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_C,UM.leadingCoeff,VM.leadingCoeff,
      mul_one,mul_one]
  have deg : (G-W^2).natDegree=U.natDegree+V.natDegree := by
    rw [relation,natDegree_mul (mul_ne_zero (C_ne_zero.mpr cne) UM.ne_zero) VM.ne_zero,
      natDegree_C_mul cne]
  have E := congrArg (aeval theta : ℚ[X] →ₐ[ℚ] K) relation
  simp only [map_sub,map_pow,map_mul,curve_at_theta,zero_sub,aeval_C] at E
  have prod : beta U*beta V = (-1:K)^(G-W^2).natDegree*(aeval theta U*aeval theta V) := by
    change mumfordValue U*mumfordValue V = _
    rw [mumfordValue_eq_aeval,mumfordValue_eq_aeval,deg,pow_add]
    ring
  obtain ⟨five,six⟩ := MixedChabautyAbel.divisor_degree_and_leading G W curve_monic curve_degree limit
  by_cases W3 : W.coeff 3=0
  · obtain ⟨degree,lead⟩ := five W3
    have c1 := L.symm.trans lead
    rw [c1,map_one,one_mul] at E
    refine ⟨aeval theta W,?_⟩
    rw [prod,degree]
    norm_num
    linear_combination E
  · obtain ⟨degree,lead⟩ := six W3
    have ce := L.symm.trans lead
    let l : K := algebraMap ℚ K (W.coeff 3)
    have lne : l≠0 := fun h => W3 ((algebraMap ℚ K).injective (by simpa [l] using h))
    rw [ce,map_neg,map_pow] at E
    change -(aeval theta W)^2= -(l^2)*aeval theta U*aeval theta V at E
    refine ⟨(aeval theta W)/l,?_⟩
    rw [prod,degree,div_pow]
    apply (eq_div_iff (pow_ne_zero 2 lne)).mpr
    norm_num
    linear_combination E

/-- The arithmetic output of the Mumford algorithm. The composed polynomial
is returned directly if it is already reduced. Otherwise the cubic or lower
graph polynomial gives its monic complement. -/
def CantorOutput (u₁ v₁ u₂ v₂ out : ℚ[X]) : Prop :=
  out=composed u₁ v₁ u₂ v₂ ∨ ∃ (W : ℚ[X]) (c : ℚ), c≠0 ∧ W.natDegree≤3 ∧
    MixedKummerReal.curve ℚ-W^2=C c*composed u₁ v₁ u₂ v₂*out

theorem cantor_beta_mul {u₁ v₁ u₂ v₂ out : ℚ[X]} (M₁ : u₁.Monic) (M₂ : u₂.Monic)
    (MO : out.Monic) (n₁ : beta u₁≠0) (n₂ : beta u₂≠0) (no : beta out≠0)
    (output : CantorOutput u₁ v₁ u₂ v₂ out) :
    betaClass out no=betaClass u₁ n₁*betaClass u₂ n₂ := by
  let U := composed u₁ v₁ u₂ v₂
  obtain ⟨nu,q,qn,C⟩ := composition_value (v₁:=v₁) (v₂:=v₂) M₁ M₂ n₁ n₂
  have compose : betaClass u₁ n₁*betaClass u₂ n₂=betaClass U nu :=
    (class_mul n₁ n₂).symm.trans (class_remove_square nu qn (mul_ne_zero n₁ n₂) C)
  rw [compose]
  rcases output with H|⟨W,c,cne,degree,H⟩
  · subst out
    rfl
  · obtain ⟨z,E⟩ := reduction_product_square (composed_monic M₁ M₂) MO cne degree H
    have S : betaClass U nu*betaClass out no=1 :=
      (class_mul nu no).symm.trans ((class_eq_one_iff _).mpr ⟨z,E.symm⟩)
    calc
      _ = (betaClass U nu*betaClass out no)*betaClass out no := by
        rw [S]
        exact (one_mul (betaClass out no)).symm
      _ = _ := by
        rw [mul_assoc,←pow_two,class_sq no]
        exact mul_one (betaClass U nu)

#print axioms composition_value
#print axioms reduction_product_square
#print axioms cantor_beta_mul

end
end MagicSquareCenter.MixedKummerAddition
