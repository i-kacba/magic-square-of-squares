import MagicSquareResearch.Edge01AbelNormalization

/-! The normalized function has an integral prepared numerator and a primitive denominator on both disks. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel.Fibre

open Polynomial Edge01SquareDisk
open scoped PowerSeries nonZeroDivisors
noncomputable section

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local notation "O" => ℤ_[43]
local notation "K" => ℚ_[43]
local notation "F" => DiskField43
local notation "κ" => ZMod 43
local notation "T" => (PowerSeries.X : Series)
private abbrev psRed := PowerSeries.map (reduce43 : O →+* κ)

private def evalCoordinates {R S : Type*} [CommRing R] [CommRing S]
    (ev : R[X] →+* S) (y : S) (h : y^2=ev (curvePolynomial R)) : Coordinate R →+* S where
  toFun z := ev z.re+ev z.im*y
  map_zero' := by simp
  map_one' := by change ev 1+ev 0*y=1; simp
  map_add' u v := by simp; ring
  map_mul' u v := by
    simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,zero_mul,add_zero,map_add,map_mul]
    linear_combination -(ev u.im*ev v.im)*h

def diskEvalIntegral (S : FiniteDisk43) : Integral →+* Series :=
  evalCoordinates (aeval S.x).toRingHom S.y S.equation

private def pval (S : FiniteDisk43) : K[X] →+* BoundedDisk43 :=
  eval₂RingHom diskScalar43 (includeSeries43 S.x)

private theorem pval_integral (S : FiniteDisk43) (p : O[X]) :
    pval S (p.map inc)=includeSeries43 (aeval S.x p) := by
  change (p.map inc).eval₂ diskScalar43 (includeSeries43 S.x)=_
  rw [eval₂_map,aeval_def,hom_eval₂]
  congr 1
  apply RingHom.ext
  intro c
  exact diskScalar43_integral c

private def diskEvalGeneric (S : FiniteDisk43) : Generic →+* BoundedDisk43 :=
  evalCoordinates (pval S) (includeSeries43 S.y) (by
    rw [←map_pow,S.equation,←pval_integral, Cantor.map_curve])

private theorem diskEvalGeneric_restrict (S : FiniteDisk43) (z : Affine) :
    diskEvalGeneric S (rationalToGeneric z)=S.restrict z := by
  change pval S (z.re.map (Rat.castHom K))+pval S (z.im.map (Rat.castHom K))*includeSeries43 S.y =
    diskEval43 S.x z.re*1+diskEval43 S.x z.im*includeSeries43 S.y
  simp only [pval,diskEval43,mul_one]
  change ((z.re.map (Rat.castHom K)).eval₂ diskScalar43 (includeSeries43 S.x))+
      ((z.im.map (Rat.castHom K)).eval₂ diskScalar43 (includeSeries43 S.x))*includeSeries43 S.y =
    z.re.eval₂ rationalScalar43 (includeSeries43 S.x)+
      z.im.eval₂ rationalScalar43 (includeSeries43 S.x)*includeSeries43 S.y
  rw [eval₂_map,eval₂_map]
  rfl

private theorem diskEvalGeneric_integral (S : FiniteDisk43) (z : Integral) :
    diskEvalGeneric S (algebraMap Integral Generic z)=includeSeries43 (diskEvalIntegral S z) := by
  change pval S (z.re.map inc)+pval S (z.im.map inc)*includeSeries43 S.y =
    includeSeries43 (aeval S.x z.re+aeval S.x z.im*S.y)
  rw [pval_integral,pval_integral,map_add,map_mul]

private theorem diskEvalGeneric_scalar (S : FiniteDisk43) (c : K) :
    diskEvalGeneric S (scalar c)=diskScalar43 c := by
  change pval S (C c)+pval S 0*includeSeries43 S.y=_
  rw [map_zero,zero_mul,add_zero]
  exact eval₂_C _ _

private theorem reduction_aeval (x : Series) (p : O[X]) :
    psRed (aeval x p)=aeval (psRed x) (p.map reduce43) := by
  simp only [aeval_def,PowerSeries.algebraMap_eq,hom_eval₂,eval₂_map]
  have eq : psRed.comp PowerSeries.C=(PowerSeries.C : κ →+* κ⟦X⟧).comp reduce43 := by
    apply RingHom.ext
    intro a
    exact PowerSeries.map_C reduce43 a
  rw [eq]

private theorem aeval_zero_constant_ne_zero {K₀ : Type*} [Field K₀] {z : K₀⟦X⟧}
    (z0 : z.constantCoeff=0) (zn : z≠0) {p : K₀[X]} (pn : p≠0) :
    aeval z p≠0 := by
  classical
  have E : ∃ n : ℕ, p.coeff n≠0 := by
    by_contra! h
    apply pn
    ext n
    simpa only [coeff_zero] using h n
  let n := Nat.find E
  obtain ⟨q,hq⟩ : (X:K₀[X])^n∣p :=
    X_pow_dvd_iff.mpr (fun j hj => Classical.not_not.mp (Nat.find_min E hj))
  have eq : p.coeff n=q.coeff 0 := by
    rw [hq]
    simpa only [zero_add] using coeff_X_pow_mul q n 0
  have c0 : q.coeff 0≠0 := eq ▸ Nat.find_spec E
  let c : K₀⟦X⟧ →ₐ[K₀] K₀ :=
    { toRingHom := PowerSeries.constantCoeff
      commutes' := fun r => by change (PowerSeries.C r).constantCoeff=r; simp }
  have value : (aeval z q).constantCoeff=q.coeff 0 := by
    change c (aeval z q)=q.coeff 0
    rw [←aeval_algHom_apply c z,show c z=0 from z0]
    simp [coeff_zero_eq_eval_zero]
  have nz : aeval z q≠0 := by intro h; rw [h,map_zero] at value; exact c0 value.symm
  rw [hq,map_mul,map_pow,aeval_X]
  exact mul_ne_zero (pow_ne_zero _ zn) nz

private theorem aeval_nonconstant_injective {K₀ : Type*} [Field K₀] {z : K₀⟦X⟧}
    (nz : z≠PowerSeries.C z.constantCoeff) :
    Function.Injective (aeval z : K₀[X] →ₐ[K₀] K₀⟦X⟧) := by
  let w := z-PowerSeries.C z.constantCoeff
  have w0 : w.constantCoeff=0 := by simp [w]
  have wn : w≠0 := sub_ne_zero.mpr nz
  let shift := algEquivAevalXAddC z.constantCoeff
  have S (p : K₀[X]) : aeval w (shift p)=aeval z p := by
    change aeval w (p.comp (X+C z.constantCoeff))=aeval z p
    rw [aeval_comp,map_add,aeval_X,aeval_C,PowerSeries.algebraMap_eq]
    simp [w]
  intro p q eq
  by_contra ne
  have P : shift (p-q)≠0 := by
    intro h
    apply ne
    exact sub_eq_zero.mp (shift.injective (by simpa only [map_zero] using h))
  have Z : aeval w (shift (p-q))=0 := by rw [S,map_sub,eq,sub_self]
  exact aeval_zero_constant_ne_zero w0 wn P Z

theorem prepared_denominator_nonzero (S : FiniteDisk43)
    (xn : psRed S.x≠PowerSeries.C (psRed S.x).constantCoeff) {b : Integral}
    (hb : reduction b≠0) :
    (diskEvalIntegral S b).map (IsLocalRing.residue O)≠0 := by
  let x := psRed S.x
  let y := psRed S.y
  have eq : y^2=aeval x (curvePolynomial κ) := by
    simpa only [map_pow,reduction_aeval,Cantor.map_curve,x,y] using congrArg psRed S.equation
  let E := evalCoordinates (aeval x).toRingHom y eq
  have H : psRed (diskEvalIntegral S b)=E (reduction b) := by
    change psRed (aeval S.x b.re+aeval S.x b.im*S.y) =
      aeval x (b.re.map reduce43)+aeval x (b.im.map reduce43)*y
    simp only [map_add,map_mul,reduction_aeval,x,y]
  have N : E (reduction b)≠0 := by
    intro z
    have H := QuadraticAlgebra.algebraMap_norm_eq_mul_star (reduction b)
    have D := congrArg E H
    have eval_base (p : κ[X]) : E (base p)=aeval x p := by
      change aeval x p+aeval x 0*y=_
      simp
    change E (base (QuadraticAlgebra.norm (reduction b)))=
      E (reduction b*star (reduction b)) at D
    rw [eval_base,map_mul,z,zero_mul] at D
    have zero := aeval_nonconstant_injective xn (D.trans (map_zero _).symm)
    rw [zero,map_zero] at H
    exact hb ((mul_eq_zero.mp H.symm).resolve_right (by simpa using hb))
  intro hz
  apply N
  rw [←H]
  ext n
  rw [PowerSeries.coeff_map,map_zero,←RingHom.mem_ker,reduce43,PadicInt.ker_toZMod]
  have C := congrArg (PowerSeries.coeff n) hz
  rw [PowerSeries.coeff_map,map_zero] at C
  exact (IsLocalRing.residue_eq_zero_iff _).mp C

private theorem ordinary_nonconstant (P : OrdinaryChart) :
    psRed P.finiteDisk.x≠PowerSeries.C (psRed P.finiteDisk.x).constantCoeff := by
  intro h
  have H := congrArg (PowerSeries.coeff (R:=κ) 1) h
  simp [OrdinaryChart.finiteDisk,PowerSeries.coeff_X] at H

private theorem branch_nonconstant (W : BranchChart) :
    psRed W.finiteDisk.x≠PowerSeries.C (psRed W.finiteDisk.x).constantCoeff := by
  intro h
  have E := congrArg psRed W.equation
  change psRed W.x=PowerSeries.C (psRed W.x).constantCoeff at h
  rw [reduction_aeval,h,PowerSeries.C_eq_algebraMap,aeval_algebraMap_apply_eq_algebraMap_eval,
    PowerSeries.algebraMap_eq,map_pow,PowerSeries.map_X] at E
  have H := congrArg (PowerSeries.coeff (R:=κ) 2) E
  simp [PowerSeries.coeff_X_pow] at H

abbrev embedSeries : Series →+* F := diskFrac43.comp includeSeries43
abbrev embedScalar : K →+* F := diskFrac43.comp diskScalar43

def normalizedDisk (S : FiniteDisk43) (z den : Affine) (c : Kˣ) : F :=
  (diskFrac43 (S.restrict z)/diskFrac43 (S.restrict den))/embedScalar (c:K)

/-- The normalized rational function has a small numerator after clearing the denominator. -/
structure PreparedDisk (g : F) where
  denom : Series
  dividedNumerator : Series
  denominator_nonzero : denom.map (IsLocalRing.residue O)≠0
  identity : (g-1)*embedSeries denom=embedSeries (uniformizer43*dividedNumerator)

private theorem prepare_disk (S : FiniteDisk43)
    (xn : psRed S.x≠PowerSeries.C (psRed S.x).constantCoeff)
    {z den : Affine} (dn : S.restrict den≠0)
    {c : Kˣ} {a b d : Integral}
    (hb : reduction b≠0) (small : a-b=prime*d)
    (repr : algebraMap Generic GenericField (rationalToGeneric z)/
        algebraMap Generic GenericField (rationalToGeneric den)=
      algebraMap Generic GenericField (scalar (c:K))*
        (algebraMap Generic GenericField (algebraMap Integral Generic a)/
          algebraMap Generic GenericField (algebraMap Integral Generic b))) :
    Nonempty (PreparedDisk (normalizedDisk S z den c)) := by
  let j := algebraMap Integral Generic
  let i := algebraMap Generic GenericField
  let ev := diskEvalGeneric S
  let a' := diskEvalIntegral S a
  let b' := diskEvalIntegral S b
  let d' := diskEvalIntegral S d
  have bn := prepared_denominator_nonzero S xn hb
  have b0 : b'≠0 := by intro h; exact bn (by change PowerSeries.map _ b'=0; rw [h,map_zero])
  have n0 : j b≠0 := by
    intro h
    have H := congrArg ev h
    change ev (algebraMap Integral Generic b)=ev 0 at H
    rw [diskEvalGeneric_integral,map_zero] at H
    exact b0 (includeSeries43_injective (H.trans (map_zero _).symm))
  have d0 : rationalToGeneric den≠0 := by
    intro h
    have H := congrArg ev h
    change diskEvalGeneric S (rationalToGeneric den)=_ at H
    rw [diskEvalGeneric_restrict,map_zero] at H
    exact dn H
  have i_ne {q : Generic} (qn : q≠0) : i q≠0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Generic GenericField)).mpr qn
  have fieldEq := repr
  rw [←mul_div_assoc,←map_mul] at fieldEq
  have Eq : rationalToGeneric z*j b=(scalar (c:K)*j a)*rationalToGeneric den := by
    apply IsFractionRing.injective Generic GenericField
    rw [map_mul,map_mul]
    exact (div_eq_div_iff (i_ne d0) (i_ne n0)).mp fieldEq
  have E := congrArg (diskFrac43.comp ev) Eq
  simp only [map_mul,RingHom.comp_apply,ev,diskEvalGeneric_restrict,diskEvalGeneric_integral,
    diskEvalGeneric_scalar,j] at E
  have dF : diskFrac43 (S.restrict den)≠0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective BoundedDisk43 DiskField43)).mpr dn
  have bIn : includeSeries43 b'≠0 := (map_ne_zero_iff includeSeries43 includeSeries43_injective).mpr b0
  have bF : embedSeries b'≠0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective BoundedDisk43 DiskField43)).mpr bIn
  have e : diskFrac43 (S.restrict z)/diskFrac43 (S.restrict den) =
      embedScalar (c:K)*(embedSeries a'/embedSeries b') := by
    rw [←mul_div_assoc]
    exact (div_eq_div_iff dF bF).mpr E
  have cF : embedScalar (c:K)≠0 := (c.isUnit.map embedScalar).ne_zero
  have normed : normalizedDisk S z den c=embedSeries a'/embedSeries b' := by
    rw [normalizedDisk,e,mul_comm (embedScalar (c:K)),mul_div_cancel_right₀ _ cF]
  refine ⟨⟨b',d',bn,?_⟩⟩
  rw [normed,sub_mul,div_mul_cancel₀ _ bF,one_mul,←map_sub]
  have H := congrArg (diskEvalIntegral S) small
  simp only [map_sub,map_mul] at H
  change a'-b'=diskEvalIntegral S prime*d' at H
  rw [H]
  congr 2
  change aeval S.x (C (43:O))+aeval S.x 0*S.y=uniformizer43
  simp [uniformizer43,PowerSeries.algebraMap_eq]

/-- Both prepared fractions come from the same scalar and rational representative. -/
theorem prepared_principal_disks (A : ExactAnchor43)
    {x y : ℚ} (h : y^2=(curvePolynomial ℚ).eval x) (yn : y≠0)
    {r s : O} (rx : (r:K)=(x:K)) (sy : (s:K)=(y:K))
    (rr : reduce43 r=1) (rs : reduce43 s=3) {m k : ℤ} {f : FunctionFieldˣ}
    (rel : A.ideal^k*toPrincipalIdeal Affine FunctionField f=(diskIdeal h yn)^m) :
    ∃ (c : Kˣ) (z : Affine),
      let den := A.denominator x m k
      (f:FunctionField)=algebraMap Affine FunctionField z/algebraMap Affine FunctionField den ∧
        Nonempty (PreparedDisk (normalizedDisk A.ordinary.finiteDisk z den c)) ∧
        Nonempty (PreparedDisk (normalizedDisk A.branch.finiteDisk z den c)) := by
  obtain ⟨c,a,b,d,hb,small,normed⟩ := common_normalization A h yn rx sy rr rs rel
  obtain ⟨z,u,v,repr,ord,ram⟩ := A.principal_factors h yn rx sy rr rs rel
  rw [repr,map_div₀,toGenericFunction_apply,toGenericFunction_apply] at normed
  let den := A.denominator x m k
  have nz (q : O) : diskFrac43 (diskFactor43 q)≠0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective BoundedDisk43 DiskField43)).mpr (diskFactor43_ne_zero q)
  have NOrd : A.ordinary.finiteDisk.restrict den≠0 := by
    intro E
    change diskFrac43 (A.ordinary.finiteDisk.restrict z)/
      diskFrac43 (A.ordinary.finiteDisk.restrict den)=_ at ord
    rw [E,map_zero,div_zero] at ord
    exact (mul_ne_zero
      (mul_ne_zero (u.isUnit.map diskFrac43).ne_zero
        (div_ne_zero (zpow_ne_zero _ (nz 0)) (zpow_ne_zero _ (nz (A.x-1)))))
      (div_ne_zero (zpow_ne_zero _ (nz (r-1))) (zpow_ne_zero _ (nz 0)))) ord.symm
  have NBranch : A.branch.finiteDisk.restrict den≠0 := by
    intro E
    change diskFrac43 (A.branch.finiteDisk.restrict z)/
      diskFrac43 (A.branch.finiteDisk.restrict den)=_ at ram
    rw [E,map_zero,div_zero] at ram
    exact (mul_ne_zero (v.isUnit.map diskFrac43).ne_zero
      (div_ne_zero (zpow_ne_zero _ (nz 0)) (zpow_ne_zero _ (nz A.w)))) ram.symm
  exact ⟨c,z,repr,prepare_disk _ (ordinary_nonconstant A.ordinary) NOrd hb small normed,
    prepare_disk _ (branch_nonconstant A.branch) NBranch hb small normed⟩

#print axioms prepared_principal_disks

end
end MagicSquares.Witness.EdgeSieve.Edge01Abel.Fibre
