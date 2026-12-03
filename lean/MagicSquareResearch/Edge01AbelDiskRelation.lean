import MagicSquareResearch.Edge01AbelDiskMap

/-! Local factorization of the same principal function in the 01 relation. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel

open Polynomial Cantor Edge01SquareDisk
open scoped PowerSeries nonZeroDivisors
noncomputable section

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local notation "O" => ℤ_[43]
local notation "K" => ℚ_[43]
local notation "T" => (PowerSeries.X : Series)

private abbrev span (a : BoundedDisk43) : Ideal BoundedDisk43 := Ideal.span {a}

private theorem signed_ratio (a : DiskField43) (an : a≠0) (n : ℤ) :
    a^n.toNat/a^(-n).toNat=a^n := by
  rw [←zpow_natCast,←zpow_natCast,←zpow_sub₀ an,
    show (n.toNat:ℤ)-((-n).toNat:ℤ)=n by omega]

private theorem factor_of_cleared {a b e s p c : BoundedDisk43} (bn : b≠0)
    (en : e≠0) (sn : s≠0) (pn : p≠0) (cn : c≠0) (m k : ℤ)
    (eq : span a*((span e^k.toNat*span s^(-k).toNat)*(span c^m.toNat*span p^(-m).toNat)) =
      span b*((span s^k.toNat*span e^(-k).toNat)*(span p^m.toNat*span c^(-m).toNat))) :
    ∃ u : BoundedDisk43ˣ, diskFrac43 a/diskFrac43 b =
      diskFrac43 (u:BoundedDisk43)*((diskFrac43 s)^k/(diskFrac43 e)^k)*
        ((diskFrac43 p)^m/(diskFrac43 c)^m) := by
  let L := e^k.toNat*s^(-k).toNat*(c^m.toNat*p^(-m).toNat)
  let R := s^k.toNat*e^(-k).toNat*(p^m.toNat*c^(-m).toNat)
  have assoc : Associated (b*R) (a*L) := by
    apply Ideal.span_singleton_eq_span_singleton.mp
    simpa only [span,Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton,L,R]
      using eq.symm
  obtain ⟨u,hu⟩ := assoc
  have lu : L≠0 := by
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ en) (pow_ne_zero _ sn))
      (mul_ne_zero (pow_ne_zero _ cn) (pow_ne_zero _ pn))
  have zn {v : BoundedDisk43} (nz : v≠0) : diskFrac43 v≠0 := by
    simpa only [map_zero] using (IsFractionRing.injective BoundedDisk43 DiskField43).ne nz
  have E := congrArg diskFrac43 hu
  simp only [map_mul] at E
  have F : diskFrac43 a/diskFrac43 b = diskFrac43 (u:BoundedDisk43)*(diskFrac43 R/diskFrac43 L) := by
    field_simp [zn bn,zn lu]
    linear_combination -E
  refine ⟨u,F.trans ?_⟩
  have rat : diskFrac43 R/diskFrac43 L =
      (diskFrac43 s)^k/(diskFrac43 e)^k*((diskFrac43 p)^m/(diskFrac43 c)^m) := by
    have H (v : BoundedDisk43) (vn : v≠0) (n : ℤ) := signed_ratio (diskFrac43 v) (zn vn) n
    simp only [R,L,map_mul,map_pow]
    rw [←H s sn k,←H e en k,←H p pn m,←H c cn m]
    field_simp [zn en,zn sn,zn pn,zn cn]
  rw [rat,mul_assoc]

def ExactAnchor43.denominator (A : ExactAnchor43) (x : ℚ) (m k : ℤ) : Affine :=
  base (anchorSupport A.numerator.exact.u translatedSeed.u x)^
    (k.toNat+(-k).toNat+(m.toNat+(-m).toNat))

private theorem translated_u_integral :
    integralTranslated.u.map integral=(((X:O[X])-C 1)*X) := by
  change (quadratic 0 (-1:R)).map integral=_
  rw [map_quadratic,map_zero,map_neg,map_one]
  simp only [quadratic,map_neg,map_one,map_zero,add_zero]
  ring

private theorem translated_v_integral :
    integralTranslated.v.map integral=(C 3*X:O[X]) := by
  change (linear 0 (3:R)).map integral=_
  rw [map_linear,map_zero,map_ofNat]
  simp [linear]

private theorem image_parameter (S : FiniteDisk43) {a b : O} :
    aeval S.x ((X-C a)*(X-C b))=
      (S.x-PowerSeries.C a)*(S.x-PowerSeries.C b) := by
  simp only [map_mul,map_sub,aeval_X,aeval_C,
    show ∀ a : O, algebraMap O Series a=PowerSeries.C a from fun a => rfl]

private theorem denominator_nonzero (A : ExactAnchor43) (S : FiniteDisk43)
    (nonconst : ∀ a : O, S.x-PowerSeries.C a≠0)
    {x : ℚ} {r : O} (xr : (r:K)=(x:K)) (m k : ℤ) :
    S.restrict (A.denominator x m k)≠0 := by
  have zn (a : O) : includeSeries43 (S.x-PowerSeries.C a)≠0 := by
    simpa only [map_zero] using includeSeries43_injective.ne (nonconst a)
  have up : S.restrict (base A.numerator.exact.u)≠0 := by
    rw [S.restrict_base,IntegralChart.exact,diskEval_integral,A.split,image_parameter,map_mul]
    exact mul_ne_zero (zn _) (zn _)
  have down : S.restrict (base translatedSeed.u)≠0 := by
    rw [←integralTranslated_eq,S.restrict_base,IntegralChart.exact,diskEval_integral,translated_u_integral]
    have E : ((X:O[X])-C 1)*X=(X-C 1)*(X-C 0) := by simp
    rw [E,image_parameter,map_mul]
    exact mul_ne_zero (zn _) (zn _)
  have neX : S.restrict (base (X-C x))≠0 := by
    rw [S.restrict_parameter xr]
    exact zn _
  have ne₁ : S.restrict (base (X-C (1:ℚ)))≠0 := by
    rw [S.restrict_parameter (r:=1) (by norm_num : ((1:O):K)=((1:ℚ):K))]
    exact zn _
  simpa only [ExactAnchor43.denominator,anchorSupport,map_pow,map_mul] using
    pow_ne_zero (k.toNat+(-k).toNat+(m.toNat+(-m).toNat))
      (mul_ne_zero (mul_ne_zero (mul_ne_zero up down) neX) ne₁)

private theorem factor_principal (A : ExactAnchor43) (S : FiniteDisk43)
    {x y : ℚ} (h : y^2=(curvePolynomial ℚ).eval x) (yn : y≠0)
    {m k : ℤ} {f : FunctionFieldˣ}
    (rel : A.ideal^k*toPrincipalIdeal Affine FunctionField f=(diskIdeal h yn)^m)
    (bn : S.restrict (A.denominator x m k)≠0)
    {e s p c : BoundedDisk43} (en : e≠0) (sn : s≠0) (pn : p≠0) (cn : c≠0)
    (ea : (mumford A.numerator.exact).map S.restrict=span e)
    (sd : (mumford translatedSeed).map S.restrict=span s)
    (pp : (pointIdeal x y).map S.restrict=span p)
    (cc : (pointIdeal 1 3).map S.restrict=span c) :
    ∃ z : Affine, (f:FunctionField)=algebraMap Affine FunctionField z /
        algebraMap Affine FunctionField (A.denominator x m k) ∧
      ∃ u : BoundedDisk43ˣ, diskFrac43 (S.restrict z)/diskFrac43 (S.restrict (A.denominator x m k)) =
        diskFrac43 (u:BoundedDisk43)*((diskFrac43 s)^k/(diskFrac43 e)^k)*
          ((diskFrac43 p)^m/(diskFrac43 c)^m) := by
  obtain ⟨z,repr⟩ := A.principal_support h yn rel
  change (f:FunctionField)=algebraMap Affine FunctionField z /
    algebraMap Affine FunctionField (A.denominator x m k) at repr
  have nz : A.denominator x m k≠0 := by
    intro w
    exact bn (by rw [w,map_zero])
  have Eq := clear_principal_relation (chart_value A.numerator.exact) (chart_value translatedSeed)
    (ordinaryIdeal_value h yn) (ordinaryIdeal_value center_curve (by norm_num)) rel nz repr
  have E := congrArg (Ideal.map S.restrict) Eq
  simp only [Ideal.map_mul,Ideal.map_pow,Ideal.map_span,Set.image_singleton,
    ea,sd,pp,cc] at E
  exact ⟨z,repr,factor_of_cleared bn en sn pn cn m k E⟩

private theorem image_span {I : Ideal Series} {q : O}
    (h : I=Ideal.span {T-PowerSeries.C q}) :
    I.map includeSeries43=span (diskFactor43 q) := by
  rw [h,Ideal.map_span,Set.image_singleton]
  rfl

private theorem on_integral_model {x y : ℚ} {r s : O}
    (h : y^2=(curvePolynomial ℚ).eval x)
    (rx : (r:K)=(x:K)) (sy : (s:K)=(y:K)) :
    s^2=(curvePolynomial O).eval r := by
  apply Subtype.ext
  change PadicInt.Coe.ringHom (s^2)=PadicInt.Coe.ringHom ((curvePolynomial O).eval r)
  have e := congrArg (Rat.castHom K) h
  rw [map_pow,←eval₂_at_apply,eval₂_eq_eval_map,map_curve] at e
  rw [map_pow,←eval₂_at_apply,eval₂_eq_eval_map,map_curve]
  change (s:K)^2=(curvePolynomial K).eval (r:K)
  change (y:K)^2=(curvePolynomial K).eval (x:K) at e
  rwa [rx,sy]

theorem ExactAnchor43.ordinary_principal_factors (A : ExactAnchor43)
    {x y : ℚ} (h : y^2=(curvePolynomial ℚ).eval x) (yn : y≠0)
    {r s : O} (rx : (r:K)=(x:K)) (sy : (s:K)=(y:K)) (rs : reduce43 s=3)
    {m k : ℤ} {f : FunctionFieldˣ}
    (rel : A.ideal^k*toPrincipalIdeal Affine FunctionField f=(diskIdeal h yn)^m) :
    ∃ z : Affine, (f:FunctionField)=algebraMap Affine FunctionField z /
        algebraMap Affine FunctionField (A.denominator x m k) ∧
      ∃ u : BoundedDisk43ˣ,
        let S := A.ordinary.finiteDisk
        diskFrac43 (S.restrict z)/diskFrac43 (S.restrict (A.denominator x m k)) =
          diskFrac43 (u:BoundedDisk43)*
            ((diskFrac43 (diskFactor43 0))^k/(diskFrac43 (diskFactor43 (A.x-1)))^k)*
            ((diskFrac43 (diskFactor43 (r-1)))^m/(diskFrac43 (diskFactor43 0))^m) := by
  let S := A.ordinary.finiteDisk
  have ea : (mumford A.numerator.exact).map S.restrict=span (diskFactor43 (A.x-1)) := by
    rw [S.map_mumford]
    exact image_span A.ordinary_numerator_factor.1
  have sd : (mumford translatedSeed).map S.restrict=span (diskFactor43 0) := by
    rw [←integralTranslated_eq,S.map_mumford,translated_u_integral,translated_v_integral]
    apply image_span
    simpa only [S,OrdinaryChart.finiteDisk,map_zero,sub_zero] using (ordinary_denominator_factor A.ordinary).1
  have pp : (pointIdeal x y).map S.restrict=span (diskFactor43 (r-1)) := by
    rw [S.map_point rx sy]
    exact image_span (ordinary_point_factors A.ordinary (on_integral_model h rx sy) rs).1
  have cc : (pointIdeal 1 3).map S.restrict=span (diskFactor43 0) := by
    have i1 : ((1:O):K)=((1:ℚ):K) := by norm_num
    have i3 : ((3:O):K)=((3:ℚ):K) := by
      change PadicInt.Coe.ringHom (3:O)=(Rat.castHom K) (3:ℚ)
      rw [map_ofNat,map_ofNat]
    rw [S.map_point i1 i3]
    apply image_span
    simpa only [S,OrdinaryChart.finiteDisk,sub_self] using
      (ordinary_point_factors A.ordinary (on_integral_model center_curve i1 i3) (map_ofNat _ _)).1
  exact factor_principal A S h yn rel
    (denominator_nonzero A S A.ordinary.abscissa_ne_constant rx m k)
    (diskFactor43_ne_zero _) (diskFactor43_ne_zero _) (diskFactor43_ne_zero _)
    (diskFactor43_ne_zero _) ea sd pp cc

theorem ExactAnchor43.branch_principal_factors (A : ExactAnchor43)
    {x y : ℚ} (h : y^2=(curvePolynomial ℚ).eval x) (yn : y≠0)
    {r s : O} (rx : (r:K)=(x:K)) (sy : (s:K)=(y:K)) (rr : reduce43 r=1)
    {m k : ℤ} {f : FunctionFieldˣ}
    (rel : A.ideal^k*toPrincipalIdeal Affine FunctionField f=(diskIdeal h yn)^m) :
    ∃ z : Affine, (f:FunctionField)=algebraMap Affine FunctionField z /
        algebraMap Affine FunctionField (A.denominator x m k) ∧
      ∃ u : BoundedDisk43ˣ,
        let S := A.branch.finiteDisk
        diskFrac43 (S.restrict z)/diskFrac43 (S.restrict (A.denominator x m k)) =
          diskFrac43 (u:BoundedDisk43)*
            ((diskFrac43 (diskFactor43 0))^k/(diskFrac43 (diskFactor43 A.w))^k) := by
  let S := A.branch.finiteDisk
  have ea : (mumford A.numerator.exact).map S.restrict=span (diskFactor43 A.w) := by
    rw [S.map_mumford]
    exact image_span A.branch_numerator_factor
  have sd : (mumford translatedSeed).map S.restrict=span (diskFactor43 0) := by
    rw [←integralTranslated_eq,S.map_mumford,translated_u_integral,translated_v_integral]
    apply image_span
    simpa only [S,BranchChart.finiteDisk,map_zero,sub_zero] using branch_denominator_factor A.branch
  have away (a b : O) (ha : reduce43 a=1) :
      (Ideal.span {A.branch.x-PowerSeries.C a,T-PowerSeries.C b}:Ideal Series)=⊤ := by
    have U : IsUnit (A.branch.x-PowerSeries.C a) := by
      apply PowerSeries.isUnit_iff_constantCoeff.mpr
      apply unit_of_residue
      simp [A.branch.center,ha]
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) U
  have pp : (pointIdeal x y).map S.restrict=span 1 := by
    rw [S.map_point rx sy]
    change (Ideal.span {A.branch.x-PowerSeries.C r,T-PowerSeries.C s}:Ideal Series).map
      includeSeries43=_
    rw [away _ _ rr,Ideal.map_top]
    exact Ideal.span_singleton_one.symm
  have cc : (pointIdeal 1 3).map S.restrict=span 1 := by
    have i1 : ((1:O):K)=((1:ℚ):K) := by norm_num
    have i3 : ((3:O):K)=((3:ℚ):K) := by
      change PadicInt.Coe.ringHom (3:O)=(Rat.castHom K) (3:ℚ)
      rw [map_ofNat,map_ofNat]
    rw [S.map_point i1 i3]
    change (Ideal.span {A.branch.x-PowerSeries.C 1,T-PowerSeries.C 3}:Ideal Series).map
      includeSeries43=_
    rw [away _ _ (map_one _),Ideal.map_top]
    exact Ideal.span_singleton_one.symm
  obtain ⟨z,repr,u,fact⟩ := factor_principal A S h yn rel
    (denominator_nonzero A S A.branch.abscissa_ne_constant rx m k)
    (diskFactor43_ne_zero _) (diskFactor43_ne_zero _) one_ne_zero one_ne_zero ea sd pp cc
  exact ⟨z,repr,u,by simpa only [map_one,one_zpow,div_one,mul_one] using fact⟩

#print axioms ExactAnchor43.ordinary_principal_factors
#print axioms ExactAnchor43.branch_principal_factors

/-- Both disk restrictions use a single rational numerator and denominator. -/
theorem ExactAnchor43.principal_factors (A : ExactAnchor43)
    {x y : ℚ} (h : y^2=(curvePolynomial ℚ).eval x) (yn : y≠0)
    {r s : O} (rx : (r:K)=(x:K)) (sy : (s:K)=(y:K)) (rr : reduce43 r=1)
    (rs : reduce43 s=3) {m k : ℤ} {f : FunctionFieldˣ}
    (rel : A.ideal^k*toPrincipalIdeal Affine FunctionField f=(diskIdeal h yn)^m) :
    ∃ (z : Affine) (u v : BoundedDisk43ˣ),
      let d := A.denominator x m k
      let S := A.ordinary.finiteDisk
      let W := A.branch.finiteDisk
      (f:FunctionField)=algebraMap Affine FunctionField z/algebraMap Affine FunctionField d ∧
      diskFrac43 (S.restrict z)/diskFrac43 (S.restrict d) =
        diskFrac43 (u:BoundedDisk43)*
          ((diskFrac43 (diskFactor43 0))^k/(diskFrac43 (diskFactor43 (A.x-1)))^k)*
          ((diskFrac43 (diskFactor43 (r-1)))^m/(diskFrac43 (diskFactor43 0))^m) ∧
      diskFrac43 (W.restrict z)/diskFrac43 (W.restrict d) =
        diskFrac43 (v:BoundedDisk43)*
          ((diskFrac43 (diskFactor43 0))^k/(diskFrac43 (diskFactor43 A.w))^k) := by
  obtain ⟨z,repr,u,ord⟩ := A.ordinary_principal_factors h yn rx sy rs rel
  obtain ⟨z',rep',v,ram⟩ := A.branch_principal_factors h yn rx sy rr rel
  let d := algebraMap Affine FunctionField (A.denominator x m k)
  have dn : d≠0 := by
    intro w
    change (f:FunctionField)=algebraMap Affine FunctionField z/d at repr
    rw [w,div_zero] at repr
    exact f.ne_zero repr
  have E := congrArg (fun w : FunctionField => w*d) (repr.symm.trans rep')
  change (algebraMap Affine FunctionField z/d)*d=(algebraMap Affine FunctionField z'/d)*d at E
  rw [div_mul_cancel₀ _ dn,div_mul_cancel₀ _ dn] at E
  have same := (IsFractionRing.injective Affine FunctionField) E
  exact ⟨z,u,v,repr,ord,same.symm ▸ ram⟩

#print axioms ExactAnchor43.principal_factors

def OrdinaryChart.oppositeDisk (P : OrdinaryChart) : FiniteDisk43 :=
  ⟨1+T,-P.Y,by rw [neg_sq,P.equation]⟩

/-- The opposite ordinary sheet is regular for the same principal function.
All four affine ideals become units there, including coincident points. -/
theorem ExactAnchor43.opposite_principal_unit (A : ExactAnchor43)
    {x y : ℚ} (h : y^2=(curvePolynomial ℚ).eval x) (yn : y≠0)
    {r s : O} (rx : (r:K)=(x:K)) (sy : (s:K)=(y:K)) (rs : reduce43 s=3)
    {m k : ℤ} {f : FunctionFieldˣ}
    (rel : A.ideal^k*toPrincipalIdeal Affine FunctionField f=(diskIdeal h yn)^m)
    {z : Affine}
    (repr : (f:FunctionField)=algebraMap Affine FunctionField z/
      algebraMap Affine FunctionField (A.denominator x m k)) :
    let S := A.ordinary.oppositeDisk
    ∃ u : BoundedDisk43ˣ,
      diskFrac43 (S.restrict z)/diskFrac43 (S.restrict (A.denominator x m k)) =
        diskFrac43 (u:BoundedDisk43) := by
  intro S
  have ea : (mumford A.numerator.exact).map S.restrict=span 1 := by
    rw [S.map_mumford]
    change (Ideal.span {aeval (1+T) (A.numerator.u.map integral),
      -A.ordinary.Y-aeval (1+T) (A.numerator.v.map integral)}:Ideal Series).map includeSeries43=_
    rw [A.ordinary_numerator_factor.2,Ideal.map_top]
    exact Ideal.span_singleton_one.symm
  have sd : (mumford translatedSeed).map S.restrict=span 1 := by
    rw [←integralTranslated_eq,S.map_mumford,translated_u_integral,translated_v_integral]
    change (Ideal.span {aeval (1+T) (((X:O[X])-C 1)*X),
      -A.ordinary.Y-aeval (1+T) (C 3*X:O[X])}:Ideal Series).map includeSeries43=_
    rw [(ordinary_denominator_factor A.ordinary).2,Ideal.map_top]
    exact Ideal.span_singleton_one.symm
  have pp : (pointIdeal x y).map S.restrict=span 1 := by
    rw [S.map_point rx sy]
    change (Ideal.span {1+T-PowerSeries.C r,-A.ordinary.Y-PowerSeries.C s}:Ideal Series).map
      includeSeries43=_
    rw [(ordinary_point_factors A.ordinary (on_integral_model h rx sy) rs).2,
      Ideal.map_top]
    exact Ideal.span_singleton_one.symm
  have cc : (pointIdeal 1 3).map S.restrict=span 1 := by
    have i1 : ((1:O):K)=((1:ℚ):K) := by norm_num
    have i3 : ((3:O):K)=((3:ℚ):K) := by
      change PadicInt.Coe.ringHom (3:O)=(Rat.castHom K) (3:ℚ)
      rw [map_ofNat,map_ofNat]
    rw [S.map_point i1 i3]
    change (Ideal.span {1+T-PowerSeries.C 1,-A.ordinary.Y-PowerSeries.C 3}:Ideal Series).map
      includeSeries43=_
    rw [(ordinary_point_factors A.ordinary (on_integral_model center_curve i1 i3) (map_ofNat _ _)).2,
      Ideal.map_top]
    exact Ideal.span_singleton_one.symm
  have bn := denominator_nonzero A S A.ordinary.abscissa_ne_constant rx m k
  have dn : A.denominator x m k≠0 := by
    intro w
    exact bn (by rw [w,map_zero])
  have Eq := clear_principal_relation (chart_value A.numerator.exact) (chart_value translatedSeed)
    (ordinaryIdeal_value h yn) (ordinaryIdeal_value center_curve (by norm_num)) rel dn repr
  have E := congrArg (Ideal.map S.restrict) Eq
  simp only [Ideal.map_mul,Ideal.map_pow,Ideal.map_span,Set.image_singleton,ea,sd,pp,cc] at E
  obtain ⟨u,hu⟩ := factor_of_cleared bn one_ne_zero one_ne_zero one_ne_zero one_ne_zero m k E
  exact ⟨u,by simpa only [map_one,one_zpow,div_one,mul_one] using hu⟩

#print axioms ExactAnchor43.opposite_principal_unit


end
end MagicSquares.Witness.EdgeSieve.Edge01Abel
