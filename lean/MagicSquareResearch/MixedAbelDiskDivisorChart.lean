import MagicSquareResearch.MixedAbelDiskDivisorPoint
import MagicSquareResearch.MixedAbelRelation
import MagicSquareResearch.MixedAbelSpecializationCharts

/-! The restrictions of the rational Mumford ideals to the finite disks. -/
namespace MagicSquareCenter.MixedAbelDiskDivisor

open Polynomial MixedCantorLog MixedAbelKernel
open MixedCantorGeometry (Affine mumford)
open MixedAbelRelation (pointChart)
open scoped PowerSeries
noncomputable section

local instance primeSevenAtDivisorChart : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "K" => ℚ_[7]
local notation "T" => (PowerSeries.X : Series)

structure FiniteChart where
  x : Series
  y : Series
  equation : y^2=aeval x g

def ordinaryChart {P : DiskPair} (S : SeriesAt P) : FiniteChart :=
  ⟨PowerSeries.C P.xOrd+T,S.yOrd,S.ordEquation⟩

def branchChart {P : DiskPair} (S : SeriesAt P) : FiniteChart :=
  ⟨S.xBranch,PowerSeries.C P.yBranch+T,S.branchEquation⟩

theorem g_eq_zeroPolynomial : g=MixedChabautyDisk.zeroPolynomial O := by
  apply Polynomial.funext
  intro x
  simp only [eval_g,model,MixedChabautyDisk.zeroPolynomial,
    eval_mul,eval_add,eval_sub,eval_X,eval_pow,eval_ofNat,eval_one]
  ring

def zeroChart (t : Series)
    (ht : aeval t (MixedChabautyDisk.zeroPolynomial O)=T^2) : FiniteChart :=
  ⟨t,T,by simpa only [←g_eq_zeroPolynomial] using ht.symm⟩

def evalIn (x : Series) : ℚ[X] →+* Disk :=
  eval₂RingHom rationalScalar (includeSeries x)

theorem eval_k (x : Series) (F : ℚ[X]) :
    evalIn x F=(F.map (Rat.castHom K)).eval₂ scalar (includeSeries x) := by
  change F.eval₂ (scalar.comp (Rat.castHom K)) (includeSeries x)=_
  rw [eval₂_map]

theorem eval_o (x : Series) (F : O[X]) :
    (F.map PadicInt.Coe.ringHom).eval₂ scalar (includeSeries x)=includeSeries (aeval x F) := by
  rw [eval₂_map,aeval_def,hom_eval₂]
  congr 1
  apply RingHom.ext
  intro z
  exact scalar_integral z

theorem eval_curve (x : Series) : evalIn x curve=includeSeries (aeval x g) := by
  rw [eval_k,←eval_o]
  congr 1
  simp only [curve,g,MixedAbelSpecialization.map_poly,List.map_cons,List.map_nil,
    map_ofNat,map_one,map_zero,map_neg]

def restrictFinite (S : FiniteChart) : Affine →+* Disk :=
  letI : Algebra ℚ[X] Disk := (evalIn S.x).toAlgebra
  (QuadraticAlgebra.lift (R:=ℚ[X]) (a:=curve) (b:=0)
    ⟨includeSeries S.y,by
      change includeSeries S.y*includeSeries S.y=
        evalIn S.x curve*1+evalIn S.x 0*includeSeries S.y
      rw [mul_one,map_zero,zero_mul,add_zero,←map_mul,←pow_two,S.equation,eval_curve]⟩).toRingHom

@[simp] theorem restrictFinite_base (S : FiniteChart) (p : ℚ[X]) :
    restrictFinite S (MixedCantorGeometry.base p)=evalIn S.x p := by
  let : Algebra ℚ[X] Disk := (evalIn S.x).toAlgebra
  unfold restrictFinite
  exact AlgHom.commutes _ p

@[simp] theorem restrictFinite_Y (S : FiniteChart) :
    restrictFinite S MixedCantorGeometry.Y=includeSeries S.y := by
  change (evalIn S.x 0)*1+(evalIn S.x 1)*includeSeries S.y=includeSeries S.y
  simp

private theorem map_mumford (S : FiniteChart) (A : Chart) :
    (mumford A).map (restrictFinite S)=
      Ideal.span {evalIn S.x A.u,includeSeries S.y-evalIn S.x A.v} := by
  simp only [mumford,Ideal.map_span,Set.image_pair,restrictFinite_base,restrictFinite_Y,map_sub]

theorem map_rational_point (S : FiniteChart) (a b : ℚ) :
    (mumford (pointChart a b)).map (restrictFinite S)=
      Ideal.span {includeSeries S.x-rationalScalar a,includeSeries S.y-rationalScalar b} := by
  rw [map_mumford]
  simp only [pointChart,evalIn,map_sub,show ∀ x : Series, 
    eval₂RingHom rationalScalar (includeSeries x) X=includeSeries x from fun x => eval₂_X _ _,
    show ∀ (x : Series) (q : ℚ),
    eval₂RingHom rationalScalar (includeSeries x) (C q)=rationalScalar q from fun x q => eval₂_C _ _]

theorem rationalScalar_apply (r : ℚ) : rationalScalar r=scalar (r:K) := rfl

theorem map_integral_point (S : FiniteChart) {r s : ℚ} {a b : O}
    (ha : (a:K)=(r:K)) (hb : (b:K)=(s:K)) :
    (mumford (pointChart r s)).map (restrictFinite S)=localPointIdeal S.x S.y a b := by
  rw [map_rational_point]
  simp only [localPointIdeal,map_sub,rationalScalar_apply,←ha,←hb,scalar_integral]

private theorem solar {a : O} {x : Series}
    (h : residue7 x.constantCoeff≠residue7 a) : IsUnit (x-PowerSeries.C a) := by
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  apply unit_of_residue
  simpa only [map_sub,PowerSeries.constantCoeff_C,sub_ne_zero] using h

private theorem span_mul_unit {a b k : Disk} (u : IsUnit k) :
    (Ideal.span {a*k,b}:Ideal Disk)=Ideal.span {a,b} := by
  have E : (Ideal.span {a*k}:Ideal Disk)=Ideal.span {a} := by
    rw [←Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_eq_top.mpr u,Ideal.mul_top]
  rw [←Set.singleton_union,Ideal.span_union,E,←Ideal.span_union,Set.singleton_union]

private theorem chart_generators (S : FiniteChart) (P : DiskPair) {A : Chart}
    (U : evalIn S.x A.u=includeSeries ((S.x-PowerSeries.C P.xOrd)*(S.x-PowerSeries.C P.xBranch)))
    (d c : O) (V : evalIn S.x A.v=includeSeries (PowerSeries.C d*S.x+PowerSeries.C c))
    (Hord : d*P.xOrd+c=P.yOrd) (B : d*P.xBranch+c=P.yBranch) :
    ((residue7 S.x.constantCoeff≠4) → (mumford A).map (restrictFinite S)=
      localPointIdeal S.x S.y P.xBranch P.yBranch) ∧
    ((residue7 S.x.constantCoeff≠2) → (mumford A).map (restrictFinite S)=
      localPointIdeal S.x S.y P.xOrd P.yOrd) := by
  let j := includeSeries
  have one {a b k : O} (h : d*a+c=b) (U' : IsUnit (S.x-PowerSeries.C k))
      (E : evalIn S.x A.u=j ((S.x-PowerSeries.C a)*(S.x-PowerSeries.C k))) :
      (mumford A).map (restrictFinite S)=localPointIdeal S.x S.y a b := by
    have H : S.y-(PowerSeries.C d*S.x+PowerSeries.C c)=
        (S.y-PowerSeries.C b)+(S.x-PowerSeries.C a)*(-PowerSeries.C d) := by
      have hh := congrArg (PowerSeries.C (R:=O)) h
      simp only [map_add,map_mul] at hh
      linear_combination -hh
    rw [map_mumford,E,V]
    change Ideal.span {j ((S.x-PowerSeries.C a)*(S.x-PowerSeries.C k)),
      j S.y-j (PowerSeries.C d*S.x+PowerSeries.C c)}=_
    rw [map_mul,span_mul_unit (U'.map j),←map_sub,H,map_add,map_mul,
      Ideal.span_pair_add_left_mul]
    rfl
  refine ⟨fun h => one B (solar (a:=P.xOrd) (x:=S.x) (by rwa [P.xOrd_mod])) ?_,
    fun h => one Hord (solar (a:=P.xBranch) (x:=S.x) (by rwa [P.xBranch_mod])) U⟩
  simpa only [mul_comm (S.x-PowerSeries.C P.xOrd) (S.x-PowerSeries.C P.xBranch)] using U

private theorem lifted_generators (S : FiniteChart) {A : Chart} {x₄ y₄ x₂ y₂ : ZMod 49}
    (P : LocalPair A x₄ y₄ x₂ y₂)
    (xo : (ZMod.cast x₄ : ZMod 7)=4) (yo : (ZMod.cast y₄ : ZMod 7)=2)
    (xb : (ZMod.cast x₂ : ZMod 7)=2) (yb : (ZMod.cast y₂ : ZMod 7)=0) :
    evalIn S.x A.u=includeSeries ((S.x-PowerSeries.C P.xOrd)*(S.x-PowerSeries.C P.xBranch)) ∧
      evalIn S.x A.v=includeSeries (PowerSeries.C P.d*S.x+PowerSeries.C P.c) := by
  have U : (poly [P.a,P.b,1]).map PadicInt.Coe.ringHom =
      poly [(P.a:K),(P.b:K),1] := by simp [MixedAbelSpecialization.map_poly]; rfl
  have V : (poly [P.c,P.d]).map PadicInt.Coe.ringHom =
      poly [(P.c:K),(P.d:K)] := by simp [MixedAbelSpecialization.map_poly]; rfl
  have ⟨pa,pb,_,_⟩ := local_coefficients P xo yo xb yb
  change P.xOrd*P.xBranch=P.a at pa
  change -(P.xOrd+P.xBranch)=P.b at pb
  constructor
  · rw [eval_k,P.u_chart,←U,eval_o,←pa,←pb]
    congr 1
    simp [poly]
    ring
  · rw [eval_k,P.v_chart,←V,eval_o]
    congr 1
    simp [poly]
    ring

theorem map_lifted_chart (S : FiniteChart) {A : Chart} {x₄ y₄ x₂ y₂ : ZMod 49}
    (P : LocalPair A x₄ y₄ x₂ y₂)
    (xo : (ZMod.cast x₄ : ZMod 7)=4) (yo : (ZMod.cast y₄ : ZMod 7)=2)
    (xb : (ZMod.cast x₂ : ZMod 7)=2) (yb : (ZMod.cast y₂ : ZMod 7)=0) :
    ((residue7 S.x.constantCoeff≠4) →
      (mumford A).map (restrictFinite S)=localPointIdeal S.x S.y P.xBranch (P.d*P.xBranch+P.c)) ∧
    ((residue7 S.x.constantCoeff≠2) →
      (mumford A).map (restrictFinite S)=localPointIdeal S.x S.y P.xOrd (P.d*P.xOrd+P.c)) := by
  obtain ⟨U,V⟩ := lifted_generators S P xo yo xb yb
  exact chart_generators S (pairOfLocal P xo yo xb yb) U P.d P.c V rfl rfl

theorem map_lifted_chart_away (S : FiniteChart) {A : Chart} {x₄ y₄ x₂ y₂ : ZMod 49}
    (P : LocalPair A x₄ y₄ x₂ y₂)
    (xo : (ZMod.cast x₄ : ZMod 7)=4) (yo : (ZMod.cast y₄ : ZMod 7)=2)
    (xb : (ZMod.cast x₂ : ZMod 7)=2) (yb : (ZMod.cast y₂ : ZMod 7)=0)
    (o : residue7 S.x.constantCoeff≠4) (b : residue7 S.x.constantCoeff≠2) :
    (mumford A).map (restrictFinite S)=⊤ := by
  rw [(map_lifted_chart S P xo yo xb yb).1 o]
  apply point_ideal_away_x
  have H : residue7 P.xBranch=2 := by rw [←residue_compatible,P.xBranch_residue,xb]
  rwa [H]

/-- Restrict either anchor chart to the disk of the ordinary anchor point. -/
theorem ordinary_anchor_factor {P : DiskPair} (S : SeriesAt P)
    {A : Chart} {x₄ y₄ x₂ y₂ : ZMod 49} (Q : LocalPair A x₄ y₄ x₂ y₂)
    (xo : (ZMod.cast x₄ : ZMod 7)=4) (yo : (ZMod.cast y₄ : ZMod 7)=2)
    (xb : (ZMod.cast x₂ : ZMod 7)=2) (yb : (ZMod.cast y₂ : ZMod 7)=0) :
    (mumford A).map (restrictFinite (ordinaryChart S))=scalarIdeal (factor (Q.xOrd-P.xOrd)) := by
  have E : residue7 (ordinaryChart S).x.constantCoeff=4 := by
    simpa [ordinaryChart] using P.xOrd_mod
  rw [(map_lifted_chart (ordinaryChart S) Q xo yo xb yb).2 (by rw [E]; decide)]
  apply ordinary_point_ideal S.ordEquation
  · exact Q.onCurveOrd.trans (eval_g _).symm
  · apply unit_of_residue
    rw [map_add,S.yOrd_center,P.yOrd_mod,←residue_compatible,Q.yOrd_residue,yo]
    decide
  · change PowerSeries.C P.xOrd+T-PowerSeries.C Q.xOrd=T-PowerSeries.C (Q.xOrd-P.xOrd)
    rw [map_sub]
    ring

/-- Restrict either anchor chart to the disk of the branch anchor point. -/
theorem branch_anchor_factor {P : DiskPair} (S : SeriesAt P)
    {A : Chart} {x₄ y₄ x₂ y₂ : ZMod 49} (Q : LocalPair A x₄ y₄ x₂ y₂)
    (xo : (ZMod.cast x₄ : ZMod 7)=4) (yo : (ZMod.cast y₄ : ZMod 7)=2)
    (xb : (ZMod.cast x₂ : ZMod 7)=2) (yb : (ZMod.cast y₂ : ZMod 7)=0) :
    (mumford A).map (restrictFinite (branchChart S))=
      scalarIdeal (factor ((Q.d*Q.xBranch+Q.c)-P.yBranch)) := by
  have E : residue7 (branchChart S).x.constantCoeff=2 := by
    simpa [branchChart,S.xBranch_center] using P.xBranch_mod
  have B : residue7 Q.xBranch=2 := by rwa [←residue_compatible,Q.xBranch_residue]
  rw [(map_lifted_chart (branchChart S) Q xo yo xb yb).1 (by rw [E]; decide)]
  apply branch_point_ideal S.branchEquation
  · exact Q.onCurveBranch.trans (eval_g _).symm
  · change residue7 (branchChart S).x.constantCoeff=residue7 Q.xBranch
    exact E.trans B.symm
  · apply unit_of_residue
    rw [eval_g_derivative,residue_derivative,B,ordinary_and_branch.2]
    decide
  · change PowerSeries.C P.yBranch+T-PowerSeries.C (Q.d*Q.xBranch+Q.c)=_
    rw [map_sub]
    ring

#print axioms map_integral_point
#print axioms map_lifted_chart_away
#print axioms ordinary_anchor_factor
#print axioms branch_anchor_factor
end
end MagicSquareCenter.MixedAbelDiskDivisor
