import MagicSquareResearch.Edge01AbelTraceSupport43
import MagicSquareResearch.Edge01AbelInfinityResidue

/-! The monic support is the denominator of the same scaled rational function. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel.Fibre.Annular

open Polynomial Cantor Edge01SquareDisk
open MagicSquareCenter.MixedAbelGlobalResidue (pRat)
open scoped PowerSeries
noncomputable section

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local notation "O" => ℤ_[43]
local notation "K" => ℚ_[43]
local notation "F" => DiskField43

def scalePolynomialHom : ℚ[X] →+* K[X] :=
  (compRingHom (C (4620:K)⁻¹*X)).comp (mapRingHom (Rat.castHom K))

theorem scalePolynomial_apply (p : ℚ[X]) : scalePolynomialHom p=scaledPolynomial K p := rfl

private theorem scale_linear (a : K) :
    (X-C a).comp (C (4620:K)⁻¹*X)=C (4620:K)⁻¹*(X-C (4620*a)) := by
  rw [sub_comp,C_comp,X_comp,mul_sub,←map_mul]
  have h : (4620:K)⁻¹*(4620*a)=a := by rw [←mul_assoc,inv_mul_cancel₀ (by norm_num),one_mul]
  rw [h]

theorem scaled_support (A : ExactAnchor43) {x : ℚ} {t : O} (ht : (t:K)=(x:K)) :
    scalePolynomialHom (anchorSupport A.numerator.exact.u translatedSeed.u x)=
      (C (4620:K)⁻¹)^6*traceSupport A t := by
  have E : A.numerator.exact.u.map (Rat.castHom K)=(X-C (A.x:K))*(X-C (A.z:K)) := by
    change (A.numerator.u.map rational).map (Rat.castHom K)=_
    rw [Polynomial.map_map,show (Rat.castHom K).comp rational=PadicInt.Coe.ringHom.comp Cantor.integral from rfl,
      ←Polynomial.map_map,A.split]
    simp only [Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
    rfl
  change ((anchorSupport A.numerator.exact.u translatedSeed.u x).map (Rat.castHom K)).comp _ = _
  unfold anchorSupport
  simp only [Polynomial.map_mul,E,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
  have tK : (Rat.castHom K) x=(t:K) := ht.symm
  have oneK : (Rat.castHom K) 1=1 := map_one _
  have T : (translatedSeed.u.map (Rat.castHom K))=(X-C (1:K))*(X-C (0:K)) := by
    have H : translatedSeed.u=(X-C (1:ℚ))*(X-C 0) := by
      change ((X:ℚ[X])*(X-C 1))=_
      simp
      ring
    rw [H]
    simp only [Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,oneK,map_zero (Rat.castHom K)]
  rw [T,tK,oneK]
  simp only [mul_comp,scale_linear]
  have prod : traceSupport A t=(X-C (4620*(A.x:K)))*((X-C (4620*(A.z:K)))*
      ((X-C (4620*((1:O):K)))*((X-C (4620*((0:O):K)))*((X-C (4620*(t:K)))*
      ((X-C (4620*((1:O):K)))*1))))) := rfl
  rw [prod]
  simp only [PadicInt.coe_one,PadicInt.coe_zero,mul_one,mul_zero,map_zero,sub_zero]
  ring

def scaledBoundedEval (S : FiniteDisk43) : K[X] →+* BoundedDisk43 :=
  eval₂RingHom diskScalar43 (diskScalar43 4620*includeSeries43 S.x)

theorem scaled_eval (S : FiniteDisk43) (p : ℚ[X]) :
    scaledBoundedEval S (scalePolynomialHom p)=S.restrict (Edge01Abel.base p) := by
  rw [S.restrict_base]
  change ((p.map (Rat.castHom K)).comp (C (4620:K)⁻¹*X)).eval₂ diskScalar43
    (diskScalar43 4620*includeSeries43 S.x)=p.eval₂ rationalScalar43 (includeSeries43 S.x)
  rw [eval₂_comp,eval₂_map]
  simp only [eval₂_mul,eval₂_C,eval₂_X,←mul_assoc,←map_mul,inv_mul_cancel₀ (by norm_num : (4620:K)≠0),
    map_one,one_mul,rationalScalar43]

def scaledOrdinate (S : FiniteDisk43) : BoundedDisk43 :=
  (diskScalar43 (4620:K))^2*includeSeries43 S.y

theorem scaled_bounded_curve (S : FiniteDisk43) :
    (scaledOrdinate S)^2=scaledBoundedEval S (monicModel K) := by
  let xt := includeSeries43 S.x
  have H := scaled_model xt
  have A : (monicModel BoundedDisk43).eval (4620*xt)=scaledBoundedEval S (monicModel K) := by
    simp [scaledBoundedEval,monicModel,xt,eval₂_mul,eval₂_pow,eval₂_sub,eval₂_X,map_ofNat]
  have B : (curvePolynomial BoundedDisk43).eval xt=includeSeries43 (aeval S.x (curvePolynomial O)) := by
    simp only [curvePolynomial,map_mul,map_sub,map_pow,aeval_X,map_ofNat,eval_mul,eval_sub,eval_pow,eval_X,eval_ofNat,xt]
  rw [A,B,←S.equation,map_pow] at H
  rw [scaledOrdinate,map_ofNat,mul_pow,←pow_mul]
  exact H.symm

theorem scaled_eval_annular (S : FiniteDisk43) {r : Radius} (rs : r.val<1) (p : K[X]) :
    disk rs (scaledBoundedEval S p)=p.eval₂ scalar (scaledAbscissa rs S.x) := by
  change disk rs (p.eval₂ diskScalar43 (diskScalar43 (4620:K)*includeSeries43 S.x))=_
  rw [hom_eval₂,map_mul,disk_scalar,disk_series]
  have E : (disk rs).comp diskScalar43=scalar := RingHom.ext (disk_scalar rs)
  rw [E,scaledAbscissa]

instance {r : Radius} : Nontrivial (Series r) := by
  refine ⟨⟨0,1,?_⟩⟩
  intro E
  have H := congrArg (fun a : Series r => a.coeff 0) E
  exact zero_ne_one (by simpa only [zero_coeff,one_coeff,if_true] using H)

def scaledDiskEval (S : FiniteDisk43) {q : K[X]} {r : Radius} (rs : r.val<1)
    (uq : IsUnit (q.eval₂ scalar (scaledAbscissa rs S.x))) : TraceAway q →+* F :=
  IsLocalization.Away.lift q (g:=diskFrac43.comp (scaledBoundedEval S)) (by
    apply isUnit_iff_ne_zero.mpr
    intro E
    have H := (IsFractionRing.injective BoundedDisk43 F) (E.trans (map_zero diskFrac43).symm)
    have N := congrArg (disk rs) H
    change disk rs (scaledBoundedEval S q)=disk rs 0 at N
    rw [scaled_eval_annular,map_zero] at N
    exact uq.ne_zero N)

@[simp] theorem scaledDiskEval_poly (S : FiniteDisk43) {q : K[X]} {r : Radius} (rs : r.val<1)
    (uq : IsUnit (q.eval₂ scalar (scaledAbscissa rs S.x))) (p : K[X]) :
    scaledDiskEval S rs uq (tracePoly q p)=diskFrac43 (scaledBoundedEval S p) :=
  IsLocalization.Away.lift_eq _ _ _

theorem scaled_eval_rep (S : FiniteDisk43) {q : K[X]} {r : Radius} (rs : r.val<1)
    (uq : IsUnit (q.eval₂ scalar (scaledAbscissa rs S.x))) (u : TraceAway q) :
    Rep rs (scaledDiskEval S rs uq u) (traceAnnular (scaledAbscissa rs S.x) uq u) := by
  obtain ⟨j,p,hp⟩ := IsLocalization.Away.surj q u
  change u*(tracePoly q q)^j=tracePoly q p at hp
  let b := scaledBoundedEval S q
  have U : IsUnit (disk rs b) := scaled_eval_annular S rs q ▸ uq
  have bn : b≠0 := by
    intro E
    exact U.ne_zero (by rw [E,map_zero])
  refine ⟨scaledBoundedEval S p,b^j,pow_ne_zero _ bn,by rw [map_pow]; exact U.pow j,?_,?_⟩
  · have E := congrArg (scaledDiskEval S rs uq) hp
    simpa only [map_mul,map_pow,scaledDiskEval_poly,b] using E
  · have E := congrArg (traceAnnular (scaledAbscissa rs S.x) uq) hp
    simpa only [map_mul,map_pow,traceAnnular_poly,scaled_eval_annular,b] using E

#print axioms scaled_support
#print axioms scaled_bounded_curve
#print axioms scaled_eval_rep

end
end MagicSquares.Witness.EdgeSieve.Edge01Abel.Fibre.Annular
