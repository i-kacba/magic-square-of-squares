import MagicSquareResearch.MixedDescentNorm
import MagicSquareResearch.MixedKummerReal
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Norm.Transitivity

/-! The norm relation for the two coordinates of the mixed descent, including
the regularized value at the rational branch point. -/
namespace MagicSquareCenter.MixedKummerNorm

open Polynomial MixedQuarticOrder MixedKummerReal MixedDescentValuations
open scoped Classical
noncomputable section

/-- A norm of a polynomial in a primitive element is the corresponding
monic resultant. This applies also when the evaluated polynomial is zero. -/
theorem norm_aeval_resultant {F L : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [Algebra.IsSeparable F L]
    (pb : PowerBasis F L) (q : F[X]) :
    Algebra.norm F (aeval pb.gen q)=(minpoly F pb.gen).resultant q := by
  let E := AlgebraicClosure F
  let i := algebraMap F E
  let p := minpoly F pb.gen
  have pm : p.Monic := minpoly.monic pb.isIntegral_gen
  have sep : (p.map i).Separable := (separable_map _).mpr (Algebra.IsSeparable.isSeparable F pb.gen)
  apply i.injective
  change algebraMap F E (Algebra.norm F _) = i (p.resultant q)
  rw [Algebra.norm_eq_prod_embeddings F E,←resultant_map_map]
  rw [←natDegree_map_eq_of_injective i.injective p]
  rw [resultant_eq_prod_eval _ _ _ natDegree_map_le (IsAlgClosed.splits _),
    (pm.map i).leadingCoeff,one_pow,one_mul]
  let g : E → E := (q.map i).eval
  have A := Fintype.prod_equiv (pb.liftEquiv' (B:=E))
    (fun σ : L →ₐ[F] E => σ (aeval pb.gen q))
    (fun a => g a.val) (by
      intro σ
      rw [PowerBasis.liftEquiv'_apply_coe,←aeval_algHom_apply]
      exact (eval_map_algebraMap q _).symm)
  refine A.trans ?_
  rw [Finset.prod_mem_multiset _ _ g (fun _ => rfl),Finset.prod_eq_multiset_prod,
    Multiset.toFinset_val,Multiset.dedup_eq_self.mpr (nodup_roots sep)]

private theorem root_norm {F : Type*} [Field F] [PerfectField F] {p : F[X]}
    [Fact (Irreducible p)] (M : p.Monic) (q : F[X]) :
    Algebra.norm F (aeval (AdjoinRoot.root p) q)=p.resultant q := by
  let B := AdjoinRoot.powerBasis M.ne_zero
  let : FiniteDimensional F (AdjoinRoot p) := B.finite
  have H := norm_aeval_resultant B q
  exact H.trans (congrArg (fun g : F[X] => g.resultant q)
    (AdjoinRoot.minpoly_powerBasis_gen_of_monic M))

private theorem norm_abscissa {F : Type*} [Field F] {p : F[X]} [Fact (Irreducible p)]
    (M : p.Monic) : Algebra.norm F (AdjoinRoot.root p)=(-1:F)^p.natDegree*p.coeff 0 := by
  have H := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (AdjoinRoot.powerBasis M.ne_zero)
  exact H.trans (congrArg (fun g : F[X] => (-1:F)^p.natDegree*g.coeff 0)
    (AdjoinRoot.minpoly_powerBasis_gen_of_monic M))

/-- Reciprocity has positive sign because the branch polynomial has degree four. -/
theorem norm_reciprocity {f : ℚ[X]} [Fact (Irreducible f)] (M : f.Monic) :
    Algebra.norm ℚ (aeval theta f)=
    Algebra.norm ℚ (aeval (AdjoinRoot.root f) (poly ℚ)) := by
  calc
    _ = (poly ℚ).resultant f := root_norm (poly_monic ℚ) f
    _ = f.resultant (poly ℚ) := by
      rw [resultant_comm (poly ℚ) f]
      norm_num [poly_natDegree,pow_mul]
    _ = _ := (root_norm M (poly ℚ)).symm

/-- Contribution to the first coordinate of an irreducible monic factor.
The branch point at zero has regularized value D(0)=1. -/
def factorAlpha (f : ℚ[X]) : ℚ :=
  if f.coeff 0=0 then 1 else (-1:ℚ)^f.natDegree*f.coeff 0

def alpha (u : ℚ[X]) : ℚ :=
  ((UniqueFactorizationMonoid.normalizedFactors u).map factorAlpha).prod

private theorem factorAlpha_ne (f : ℚ[X]) : factorAlpha f≠0 := by
  unfold factorAlpha
  split_ifs with h
  · exact one_ne_zero
  · exact mul_ne_zero (pow_ne_zero _ (by decide)) h

private theorem single_factor {f v : ℚ[X]} (I : Irreducible f) (M : f.Monic)
    (divides : f ∣ curve ℚ-v^2) :
    IsSquare |factorAlpha f| ∧ IsSquare (factorAlpha f*Algebra.norm ℚ (aeval theta f)) := by
  let : Fact (Irreducible f) := ⟨I⟩
  let L := AdjoinRoot f
  let B := AdjoinRoot.powerBasis M.ne_zero
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := B.finite }
  let x : L := AdjoinRoot.root f
  let y : L := aeval x v
  have fx : aeval x f=0 := (AdjoinRoot.aeval_eq (f:=f) f).trans AdjoinRoot.mk_self
  obtain ⟨q,hq⟩ := divides
  have eqn : y^2=x*aeval x (poly ℚ) := by
    have H := congrArg (aeval x) hq
    exact (sub_eq_zero.mp (show x*aeval x (poly ℚ)-y^2=0 by
      simpa only [curve,map_sub,map_mul,map_pow,aeval_X,fx,zero_mul,y] using H)).symm
  have value : aeval x (poly ℚ)=quartic x := poly_eval₂ _ _
  have g : y^2=quintic x := by rw [eqn,value]; rfl
  have nx : Algebra.norm ℚ x=(-1:ℚ)^f.natDegree*f.coeff 0 := norm_abscissa M
  rw [norm_reciprocity M]
  change IsSquare |factorAlpha f| ∧ IsSquare (factorAlpha f*Algebra.norm ℚ (aeval x (poly ℚ)))
  by_cases z : x=0
  · have zero : f.coeff 0=0 := by
      rw [z,Algebra.norm_zero] at nx
      exact (mul_eq_zero.mp nx.symm).resolve_left (pow_ne_zero _ (by decide))
    rw [value,z]
    simp [factorAlpha,zero,quartic]
  · have nonzero : f.coeff 0≠0 := by
      intro h
      rw [h,mul_zero] at nx
      exact (Algebra.norm_ne_zero_iff.mpr z) nx
    rw [factorAlpha,if_neg nonzero,←nx]
    refine ⟨closed_point_abscissa g,(isSquare_iff_exists_sq _).mpr ⟨Algebra.norm ℚ y,?_⟩⟩
    rw [←map_mul,←eqn,map_pow]

/-- Product of the regularized first coordinate and the actual field norm
of the signed Mumford evaluation. Factors are counted with multiplicity. -/
theorem mumford_norm_relation {u v : ℚ[X]} (M : u.Monic) (D : u ∣ curve ℚ-v^2) :
    alpha u≠0 ∧ IsSquare |alpha u| ∧
      IsSquare (alpha u*Algebra.norm ℚ (mumfordValue u)) := by
  classical
  let factors := UniqueFactorizationMonoid.normalizedFactors u
  have F : factors.prod=u := by
    simpa [factors,M.leadingCoeff] using leadingCoeff_mul_prod_normalizedFactors u
  have piece (f : ℚ[X]) (hf : f∈factors) : IsSquare |factorAlpha f| ∧
      IsSquare (factorAlpha f*Algebra.norm ℚ (aeval theta f)) := by
    obtain ⟨I,H,div⟩ := (Polynomial.mem_normalizedFactors_iff M.ne_zero).mp hf
    exact single_factor I H (div.trans D)
  have product (s : Multiset ℚ[X]) (sub : ∀ f ∈ s, f∈factors) :
      let a := (s.map factorAlpha).prod
      a≠0 ∧ IsSquare |a| ∧ IsSquare (a*Algebra.norm ℚ (aeval theta s.prod)) := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons f s ih =>
      obtain ⟨n,A,B⟩ := ih (fun q hq => sub q (Multiset.mem_cons_of_mem hq))
      obtain ⟨U,V⟩ := piece f (sub f (Multiset.mem_cons_self _ _))
      simp only [Multiset.map_cons,Multiset.prod_cons,map_mul,abs_mul]
      refine ⟨mul_ne_zero (factorAlpha_ne f) n,U.mul A,?_⟩
      rw [mul_mul_mul_comm (factorAlpha f) _ (Algebra.norm ℚ (aeval theta f)) _]
      exact V.mul B
  have H := product factors (fun _ h => h)
  dsimp only at H
  rw [F] at H
  have sign : Algebra.norm ℚ (-1:K)=1 := by
    rw [show (-1:K)=algebraMap ℚ K (-1) by simp,Algebra.norm_algebraMap,MixedQuarticOrder.degree]
    norm_num
  simpa only [alpha,factors,mumfordValue_eq_aeval,map_mul,map_pow,sign,one_pow,one_mul] using H

theorem mumford_abs_norm_square {u v : ℚ[X]} (M : u.Monic) (D : u ∣ curve ℚ-v^2) :
    IsSquare |Algebra.norm ℚ (mumfordValue u)| := by
  obtain ⟨n,A,B⟩ := mumford_norm_relation M D
  obtain ⟨s,S⟩ := B.exists_sq
  have H : IsSquare |alpha u*Algebra.norm ℚ (mumfordValue u)| :=
    (isSquare_iff_exists_sq _).mpr ⟨|s|,by rw [S,abs_pow]⟩
  rw [abs_mul] at H
  simpa [abs_ne_zero.mpr n] using H.div A

#print axioms mumford_norm_relation
#print axioms mumford_abs_norm_square
end
end MagicSquareCenter.MixedKummerNorm
