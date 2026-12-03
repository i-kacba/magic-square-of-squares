import MagicSquareResearch.MixedAbelTraceSupportPair
import MagicSquareResearch.MixedCantorLogPadic
import MagicSquareResearch.MixedQuarticOrderField

/-! The finite trace denominator already splits over the seven-adics. -/
namespace MagicSquareCenter.MixedAbelTraceSupport

open Polynomial MixedCantorLog MixedCantorGeometry MixedAbelRelation MixedAbelGlobalResidue
open MixedAbelSpecialization (modelPolynomial)
open scoped LaurentSeries Classical BigOperators

noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "K" => ℚ_[7]

/-- The two Hensel roots already present in the chart split its abscissa. -/
theorem localPair_factorization {A : Chart} {r a s b : ZMod 49}
    (P : LocalPair A r a s b) (V : Valid A) (distinct : r ≠ s) :
    A.u.map (Rat.castHom K) = (X-C (P.xOrd:K))*(X-C (P.xBranch:K)) := by
  let u := A.u.map (Rat.castHom K)
  let x := (P.xOrd:K)
  let z := (P.xBranch:K)
  have xz : x≠z := by
    intro E
    apply distinct
    have H := congrArg residue49 (Subtype.ext E : P.xOrd=P.xBranch)
    simpa only [P.xOrd_residue,P.xBranch_residue] using H
  have roots (t : ℤ_[7]) (ht : t^2+P.b*t+P.a=0) : u.IsRoot (t:K) := by
    have E := congrArg PadicInt.Coe.ringHom ht
    simp only [map_add,map_mul,map_pow,map_zero] at E
    change (t:K)^2+(P.b:K)*(t:K)+(P.a:K)=0 at E
    change (A.u.map (Rat.castHom K)).eval (t:K)=0
    rw [P.u_chart]
    simp only [poly,eval_add,eval_mul,eval_C,eval_X,mul_zero,add_zero]
    linear_combination E
  have cop : IsCoprime (X-C x : K[X]) (X-C z) := by
    refine ⟨C (z-x)⁻¹,C (-(z-x)⁻¹),?_⟩
    apply Polynomial.funext
    intro t
    simp only [eval_add,eval_mul,eval_C,eval_sub,eval_X,eval_one]
    field_simp [sub_ne_zero.mpr xz.symm]
    ring
  have D := cop.mul_dvd (dvd_iff_isRoot.mpr (roots _ P.rootOrd))
    (dvd_iff_isRoot.mpr (roots _ P.rootBranch))
  have deg : u.natDegree ≤ ((X-C x)*(X-C z)).natDegree := by
    rw [(monic_X_sub_C x).natDegree_mul (monic_X_sub_C z),natDegree_X_sub_C,natDegree_X_sub_C]
    exact (natDegree_map_le (p:=A.u) (f:=Rat.castHom K)).trans V.2.2.1
  exact (eq_of_monic_of_dvd_of_natDegree_le ((monic_X_sub_C x).mul (monic_X_sub_C z))
    (V.1.map _) D deg)

theorem supportOver_splits_seven (x : ℚ) : (supportOver K x).Splits := by
  obtain ⟨P⟩ := seed_pair
  obtain ⟨Q⟩ := eleven_pair
  have L (r : K) : (X-C r : K[X]).Splits :=
    Splits.of_natDegree_le_one (by rw [natDegree_X_sub_C])
  have E : (eleven.u.map (Rat.castHom K)).Splits := by
    rw [localPair_factorization Q eleven_valid (by decide)]
    exact (L _).mul (L _)
  have S : (seed.u.map (Rat.castHom K)).Splits := by
    rw [localPair_factorization P seed_valid (by decide)]
    exact (L _).mul (L _)
  have SX : (X:K[X]).Splits := by simpa only [pow_one] using (Splits.X_pow (R:=K) 1)
  simpa only [supportOver,supportPolynomial,Polynomial.map_mul,Polynomial.map_X,Polynomial.map_sub,
    Polynomial.map_C] using ((E.mul S).mul (L ((Rat.castHom K) x))).mul SX

/-- The support is the union of the four anchor abscissae, the tested point,
and the zero center. Coincident abscissae occur only once in the finset. -/
theorem mem_supportOver_seven_iff (P : LocalPair seed 32 16 23 14)
    (Q : LocalPair eleven 39 44 23 7) (x : ℚ) (a : K) :
    a ∈ (supportOver K x).roots.toFinset ↔
      a=(Q.xOrd:K) ∨ a=(Q.xBranch:K) ∨ a=(P.xOrd:K) ∨ a=(P.xBranch:K) ∨ a=(x:K) ∨ a=0 := by
  rw [Multiset.mem_toFinset,mem_roots (supportOver_monic x).ne_zero,IsRoot.def,
    supportOver_eval_zero,localPair_factorization Q eleven_valid (by decide),
    localPair_factorization P seed_valid (by decide)]
  simp [mul_eq_zero,sub_eq_zero,or_assoc]

theorem localPair_ordinates_nonzero {A : Chart} {r a s b : ZMod 49}
    (P : LocalPair A r a s b) (ha : a≠0) (hb : b≠0) :
    (((P.d*P.xOrd+P.c : ℤ_[7]):K) ≠ 0) ∧ (((P.d*P.xBranch+P.c : ℤ_[7]):K) ≠ 0) := by
  have H {v : ℤ_[7]} {w : ZMod 49} (eq : residue49 v=w) (nz : w≠0) : (v:K)≠0 := by
    intro E
    apply nz
    have V : v=0 := Subtype.ext E
    rw [←eq,V,map_zero]
  exact ⟨H P.yOrd_residue ha,H P.yBranch_residue hb⟩

/-- A tested rational point above a nonzero abscissa has two distinct sheets. -/
theorem tested_ordinate_nonzero {x y : ℚ} (h : y^2=x*MixedPairHalf.D x) (hx : x≠0) :
    (y:K)≠0 := by
  suffices yn : y≠0 by exact_mod_cast yn
  intro yz
  rw [yz,zero_pow (by decide : (2:ℕ)≠0)] at h
  have E := (mul_eq_zero.mp h.symm).resolve_left hx
  have N : (MixedQuarticOrder.poly ℚ).natDegree≠1 := by rw [MixedQuarticOrder.poly_natDegree]; decide
  apply MixedQuarticOrder.poly_irreducible.not_isRoot_of_natDegree_ne_one N
  change (MixedQuarticOrder.poly ℚ).eval x=0
  unfold MixedQuarticOrder.poly MixedPairHalf.D at *
  simpa only [eval_sub,eval_add,eval_mul,eval_pow,eval_C,eval_X] using E

theorem logApprox_trace_splits_seven {x y : ℚ} (h : y^2=x*MixedPairHalf.D x)
    (atZero : Bool) (m n : ℤ) (f : (FractionRing Affine)ˣ)
    (rel : anchor^n*toPrincipalIdeal Affine (FractionRing Affine) f=(diskDivisor h atZero)^m)
    (c : Kˣ) (N : ℕ) (A : K[X]) :
    ((logApprox (f : FractionRing Affine) c N).im*pRat A).denom.Splits := by
  obtain ⟨k,D⟩ := logApprox_trace_denom h atZero m n f rel c N A
  exact ((supportOver_splits_seven x).pow k).of_dvd
    (pow_ne_zero _ (supportOver_monic x).ne_zero) D

/-- Apply the residue sum over the seven-adics with the supplied Laurent
chart series. The finite support and splitting come from the relation. -/
theorem sum_principal_log_residues_seven {x y : ℚ} (h : y^2=x*MixedPairHalf.D x)
    (atZero : Bool) (m n : ℤ) (f : (FractionRing Affine)ˣ)
    (rel : anchor^n*toPrincipalIdeal Affine (FractionRing Affine) f=(diskDivisor h atZero)^m)
    (c : Kˣ) (N : ℕ) (A : K[X])
    (Y : K → K⸨X⸩) (hY : ∀ a ∈ (supportOver K x).roots.toFinset, Y a≠0)
    {U : K⸨X⸩} (hU : U≠0) :
    let W := logApprox (f : FractionRing Affine) c N
    (∑ a∈(supportOver K x).roots.toFinset,
      fibreResidue W.re W.im (pRat A) a (decide ((modelPolynomial K).eval a=0)) (Y a)) +
      residue (sheet (squareSubst (infinity W.re)) (squareSubst (infinity W.im))
        (squareSubst (infinity (pRat A))) (((T:K⸨X⸩)^5)⁻¹*squareSubst U) *(-2/T^3))=0 := by
  exact sum_curve_residues _ _ _ (logApprox_trace_splits_seven h atZero m n f rel c N A) _
    (logApprox_trace_roots h atZero m n f rel c N A) _ Y hY hU

#print axioms localPair_factorization
#print axioms mem_supportOver_seven_iff
#print axioms localPair_ordinates_nonzero
#print axioms tested_ordinate_nonzero
#print axioms logApprox_trace_splits_seven
#print axioms sum_principal_log_residues_seven

end
end MagicSquareCenter.MixedAbelTraceSupport

