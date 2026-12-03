import MagicSquareResearch.Edge01AbelLocalLogTransport

/-! The global trace comparison uses the roots of the same split support. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel.Fibre.Annular

open Polynomial Cantor
open MagicSquareCenter.MixedAbelGlobalResidue
  (pRat resFinite resInfinity resInfinity_apply infinity ps ps_coeff_neg line_residue_sum_of_split)
open MagicSquareCenter.MixedAbelInactiveCenters (ps_mul linear_at_infinity)
open scoped LaurentSeries PowerSeries BigOperators Classical
noncomputable section

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local notation "K" => ℚ_[43]
local notation "L" => K⸨X⸩
local notation "T" => (MagicSquareCenter.MixedAbelGlobalResidue.T : L)

theorem trace_global_sum {q : K[X]} (M : q.Monic) (S : q.Splits) (u : TraceAway q)
    (hz : resInfinity (traceRational M.ne_zero u)=0) :
    ∑ a∈q.roots.toFinset, resFinite a (traceRational M.ne_zero u)=0 := by
  classical
  obtain ⟨n,p,hp⟩ := IsLocalization.Away.surj q u
  change u*(tracePoly q q)^n=tracePoly q p at hp
  have E := congrArg (traceRational M.ne_zero) hp
  simp only [map_mul,map_pow,traceRational_poly] at E
  have J : traceRational M.ne_zero u=pRat p/pRat (q^n) := by
    apply (eq_div_iff (RatFunc.algebraMap_ne_zero (pow_ne_zero n M.ne_zero))).mpr
    simpa only [map_pow] using E
  obtain ⟨off,total⟩ := line_residue_sum_of_split p (q^n) (M.pow n) (S.pow n)
  have incl : (q^n).roots.toFinset⊆q.roots.toFinset := by
    intro a ha
    have H := (mem_roots (pow_ne_zero n M.ne_zero)).mp (Multiset.mem_toFinset.mp ha)
    have R : q.IsRoot a := by
      change eval a q=0
      by_contra e
      exact pow_ne_zero n e (by simpa only [IsRoot,eval_pow] using H)
    exact Multiset.mem_toFinset.mpr ((mem_roots M.ne_zero).mpr R)
  rw [J,←Finset.sum_subset incl (fun a _ ha => off a ha)]
  rw [←J,hz,add_zero] at total
  simpa only [J] using total

theorem scaledLog_trace_infinity (A : ExactAnchor43)
    {x y : ℚ} (h : y^2=curve.eval x) (yn : y≠0)
    {m k : ℤ} {f : FunctionFieldˣ}
    (rel : A.ideal^k*toPrincipalIdeal Affine FunctionField f=(diskIdeal h yn)^m)
    {z : Affine}
    (repr : (f:FunctionField)=algebraMap Affine FunctionField z/
      algebraMap Affine FunctionField (A.denominator x m k))
    (c : Kˣ) (j : ℕ) (a b : K) :
    resInfinity ((scaledLog z (denominatorPolynomial A x m k) c j).im*pRat (C a+C b*X))=0 := by
  obtain ⟨_,B,_,BI⟩ := A.scaledLog_infinity h yn rel repr c j
  let W := scaledLog z (denominatorPolynomial A x m k) c j
  change infinity W.im=T^3*ps B at BI
  let J := PowerSeries.C a*PowerSeries.X+PowerSeries.C b
  have E : infinity (W.im*pRat (C a+C b*X))=T^2*ps (B*J) := by
    rw [map_mul,BI,ps_mul,←linear_at_infinity a b]
    ring
  change resInfinity (W.im*pRat (C a+C b*X))=0
  rw [resInfinity_apply,E,←RatFunc.single_one_eq_pow 2,HahnSeries.coeff_single_mul,one_mul,
    ps_coeff_neg _ (by decide),neg_zero]

#print axioms trace_global_sum
#print axioms scaledLog_trace_infinity

end
end MagicSquares.Witness.EdgeSieve.Edge01Abel.Fibre.Annular
