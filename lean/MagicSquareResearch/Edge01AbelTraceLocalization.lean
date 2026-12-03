import MagicSquareResearch.Edge01AbelPolePullback
import MagicSquareResearch.MixedAbelGlobalResidueLine

/-! Partial fractions with multiplicities in a common localization of the trace line. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel.Fibre.Annular

open Polynomial
open MagicSquareCenter.MixedAbelGlobalResidue (pRat resFinite finite_pole_residue resFinite_poly)
open scoped PowerSeries BigOperators Classical
noncomputable section

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local notation "K" => ℚ_[43]

abbrev TraceAway (q : K[X]) := Localization.Away q
abbrev tracePoly (q : K[X]) := algebraMap K[X] (TraceAway q)

def traceRational {q : K[X]} (qn : q≠0) : TraceAway q →+* RatFunc K :=
  IsLocalization.Away.lift q (isUnit_iff_ne_zero.mpr (RatFunc.algebraMap_ne_zero qn))

def traceAnnular {q : K[X]} {r : Radius} (z : Series r)
    (uq : IsUnit (q.eval₂ scalar z)) : TraceAway q →+* Series r :=
  IsLocalization.Away.lift q (g:=eval₂RingHom scalar z) uq

@[simp] theorem traceRational_poly {q : K[X]} (qn : q≠0) (p : K[X]) :
    traceRational qn (tracePoly q p)=pRat p :=
  IsLocalization.Away.lift_eq _ _ _

@[simp] theorem traceAnnular_poly {q : K[X]} {r : Radius} (z : Series r)
    (uq : IsUnit (q.eval₂ scalar z)) (p : K[X]) :
    traceAnnular z uq (tracePoly q p)=p.eval₂ scalar z :=
  IsLocalization.Away.lift_eq _ _ _

def traceLinear (q : K[X]) (a : K) : (TraceAway q)ˣ :=
  if h : q.IsRoot a then
    (IsLocalization.Away.isUnit_of_dvd (S:=TraceAway q) q (dvd_iff_isRoot.mpr h)).unit
  else 1

theorem traceLinear_val {q : K[X]} {a : K} (ha : q.IsRoot a) :
    (traceLinear q a:TraceAway q)=tracePoly q (X-C a) := by
  rw [traceLinear,dif_pos ha,IsUnit.unit_spec]

theorem traceRational_inv {q : K[X]} (qn : q≠0) {a : K} (ha : q.IsRoot a) :
    traceRational qn (↑(traceLinear q a)⁻¹:TraceAway q)=
      MagicSquareCenter.MixedAbelGlobalResidue.pole a := by
  let u := traceLinear q a
  have E := congrArg (traceRational qn) (Units.inv_mul u)
  rw [map_mul,map_one,show (u:TraceAway q)=tracePoly q (X-C a) from traceLinear_val ha,
    traceRational_poly] at E
  simp only [pRat,map_sub,RatFunc.algebraMap_X,RatFunc.algebraMap_C] at E
  have nz : RatFunc.X-RatFunc.C a≠0 := by
    simpa only [map_sub,RatFunc.algebraMap_X,RatFunc.algebraMap_C] using
      RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero a)
  change _=(RatFunc.X-RatFunc.C a)⁻¹
  exact ((eq_div_iff nz).mpr E).trans (one_div _)

/-- Decompose once in the localization. Every chart then uses precisely the
same coefficients, even when the denominator has repeated roots. -/
theorem trace_partial_fractions {q : K[X]} (M : q.Monic) (S : q.Splits) (u : TraceAway q) :
    ∃ (e : ℕ) (p : K[X]) (c : (a : K) → Fin (q.roots.count a*e) → K),
      u=tracePoly q p+
        ∑ a∈q.roots.toFinset, ∑ n : Fin (q.roots.count a*e),
          tracePoly q (C (c a n))*(↑(traceLinear q a)⁻¹:TraceAway q)^(n.val+1) := by
  classical
  let s := q.roots.toFinset
  let L : K → K[X] := fun a => X-C a
  have Q : q=∏ a∈s,L a^q.roots.count a :=
    (S.eq_prod_roots_of_monic M).trans (Finset.prod_multiset_map_count _ _)
  have hc : Set.Pairwise s fun a b => IsCoprime (L a) (L b) :=
    fun a _ b _ ne => isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ne))
  have root (a : K) (ha : a∈s) : q.IsRoot a :=
    (mem_roots M.ne_zero).mp (Multiset.mem_toFinset.mp ha)
  let gi (a : K) : TraceAway q := ↑(traceLinear q a)⁻¹
  have hi (a : K) (ha : a∈s) : gi a*tracePoly q (L a)=1 := by
    rw [←traceLinear_val (root a ha)]
    exact Units.inv_mul _
  obtain ⟨e,f,hu⟩ := IsLocalization.Away.surj q u
  change u*(tracePoly q q)^e=tracePoly q f at hu
  obtain ⟨p,h,hh,E⟩ := mul_prod_pow_inverse_eq_quo_add_sum_rem_mul_pow_inverse
    (s:=s) (g:=L) f (fun a _ => monic_X_sub_C a) hc
    (fun a => q.roots.count a*e) hi
  have cancel : (tracePoly q q)^e*(∏ a∈s,gi a^(q.roots.count a*e))=1 := by
    have J := congrArg (fun f : K[X] => (tracePoly q f)^e) Q
    change (tracePoly q q)^e=(_)^e at J
    rw [J,map_prod,←Finset.prod_pow,←Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro a ha
    rw [map_pow,←pow_mul,←mul_pow,mul_comm,hi a ha,one_pow]
  have F : u=tracePoly q f*(∏ a∈s,gi a^(q.roots.count a*e)) := by
    rw [←hu,mul_assoc,cancel,mul_one]
  refine ⟨e,p,fun a n => (h a n).coeff 0,F.trans (E.trans ?_)⟩
  apply congrArg (tracePoly q p + ·)
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro n _
  have C₀ : h a n=C ((h a n).coeff 0) := by
    by_cases hz : h a n=0
    · simp [hz]
    apply eq_C_of_natDegree_eq_zero
    have H := hh a ha n
    rw [degree_eq_natDegree hz,show (L a).degree=1 from degree_X_sub_C a] at H
    have H' : (h a n).natDegree<1 := by exact_mod_cast H
    omega
  exact congrArg (fun x => tracePoly q x*gi a^(n.val+1)) C₀

/-- The trace differential on each annulus counts a simple pole according
to the degree of its pulled-back factor. Higher poles contribute zero. -/
theorem trace_annular_difference {q : K[X]} (M : q.Monic) (S : q.Splits)
    {r₀ r₁ : Radius} (Z₀ : Series r₀) (Z₁ : Series r₁)
    (U₀ : IsUnit (q.eval₂ scalar Z₀)) (U₁ : IsUnit (q.eval₂ scalar Z₁))
    (count : ∀ a, q.IsRoot a →
      logRes ((traceLinear q a).map (traceAnnular Z₀ U₀).toMonoidHom) +
        logRes ((traceLinear q a).map (traceAnnular Z₁ U₁).toMonoidHom)/2=1)
    (u : TraceAway q) :
    annRes (traceAnnular Z₀ U₀ u*D Z₀)+annRes (traceAnnular Z₁ U₁ u*D Z₁)/2=
      ∑ a∈q.roots.toFinset, resFinite a (traceRational M.ne_zero u) := by
  classical
  let s := q.roots.toFinset
  let pi (a : K) := traceLinear q a
  have root (a : K) (ha : a∈s) : q.IsRoot a :=
    (mem_roots M.ne_zero).mp (Multiset.mem_toFinset.mp ha)
  obtain ⟨e,p,c,E⟩ := trace_partial_fractions M S u
  let n (a : K) := q.roots.count a*e
  have local_res {r : Radius} (z : Series r) (U : IsUnit (q.eval₂ scalar z)) :
      annRes (traceAnnular z U u*D z)=
        ∑ a∈s, ∑ j : Fin (n a), c a j*(if j.val=0 then
          logRes ((pi a).map (traceAnnular z U).toMonoidHom) else 0) := by
    rw [E]
    simp only [map_add,map_sum,map_mul,map_pow,add_mul,Finset.sum_mul,traceAnnular_poly,
      annRes_polynomial,zero_add,eval₂_C]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_assoc,scalar_annRes]
    congr 1
    let V := (pi a).map (traceAnnular z U).toMonoidHom
    have H : (V:Series r)=z-scalar a := by
      change traceAnnular z U (pi a:TraceAway q)=_
      rw [traceLinear_val (root a ha),traceAnnular_poly,eval₂_sub,eval₂_X,eval₂_C]
    have d : D (V:Series r)=D z := by rw [H,map_sub,D_scalar,sub_zero]
    rw [←d]
    exact annRes_inverse_pow V j.val
  have finite_res (a : K) (ha : a∈s) :
      resFinite a (traceRational M.ne_zero u)=∑ j : Fin (n a), if j.val=0 then c a j else 0 := by
    rw [E]
    simp only [map_add,map_sum,map_mul,map_pow,traceRational_poly,resFinite_poly,zero_add]
    rw [Finset.sum_eq_single_of_mem a ha]
    · apply Finset.sum_congr rfl
      intro j _
      simp only [traceRational_inv M.ne_zero (root a ha),pRat,RatFunc.algebraMap_C,finite_pole_residue,true_and]
    · intro b hb hba
      apply Finset.sum_eq_zero
      intro j _
      simp only [traceRational_inv M.ne_zero (root b hb),pRat,RatFunc.algebraMap_C,finite_pole_residue,
        Ne.symm hba,false_and,if_false]
  rw [local_res Z₀ U₀,local_res Z₁ U₁]
  simp only [Finset.sum_div,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  rw [finite_res a ha]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j.val=0
  · simp only [h,if_true]
    calc
      _ = c a j*(logRes ((pi a).map (traceAnnular Z₀ U₀).toMonoidHom)+
        logRes ((pi a).map (traceAnnular Z₁ U₁).toMonoidHom)/2) := by ring
      _ = _ := by rw [count a (root a ha),mul_one]
  · simp [h]

#print axioms trace_partial_fractions
#print axioms trace_annular_difference

end
end MagicSquares.Witness.EdgeSieve.Edge01Abel.Fibre.Annular
