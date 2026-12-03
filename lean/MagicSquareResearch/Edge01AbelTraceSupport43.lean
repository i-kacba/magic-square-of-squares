import MagicSquareResearch.Edge01AbelTraceLocalization

/-! The exact support of the 01 trace splits over Q₄₃, with its repeated factors. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel.Fibre.Annular

open Polynomial Edge01SquareDisk
open scoped PowerSeries BigOperators Classical
noncomputable section

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local notation "O" => ℤ_[43]
local notation "K" => ℚ_[43]
local notation "T" => (PowerSeries.X : O⟦X⟧)

def supportCenters (A : ExactAnchor43) (t : O) : List O := [A.x,A.z,1,0,t,1]

def supportProduct (s : List O) : K[X] := (s.map fun a => X-C (4620*(a:K))).prod

def traceSupport (A : ExactAnchor43) (t : O) : K[X] := supportProduct (supportCenters A t)

theorem supportProduct_monic (s : List O) : (supportProduct s).Monic := by
  induction s with
  | nil => exact monic_one
  | cons a t ih => exact (monic_X_sub_C _).mul ih

theorem supportProduct_splits (s : List O) : (supportProduct s).Splits := by
  induction s with
  | nil => exact Splits.one
  | cons a t ih =>
    change ((X-C (4620*(a:K)))*supportProduct t).Splits
    exact splits_X_sub_C_mul_iff.mpr ih

theorem supportProduct_root (s : List O) (a : K) :
    (supportProduct s).IsRoot a ↔ ∃ b∈s, a=4620*(b:K) := by
  induction s with
  | nil => simp [supportProduct,IsRoot]
  | cons b t ih =>
    change eval a ((X-C (4620*(b:K)))*supportProduct t)=0 ↔ _
    rw [eval_mul,mul_eq_zero,eval_sub,eval_X,eval_C,sub_eq_zero,
      show eval a (supportProduct t)=0 ↔ _ from ih]
    simp only [List.mem_cons]
    aesop

variable {r : Radius}

def scaledAbscissa (rs : r.val<1) (x : O⟦X⟧) : Series r :=
  scalar (4620:K)*integral rs x

private theorem scale_unit (rs : r.val<1) {X : O⟦X⟧} {a : O} {v : (Series r)ˣ}
    (eq : (v:Series r)=integral rs (X-PowerSeries.C a)) :
    ∃ u : (Series r)ˣ, (u:Series r)=scaledAbscissa rs X-scalar (4620*(a:K)) ∧ logRes u=logRes v := by
  let c : Kˣ := Units.mk0 4620 (by norm_num)
  refine ⟨Units.map (scalar (r:=r)).toMonoidHom c*v,?_,?_⟩
  · change scalar (4620:K)*(v:Series r)=_
    rw [eq,map_sub,integral_C,scaledAbscissa,map_mul,mul_sub]
  · rw [logRes_mul,logRes_scalar,zero_add]

private theorem regular_unit (rs : r.val<1) (x : O⟦X⟧) (a : O)
    (u : reduce43 (x.constantCoeff-a)≠0) :
    ∃ v : (Series r)ˣ, (v:Series r)=integral rs (x-PowerSeries.C a) ∧ logRes v=0 := by
  have H : IsUnit (x-PowerSeries.C a) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr
      (by rw [map_sub,PowerSeries.constantCoeff_C]; exact unit_of_residue u)
  obtain ⟨v,hv⟩ := H
  exact ⟨v.map (integral rs).toMonoidHom,congrArg (integral rs) hv,logRes_integral rs v⟩

private theorem ordinary_unit (rs : r.val<1) (a : O) (sm : ‖((a-1:O):K)‖<r.val) :
    ∃ v : (Series r)ˣ, (v:Series r)=integral rs (1+T-PowerSeries.C a) ∧ logRes v=1 := by
  refine ⟨linearUnit rs (a-1) sm,?_,logRes_linear rs _ sm⟩
  change integral rs (T-PowerSeries.C (a-1))=_
  apply congrArg (integral rs)
  rw [map_sub,map_one]
  ring

private theorem ordinary_regular (rs : r.val<1) (a : O) (ar : reduce43 a=0) :
    ∃ v : (Series r)ˣ, (v:Series r)=integral rs (1+T-PowerSeries.C a) ∧ logRes v=0 := by
  apply regular_unit
  simp [ar]

private theorem branch_regular (rs : r.val<1) (W : BranchChart) (a : O) (ar : reduce43 a=1) :
    ∃ v : (Series r)ˣ, (v:Series r)=integral rs (W.x-PowerSeries.C a) ∧ logRes v=0 := by
  apply regular_unit
  simp [W.center,ar]

theorem support_factor_counts (A : ExactAnchor43) (t : O) (tr : reduce43 t=1)
    {r₀ r₁ : Radius} (rs : r₀.val<1) (ss : r₁.val<1)
    (hA : ‖((A.x-1:O):K)‖<r₀.val) (ht : ‖((t-1:O):K)‖<r₀.val)
    (hW : ‖(A.w:K)‖<r₁.val) :
    ∀ a, (traceSupport A t).IsRoot a →
      ∃ (v : (Series r₀)ˣ) (w : (Series r₁)ˣ),
        (v:Series r₀)=scaledAbscissa rs (1+T)-scalar a ∧
        (w:Series r₁)=scaledAbscissa ss A.branch.x-scalar a ∧ logRes v+logRes w/2=1 := by
  have xr : reduce43 A.x=1 := by
    rw [←residue_compatible,A.ordinary_x_residue]
    decide +kernel
  have zr : reduce43 A.z=0 := by
    rw [←residue_compatible,A.branch_x_residue]
    decide +kernel
  have ord (b : O) (br : reduce43 b=1) (sm : ‖((b-1:O):K)‖<r₀.val) :
      ∃ (v : (Series r₀)ˣ) (w : (Series r₁)ˣ),
        (v:Series r₀)=scaledAbscissa rs (1+T)-scalar (4620*(b:K)) ∧
        (w:Series r₁)=scaledAbscissa ss A.branch.x-scalar (4620*(b:K)) ∧ logRes v+logRes w/2=1 := by
    obtain ⟨u,eu,ru⟩ := ordinary_unit rs b sm
    obtain ⟨u',eu',ru'⟩ := branch_regular ss A.branch b br
    obtain ⟨v,ev,rv⟩ := scale_unit rs eu
    obtain ⟨w,ew,rw'⟩ := scale_unit ss eu'
    exact ⟨v,w,ev,ew,by rw [rv,ru,rw',ru',zero_div,add_zero]⟩
  have branch (b d : O) (br : reduce43 b=0) (hs : d^2=(curvePolynomial O).eval b)
      (sm : ‖(d:K)‖<r₁.val) :
      ∃ (v : (Series r₀)ˣ) (w : (Series r₁)ˣ),
        (v:Series r₀)=scaledAbscissa rs (1+T)-scalar (4620*(b:K)) ∧
        (w:Series r₁)=scaledAbscissa ss A.branch.x-scalar (4620*(b:K)) ∧ logRes v+logRes w/2=1 := by
    obtain ⟨u,eu,ru⟩ := ordinary_regular rs b br
    obtain ⟨u',eu',ru'⟩ := branch_abscissa_unit ss A.branch hs br sm
    obtain ⟨v,ev,rv⟩ := scale_unit rs eu
    obtain ⟨w,ew,rw'⟩ := scale_unit ss eu'
    exact ⟨v,w,ev,ew,by rw [rv,ru,rw',ru']; norm_num⟩
  intro a ha
  obtain ⟨b,hb,rfl⟩ := (supportProduct_root (supportCenters A t) a).mp ha
  simp only [supportCenters,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h|h|h
  · subst b; exact ord A.x xr hA
  · subst b; exact branch A.z A.w zr A.branch_curve hW
  · subst b; exact ord 1 (map_one _) (by simpa using r₀.property)
  · subst b
    exact branch 0 0 (map_zero _) (by rw [eval_curvePolynomial]; simp) (by simpa using r₁.property)
  · subst b; exact ord t tr ht
  · subst b; exact ord 1 (map_one _) (by simpa using r₀.property)

theorem eval_unit_of_split {q : K[X]} (M : q.Monic) (S : q.Splits) (x : Series r)
    (U : ∀ a, q.IsRoot a → IsUnit (x-scalar a)) : IsUnit (q.eval₂ scalar x) := by
  let s := q.roots.toFinset
  have Q : q=∏ a∈s,(X-C a)^q.roots.count a :=
    (S.eq_prod_roots_of_monic M).trans (Finset.prod_multiset_map_count _ _)
  let e := eval₂RingHom scalar x
  change IsUnit (e q)
  rw [Q,map_prod]
  have H (a : K) (ha : a∈s) : IsUnit (e ((X-C a)^q.roots.count a)) := by
    have ra := (mem_roots M.ne_zero).mp (Multiset.mem_toFinset.mp ha)
    rw [map_pow]
    change IsUnit (((X-C a).eval₂ scalar x)^q.roots.count a)
    rw [eval₂_sub,eval₂_X,eval₂_C]
    exact (U a ra).pow _
  have product_isUnit (t : Finset K) :
      (∀ a∈t, IsUnit (e ((X-C a)^q.roots.count a))) →
        IsUnit (∏ a∈t,e ((X-C a)^q.roots.count a)) := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      intro F
      rw [Finset.prod_insert ha]
      exact (F a (Finset.mem_insert_self ..)).mul (ih fun b hb => F b (Finset.mem_insert_of_mem hb))
  exact product_isUnit s H

/-- Two annuli contain all the distinct support points with ramification
degrees one and two. The trace theorem also retains the repeated root orders. -/
theorem supported_trace_annular (A : ExactAnchor43) (t : O) (tr : reduce43 t=1)
    {r₀ r₁ : Radius} (rs : r₀.val<1) (ss : r₁.val<1)
    (hA : ‖((A.x-1:O):K)‖<r₀.val) (ht : ‖((t-1:O):K)‖<r₀.val)
    (hW : ‖(A.w:K)‖<r₁.val) :
    let q := traceSupport A t
    let x := scaledAbscissa rs (1+T)
    let y := scaledAbscissa ss A.branch.x
    ∃ (U : IsUnit (q.eval₂ scalar x)) (V : IsUnit (q.eval₂ scalar y)),
      ∀ u : TraceAway q, annRes (traceAnnular x U u*D x)+annRes (traceAnnular y V u*D y)/2=
        ∑ a∈q.roots.toFinset, MagicSquareCenter.MixedAbelGlobalResidue.resFinite a
          (traceRational (supportProduct_monic (supportCenters A t)).ne_zero u) := by
  intro q x y
  have M : q.Monic := supportProduct_monic _
  have S : q.Splits := supportProduct_splits _
  have fac := support_factor_counts A t tr rs ss hA ht hW
  let U := eval_unit_of_split M S x (fun a ha => by
    obtain ⟨v,_,ev,_,_⟩ := fac a ha
    exact ⟨v,ev⟩)
  let V := eval_unit_of_split M S y (fun a ha => by
    obtain ⟨_,w,_,ew,_⟩ := fac a ha
    exact ⟨w,ew⟩)
  refine ⟨U,V,trace_annular_difference M S x y U V ?_⟩
  intro a ha
  obtain ⟨v,w,ev,ew,eq⟩ := fac a ha
  have bv : (traceLinear q a).map (traceAnnular x U).toMonoidHom=v := by
    apply Units.ext
    change traceAnnular x U (traceLinear q a:TraceAway q)=(v:Series r₀)
    rw [traceLinear_val ha,traceAnnular_poly,eval₂_sub,eval₂_X,eval₂_C]
    exact ev.symm
  have bw : (traceLinear q a).map (traceAnnular y V).toMonoidHom=w := by
    apply Units.ext
    change traceAnnular y V (traceLinear q a:TraceAway q)=(w:Series r₁)
    rw [traceLinear_val ha,traceAnnular_poly,eval₂_sub,eval₂_X,eval₂_C]
    exact ew.symm
  rwa [bv,bw]

#print axioms support_factor_counts
#print axioms supported_trace_annular

end
end MagicSquares.Witness.EdgeSieve.Edge01Abel.Fibre.Annular
