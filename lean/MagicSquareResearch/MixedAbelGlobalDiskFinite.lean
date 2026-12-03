import MagicSquareResearch.MixedAbelGlobalDiskCharts
import MagicSquareResearch.MixedAbelGlobalDiskShift

/-! The global finite charts at the actual shifted ordinary and branch disks. -/
namespace MagicSquareCenter.MixedAbelGlobalDisk

open Polynomial MixedAbelKernel MixedChabautyDisk MixedAbelGlobalResidue
open scoped PowerSeries LaurentSeries

noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "Q₇" => ℚ_[7]

variable {K : Type*} [Field K] [CharZero K]
local notation "Xₚ" => (PowerSeries.X : K⟦X⟧)

omit [CharZero K] in
theorem unit_parameter_linear (u : K⟦X⟧ˣ) : (Xₚ*(u:K⟦X⟧)).coeff 1≠0 := by
  change (Xₚ*(u:K⟦X⟧)).coeff (0+1)≠0
  rw [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact isUnit_iff_ne_zero.mp ((PowerSeries.isUnit_iff_constantCoeff).mp u.isUnit)

omit [CharZero K] in
/-- The chosen global sheet is fixed by the actual ordinate at the point. -/
theorem signed_ordinate {G : K[X]} {c b : K} (Y : K⟦X⟧) (y : K⟦X⟧)
    (yb : y.constantCoeff=b) (xc : G.eval c=b^2) (H : (ps Y)^2=finite c (pRat G)) :
    ∃ Z : K⟦X⟧, (Z=Y ∨ Z= -Y) ∧ Z.constantCoeff=y.constantCoeff ∧
      (ps Z)^2=finite c (pRat G) := by
  have E := congrArg PowerSeries.constantCoeff (unramified_power_equation G c Y H)
  simp only [map_pow,constant_aeval,map_add,PowerSeries.constantCoeff_C,
    PowerSeries.constantCoeff_X,add_zero,xc] at E
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp E with he|he
  · exact ⟨Y,Or.inl rfl,he.trans yb.symm,H⟩
  · refine ⟨-Y,Or.inr rfl,?_,?_⟩
    · rw [map_neg,he,neg_neg,yb]
    · rw [ps_neg,neg_sq,H]

/-- Independently of the displacement of the ordinary disk, its centered
parameter is exactly x-c. The y-parameter disk with nonzero ordinate uses
the same normal chart with a unit given by x-c. -/
theorem unramified_disk_residue (G : K[X]) (c b a β : K) (x y w Y : K⟦X⟧)
    (bn : b≠0) (yb : y.constantCoeff=b) (Yb : Y.constantCoeff=b)
    (h : y^2=aeval x G) (H : (ps Y)^2=finite c (pRat G))
    (u : K⟦X⟧ˣ) (hu : x=PowerSeries.C c+Xₚ*(u:K⟦X⟧))
    (hw : w*(2*y)=(PowerSeries.C a+PowerSeries.C β*x)*PowerSeries.derivative K x)
    (r₀ r₁ : RatFunc K) :
    let s := Xₚ*(u:K⟦X⟧)
    let L := laurentSubst s (by simp [s]) (unit_parameter_linear u)
    let e := L.comp (finite c)
    e RatFunc.X=ps x ∧ L (ps Y)=ps y ∧
      residue ((e r₀+e r₁*ps y)*ps w)=
        residue (sheet (finite c r₀) (finite c r₁)
          (finite c (RatFunc.C a+RatFunc.C β*RatFunc.X)) (ps Y)) := by
  let s := Xₚ*(u:K⟦X⟧)
  have s0 : s.constantCoeff=0 := by simp [s]
  have s1 : s.coeff 1≠0 := unit_parameter_linear u
  let L := laurentSubst s s0 s1
  obtain ⟨hx,hy⟩ := ordinary_matches G bn yb Yb h
    (unramified_power_equation G c Y H) u hu
  have E : finite c RatFunc.X=ps (PowerSeries.C c+Xₚ) := by
    rw [finite_X,ps_add,ps_C,ps_X,add_comm]
  have yN : y≠0 := fun Z => bn (yb.symm.trans (by rw [Z,map_zero]))
  have R := finite_chart_residue (finite c) s s0 s1 E hx hy yN a β r₀ r₁ hw
  refine ⟨?_,?_,?_⟩
  · change L (finite c RatFunc.X)=ps x
    rw [E,laurentSubst_ps,hx]
  · change L (ps Y)=ps y
    rw [laurentSubst_ps,hy]
  · simpa only [AlgHom.comp_apply,map_add,PowerSeries.derivative_C,PowerSeries.derivative_X,zero_add,show ps (1:K⟦X⟧)=1 from map_one (HahnSeries.ofPowerSeries ℤ K),mul_one] using R

/-- At an actual branch point use the inverse of the global ordinate, and
identify the disk residue with the single ramified contribution to the trace. -/
theorem ramified_disk_residue (G : K[X]) (c a b : K) (x w U : K⟦X⟧)
    (xc : x.constantCoeff=c) (simple : G.derivative.eval c≠0) (U0 : U.constantCoeff≠0)
    (h : Xₚ^2=aeval x G)
    (H : ((T:K⸨X⸩)*squareSubst (ps U))^2=squareSubst (finite c (pRat G)))
    (hw : w*(2*Xₚ)=(PowerSeries.C a+PowerSeries.C b*x)*PowerSeries.derivative K x)
    (r₀ r₁ : RatFunc K) :
    ∃ u : K⟦X⟧ˣ,
      let s := Xₚ*(u:K⟦X⟧)
      let L := laurentSubst s (by simp [s]) (unit_parameter_linear u)
      let e := L.comp (squareSubst.comp (finite c))
      e RatFunc.X=ps x ∧ L ((T:K⸨X⸩)*squareSubst (ps U))=T ∧
        residue ((e r₀+e r₁*T)*ps w)=
          resFinite c (r₁*(RatFunc.C a+RatFunc.C b*RatFunc.X)) := by
  obtain ⟨u,hx,hy⟩ := ramified_matches G xc simple U0 h (ramified_power_equation G c U H)
  let s := Xₚ*(u:K⟦X⟧)
  have s0 : s.constantCoeff=0 := by simp [s]
  have s1 : s.coeff 1≠0 := unit_parameter_linear u
  let L := laurentSubst s s0 s1
  let e := squareSubst.comp (finite c)
  have E : e RatFunc.X=ps (PowerSeries.C c+Xₚ^2) := by
    simp only [e,AlgHom.comp_apply,finite_X,map_add,squareSubst_T,
      show squareSubst (scalar c)=scalar c from squareSubst.commutes c,ps_pow,ps_C,ps_X,add_comm]
  have R := finite_chart_residue e s s0 s1 E hx hy PowerSeries.X_ne_zero a b r₀ r₁ hw
  have D : ps (PowerSeries.derivative K (PowerSeries.C c+Xₚ^2))=2*T := by
    simp only [map_add,PowerSeries.derivative_C,zero_add,PowerSeries.derivative_pow,
      PowerSeries.derivative_X,show (2:ℕ)-1=1 by decide,pow_one,Nat.cast_ofNat,mul_one,
      ps_mul,ps_two,ps_X]
  have NZ : ps U≠0 := fun Z => U0 ((ps_coeff_zero U).symm.trans (by rw [Z,HahnSeries.coeff_zero]))
  refine ⟨u,?_,?_,?_⟩
  · change L (e RatFunc.X)=ps x
    rw [E,laurentSubst_ps,hx]
  · change L (T*squareSubst (ps U))=T
    rw [←ps_square_subst,←ps_X,←ps_mul,laurentSubst_ps,hy,ps_X]
  · rw [D,ps_X,ps_mul,ps_X,ps_square_subst] at R
    exact R.trans (ramified_finite_trace c r₀ r₁ _ NZ)

section IntegralDisks

open MixedAbelKernel MixedChabautyDisk

variable [Algebra Q₇ K]

/-- At every point of the ordinary disk, the abscissa on the trace chart
equals the shifted disk abscissa, and the ordinate is fixed by its sign. -/
theorem shifted_ordinary_matches {P : DiskPair} (S : SeriesAt P) (q : O) (hq : ‖q‖<1)
    (Y : K⟦X⟧)
    (Y0 : Y.constantCoeff=integralMap (evaluate q hq S.yOrd))
    (H : (ps Y)^2=finite (integralMap (P.xOrd+q))
      (pRat (g.map (integralMap (K:=K))))) :
    let e := shifted (K:=K) q hq
    let s := Xₚ
    let E := subAt s (by simp [s])
    E (PowerSeries.C (integralMap (P.xOrd+q))+Xₚ)=
      e (PowerSeries.C P.xOrd+PowerSeries.X) ∧ E Y=e S.yOrd := by
  obtain ⟨y0,h,_⟩ := shifted_ordinary (K:=K) S q hq 0
  have P₁ := ordinary_matches (g.map (integralMap (K:=K)))
    (ordinary_shift_ordinate_nonzero (K:=K) S q hq) y0 Y0 h
    (unramified_power_equation _ _ _ H) (1:K⟦X⟧ˣ) (by simp)
  have E := shifted_parameter (K:=K) q hq P.xOrd
  simpa only [Units.val_one,mul_one,E] using P₁

/-- At an ordinary point of the disk with ordinate parameter, the actual
change of parameter comes from x-c and has linear coefficient 2y/g'(c). -/
theorem shifted_branch_matches_nonzero {P : DiskPair} (S : SeriesAt P) (q : O) (hq : ‖q‖<1)
    (Y : K⟦X⟧)
    (bN : integralMap (K:=K) (P.yBranch+q)≠0)
    (Y0 : Y.constantCoeff=integralMap (P.yBranch+q))
    (H : (ps Y)^2=finite (integralMap (evaluate q hq S.xBranch))
      (pRat (g.map (integralMap (K:=K))))) :
    let e := shifted (K:=K) q hq
    let c := integralMap (K:=K) (evaluate q hq S.xBranch)
    let b := integralMap (K:=K) (P.yBranch+q)
    let x := e S.xBranch
    (g.map (integralMap (K:=K))).derivative.eval c*x.coeff 1=2*b ∧
      ∃ u : K⟦X⟧ˣ, x-PowerSeries.C c=Xₚ*(u:K⟦X⟧) ∧
        let E := subAt (Xₚ*(u:K⟦X⟧)) (by simp)
        E (PowerSeries.C c+Xₚ)=x ∧ E Y=e (PowerSeries.C P.yBranch+PowerSeries.X) := by
  obtain ⟨xc,h,_⟩ := shifted_branch (K:=K) S q hq 0
  obtain ⟨_,linear,⟨u,eu⟩⟩ := nonzero_ordinate_parameter (g.map (integralMap (K:=K))) xc bN h
  let c := integralMap (K:=K) (evaluate q hq S.xBranch)
  let x := shifted (K:=K) q hq S.xBranch
  have X : x=PowerSeries.C c+Xₚ*(u:K⟦X⟧) := by linear_combination eu
  have Yb : (PowerSeries.C (integralMap (K:=K) (P.yBranch+q))+Xₚ).constantCoeff=
      integralMap (P.yBranch+q) := by simp
  have M := ordinary_matches (g.map (integralMap (K:=K))) bN Yb Y0 h
    (unramified_power_equation _ _ _ H) u X
  refine ⟨linear,u,eu,?_⟩
  simpa only [shifted_parameter] using M

omit [CharZero K] in
/-- At the actual branch point of the shifted disk, use the inverse odd
global ordinate to identify the two formal expansions. -/
theorem shifted_branch_matches_zero {P : DiskPair} (S : SeriesAt P) (q : O) (hq : ‖q‖<1)
    (U : K⟦X⟧) (U0 : U.constantCoeff≠0)
    (b0 : integralMap (K:=K) (P.yBranch+q)=0)
    (H : ((T:K⸨X⸩)*squareSubst (ps U))^2=
      squareSubst (finite (integralMap (evaluate q hq S.xBranch))
        (pRat (g.map (integralMap (K:=K)))))) :
    let e := shifted (K:=K) q hq
    let c := integralMap (K:=K) (evaluate q hq S.xBranch)
    ∃ u : K⟦X⟧ˣ,
      let E := subAt (Xₚ*(u:K⟦X⟧)) (by simp)
      E (PowerSeries.C c+Xₚ^2)=e S.xBranch ∧
        E (Xₚ*U.subst (Xₚ^2))=e (PowerSeries.C P.yBranch+PowerSeries.X) := by
  obtain ⟨xc,h,_⟩ := shifted_branch (K:=K) S q hq 0
  have E := ramified_matches (g.map (integralMap (K:=K))) xc (branch_shift_simple S q hq) U0
    (by simpa only [b0,map_zero,zero_add] using h) (ramified_power_equation _ _ _ H)
  simpa only [shifted_parameter,b0,map_zero,zero_add] using E

#print axioms shifted_ordinary_matches
#print axioms shifted_branch_matches_nonzero
#print axioms shifted_branch_matches_zero

end IntegralDisks

#print axioms signed_ordinate
#print axioms unramified_disk_residue
#print axioms ramified_disk_residue

end
end MagicSquareCenter.MixedAbelGlobalDisk
