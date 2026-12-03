import MagicSquareResearch.MixedKummerDuplicationCharts
import MagicSquareResearch.MixedCantorGeneral

/-! Composition without reduction on the linear and ramification charts. -/
namespace MagicSquareCenter.MixedKummerDuplication
open Polynomial MixedCantorLog MixedCantorGeometry MixedMumfordNormal MixedKummerAddition MixedMordellWeil
open scoped nonZeroDivisors
noncomputable section

theorem chart_of_class {A : Chart} (s : Semi A) (d : A.u.natDegree≤2) :
    reducedChart (semiClass A s)=A := by
  obtain ⟨le,t,T⟩ := reducedChart_spec (semiClass A s)
  exact reduced_unique t s le d T

private theorem product_class {A O : Chart} (sa : Semi A) (so : Semi O) (d : ℚ[X]) (dn : d≠0)
    (prod : mumford A*mumford A=principal (base d)*mumford O) :
    semiClass O so=2 • semiClass A sa := by
  let U := (mumford_isUnit sa.1 sa.2.2).unit
  let V := (mumford_isUnit so.1 so.2.2).unit
  rw [two_nsmul]
  change ClassGroup.mk K V=ClassGroup.mk K U*ClassGroup.mk K U
  rw [←map_mul]
  have e : (↑(U*U):FI)=(↑(mumford A*mumford A):FI) := by
    rw [Units.val_mul,(mumford_isUnit sa.1 sa.2.2).unit_spec, FractionalIdeal.coeIdeal_mul]
  apply (ClassGroup.mk_eq_mk_of_coe_ideal (mumford_isUnit so.1 so.2.2).unit_spec e).mpr
  exact ⟨base d,1,base_ne_zero dn,one_ne_zero,by rw [←prod,Ideal.span_singleton_one,Ideal.top_mul]⟩

/-- This covers cancellation at a branch point as well as direct doubling
of a linear chart. Only the degree of the composed abscissa is required. -/
theorem small_double {A : Chart} (sa : Semi A)
    (small : (composed A.u A.v A.u A.v).natDegree≤2) :
    (reducedChart (2 • semiClass A sa)).u=composed A.u A.v A.u A.v := by
  let u := composed A.u A.v A.u A.v
  let d := commonFactor A.u A.v A.u A.v
  obtain ⟨w,W,I⟩ := MixedCantorGeneral.exists_composition sa.1.ne_zero sa.2.2 sa.2.2
  change u∣curve-w^2 at W
  change mumford A*mumford A=principal (base d)*mumford ⟨u,w⟩ at I
  have U : u.Monic := composed_monic sa.1 sa.1
  let z := w%ₘ u
  have Z : u∣z-w := dvd_modByMonic_sub _ _
  have P : u∣curve-z^2 := by
    have H := Z.mul_right (z+w)
    rw [show curve-z^2=(curve-w^2)-(z-w)*(z+w) by ring]
    exact dvd_sub W H
  have so : Semi ⟨u,z⟩ := ⟨U,degree_modByMonic_lt _ U,P⟩
  have J : mumford ⟨u,w⟩=mumford ⟨u,z⟩ := mumford_congr (A:=⟨u,w⟩) Z
  have dn : d≠0 := by
    intro e
    have F := composition_factorization (v₁:=A.v) (u₂:=A.u) (v₂:=A.v) sa.1.ne_zero
    change A.u*A.u=d^2*u at F
    exact (mul_ne_zero sa.1.ne_zero sa.1.ne_zero) (by simpa [e] using F)
  rw [J] at I
  rw [←product_class sa so d dn I,chart_of_class so small]

#print axioms small_double
end
end MagicSquareCenter.MixedKummerDuplication
