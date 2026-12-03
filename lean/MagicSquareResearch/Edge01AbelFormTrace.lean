import MagicSquareResearch.Edge01AbelLocalLogTransport

/-! The holomorphic forms and the trace agree on the actual two chart types. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel.Fibre.Annular

open Polynomial
open scoped PowerSeries
noncomputable section

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local notation "O" => ℤ_[43]
local notation "K" => ℚ_[43]
local notation "T" => (PowerSeries.X : O⟦X⟧)
variable {r : Radius}

theorem scaled_ordinate_ann (rs : r.val<1) (S : FiniteDisk43) :
    disk rs (scaledOrdinate S)=scalar ((4620:K)^2)*integral rs S.y := by
  rw [scaledOrdinate,map_mul,map_pow,disk_scalar,disk_series,←map_pow]

theorem D_scaled (rs : r.val<1) (x : O⟦X⟧) :
    D (scaledAbscissa rs x)=scalar (4620:K)*D (integral rs x) := by
  simp only [scaledAbscissa,D.leibniz,smul_eq_mul,D_scalar,mul_zero,add_zero]

theorem D_ordinary (rs : r.val<1) : D (scaledAbscissa rs (1+T))=scalar (4620:K) := by
  rw [D_scaled,D_integral,map_add,Derivation.map_one_eq_zero,PowerSeries.derivative_X,zero_add,map_one,mul_one]

@[simp] theorem flip_scalar (a : K) : flip (scalar a : Series r)=scalar a := by
  ext i
  change (-1:K)^i*(if i=0 then a else 0)=(if i=0 then a else 0)
  by_cases h : i=0 <;> simp [h]

theorem flip_trace_annular (rs : r.val<1) (W : BranchChart) {q : K[X]}
    (U : IsUnit (q.eval₂ scalar (scaledAbscissa rs W.x))) (z : TraceAway q) :
    flip (traceAnnular (scaledAbscissa rs W.x) U z)=traceAnnular (scaledAbscissa rs W.x) U z := by
  let X := scaledAbscissa rs W.x
  let e := traceAnnular X U
  have Hx : flip X=X := by
    change flip (scalar (4620:K)*integral rs W.x)=scalar (4620:K)*integral rs W.x
    rw [map_mul,flip_scalar,branch_x_fixed]
  have C : (flip (r:=r)).comp scalar=scalar := RingHom.ext flip_scalar
  have H (p : K[X]) : flip (e (tracePoly q p))=e (tracePoly q p) := by
    change flip (traceAnnular X U (tracePoly q p))=_
    rw [traceAnnular_poly,hom_eval₂,C,Hx]
  obtain ⟨n,p,hp⟩ := IsLocalization.Away.surj q z
  change z*(tracePoly q q)^n=tracePoly q p at hp
  have E := congrArg e hp
  simp only [map_mul,map_pow] at E
  have F := congrArg (flip (r:=r)) E
  simp only [map_mul,map_pow,H] at F
  have unit : IsUnit (e (tracePoly q q)^n) := by
    change IsUnit ((traceAnnular X U (tracePoly q q))^n)
    rw [traceAnnular_poly]
    exact U.pow n
  exact unit.mul_left_inj.mp (F.trans E.symm)

/-- Adding the opposite sheet with the sign of its differential turns
the ordinary annulus into the rational-line trace. -/
theorem ordinary_form_trace (rs : r.val<1) (P : OrdinaryChart) {q : K[X]}
    (U : IsUnit (q.eval₂ scalar (scaledAbscissa rs (1+T)))) (v : LocalPair q) (w : O⟦X⟧) :
    annRes (integral rs w*integral rs P.A*annularLocalEvaluation P.finiteDisk rs U v)-
    annRes (integral rs w*integral rs P.A*annularLocalEvaluation P.oppositeDisk rs U v)=
      annRes ((scalar (4620:K)*integral rs w*traceAnnular (scaledAbscissa rs (1+T)) U v.im)*
        D (scaledAbscissa rs (1+T))) := by
  let e := traceAnnular (scaledAbscissa rs (1+T)) U
  let y := integral rs P.Y
  have A : integral rs P.A*(2*y)=1 := by
    have H := congrArg (integral rs) P.first_form
    simpa only [map_mul,map_one,map_ofNat,y] using H
  have L : annularLocalEvaluation P.finiteDisk rs U v=e v.re+e v.im*(scalar ((4620:K)^2)*y) := by
    change e v.re+e v.im*disk rs (scaledOrdinate P.finiteDisk)=_
    rw [scaled_ordinate_ann]
    rfl
  have M : annularLocalEvaluation P.oppositeDisk rs U v=e v.re-e v.im*(scalar ((4620:K)^2)*y) := by
    change e v.re+e v.im*disk rs (scaledOrdinate P.oppositeDisk)=_
    rw [scaled_ordinate_ann,show P.oppositeDisk.y= -P.Y from rfl,map_neg]
    dsimp only [y]
    ring
  rw [←map_sub,←mul_sub,L,M,D_ordinary]
  change annRes (integral rs w*integral rs P.A*
      (e v.re+e v.im*(scalar ((4620:K)^2)*y)-(e v.re-e v.im*(scalar ((4620:K)^2)*y))))=
    annRes ((scalar (4620:K)*integral rs w*e v.im)*scalar (4620:K))
  apply congrArg annRes
  rw [map_pow,pow_two]
  linear_combination
    (integral rs w*e v.im*scalar (4620:K)*scalar (4620:K))*A

/-- On the branch disk the even coefficient is killed by parity and the
odd coefficient gives one half of the same trace differential. -/
theorem branch_form_trace (rs : r.val<1) (W : BranchChart) {q : K[X]}
    (U : IsUnit (q.eval₂ scalar (scaledAbscissa rs W.x))) (v : LocalPair q) (w : O⟦X⟧)
    (hw : flip (integral rs w)=integral rs w) :
    annRes (integral rs w*integral rs W.A*annularLocalEvaluation W.finiteDisk rs U v)=
      annRes ((scalar (4620:K)*integral rs w*traceAnnular (scaledAbscissa rs W.x) U v.im)*
        D (scaledAbscissa rs W.x))/2 := by
  let e := traceAnnular (scaledAbscissa rs W.x) U
  let a := integral rs w*e v.re
  let b := integral rs w*e v.im*scalar ((4620:K)^2)
  have f : flip a=a := by rw [show a=integral rs w*e v.re from rfl,map_mul,hw,flip_trace_annular]
  have T₀ : integral rs T=mono 1 1 := (disk_series rs T).symm.trans (disk_X rs)
  have L : annularLocalEvaluation W.finiteDisk rs U v=e v.re+e v.im*(scalar ((4620:K)^2)*mono 1 1) := by
    change e v.re+e v.im*disk rs (scaledOrdinate W.finiteDisk)=_
    rw [scaled_ordinate_ann,show W.finiteDisk.y=T from rfl,T₀]
  have E : integral rs w*integral rs W.A*annularLocalEvaluation W.finiteDisk rs U v=
      integral rs W.A*(a+mono 1 1*b) := by dsimp only [a,b]; rw [L]; ring
  rw [E,branch_trace_residue rs W f]
  have H : b*D (integral rs W.x)=
      (scalar (4620:K)*integral rs w*e v.im)*D (scaledAbscissa rs W.x) := by
    rw [D_scaled]
    dsimp only [b]
    rw [map_pow,pow_two]
    ring
  exact congrArg (fun x => annRes x/2) H

#print axioms ordinary_form_trace
#print axioms branch_form_trace

end
end MagicSquares.Witness.EdgeSieve.Edge01Abel.Fibre.Annular
