import MagicSquareResearch.EFERungeACSmallCharts
import MagicSquareResearch.EFERungeDyadicSums
import MagicSquareResearch.EFERungeReciprocalAxes

namespace ThreePrimeResidual.EFERungeAC
open EFERungeBD EFEPhaseFibers

def halfTerms (d s t v : Bool) : Terms := (small d s t v).filter fun m =>
  decide (m.1>0 ∨ m.1=0 ∧ m.2.1>0)

def pairedTerms (P : Terms) (anti : Bool) : Terms :=
  P ++ (if anti then neg (reflect P) else reflect P)

def antisymmetric (d s t v : Bool) : Bool :=
  normalize (small d s t v ++ neg (pairedTerms (halfTerms d s t v) false)) != []

theorem pair_certificate (d s t v : Bool) :
    normalize (small d s t v ++
      neg (pairedTerms (halfTerms d s t v) (antisymmetric d s t v))) = [] := by
  cases d <;> cases s <;> cases t <;> cases v <;> decide +kernel

theorem dyadic_axis (d s t v : Bool) {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (po : p%2=1) (ro : r%2=1) {a c z : G} (na : normZ a=p) (nc : normZ c=r)
    (value : eval (phase a) (phase c) (small d s t v)=emb z) :
    if antisymmetric d s t v then z.re=0 ∧ (16:G) ∣ z
    else z.im=0 ∧ (64:G) ∣ z - ((2*EFERunge.coefficientSum (halfTerms d s t v):ℤ):G) := by
  let P := halfTerms d s t v
  have E := congrArg (eval (phase a) (phase c)) (pair_certificate d s t v)
  simp only [eval_normalize,eval_append,eval_neg,eval_nil,←sub_eq_add_neg,sub_eq_zero] at E
  have Q : eval (phase a) (phase c) (pairedTerms P (antisymmetric d s t v)) = emb z := E.symm.trans value
  have A := EFERunge.reciprocal_axes P a c
  have C := EFERunge.physical_congruences P hp hr po ro na nc
  cases e : antisymmetric d s t v with
  | false =>
    rw [e] at Q
    exact ⟨A.1 z Q,C.1 z Q⟩
  | true =>
    rw [e] at Q
    exact ⟨A.2 z Q,C.2 z Q⟩

#print axioms dyadic_axis
end ThreePrimeResidual.EFERungeAC
