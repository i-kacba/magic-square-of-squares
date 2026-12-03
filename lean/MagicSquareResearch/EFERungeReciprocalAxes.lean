import MagicSquareResearch.EFERungeForms
import MagicSquareResearch.EFERungeBDLaurent

namespace ThreePrimeResidual.EFERunge
open EFERungeBD EFEPhaseFibers
open scoped ComplexConjugate

private theorem toC (z : G) : intoComplex (emb z)=(z:ℂ) := IsFractionRing.lift_algebraMap ..

private theorem bar_phase (a : G) : conj (intoComplex (phase a)) = (intoComplex (phase a))⁻¹ := by
  simp [phase,map_div₀,map_pow,toC,GaussianInt.toComplex_star,inv_div]

theorem reflected_value (P : Terms) (a c : G) :
    conj (intoComplex (eval (phase a) (phase c) P)) =
    intoComplex (eval (phase a) (phase c) (reflect P)) := by
  induction P with
  | nil => simp [reflect]
  | cons m ms ih =>
    rw [show reflect (m::ms) = (-m.1,-m.2.1,m.2.2)::reflect ms by rfl,eval_cons,eval_cons]
    simp only [map_add,ih,termEval,map_mul,map_intCast,map_zpow₀,bar_phase,inv_zpow,zpow_neg,map_inv₀]

theorem reciprocal_axes (P : Terms) (a c : G) :
    (∀ z : G, eval (phase a) (phase c) (P ++ reflect P)=emb z → z.im=0) ∧
    (∀ z : G, eval (phase a) (phase c) (P ++ neg (reflect P))=emb z → z.re=0) := by
  have bar := reflected_value P a c
  constructor
  · intro z hz
    rw [eval_append] at hz
    have e := congrArg intoComplex hz
    rw [map_add,←bar,toC] at e
    have H := congrArg Complex.im e
    rw [Complex.add_im,Complex.conj_im,add_neg_cancel,←GaussianInt.intCast_im] at H
    exact_mod_cast H.symm
  · intro z hz
    rw [eval_append,eval_neg] at hz
    have e := congrArg intoComplex hz
    rw [map_add,map_neg,←bar,toC] at e
    have H := congrArg Complex.re e
    rw [Complex.add_re,Complex.neg_re,Complex.conj_re,add_neg_cancel,←GaussianInt.intCast_re] at H
    exact_mod_cast H.symm

#print axioms reciprocal_axes
end ThreePrimeResidual.EFERunge
