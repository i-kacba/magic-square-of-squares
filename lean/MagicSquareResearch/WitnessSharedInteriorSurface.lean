import MagicSquareResearch.WitnessDoubleInteriorTwoFree

/-! Uniform exclusion of the six linear factors of the shared-interior determinant. -/
namespace MagicSquareCenter.Witness.SharedInteriorSurface

open ThreePrimeResidual
open ThreePrimeResidual.FullPrime (primitive_gaussian_power primitive_norm_of_parallel proj primitiveNorm)

/-- Homogenized equations of the six generic rational directions. -/
def LinearDirection (X Y : G) : Prop :=
  X.re*Y.im = X.im*Y.re ∨
  X.re*Y.im = -(X.im*Y.re) ∨
  X.im*Y.im = X.re*Y.re ∨
  X.im*Y.im = -(X.re*Y.re) ∨
  (X.re-X.im)*Y.im = (X.re+X.im)*Y.re ∨
  (X.re+X.im)*Y.im = (X.im-X.re)*Y.re

private theorem mod2_table : ∀ a b : ZMod 2, a^2+b^2=1 →
    a*a-b*b=1 ∧ a*b+b*a=0 := by decide +kernel

private theorem square_mod2 {p : ℕ} {a : G} (N : normZ a=(p:ℤ)) (odd : p%2=1) :
    ((a^2).re:ZMod 2)=1 ∧ ((a^2).im:ZMod 2)=0 := by
  have P : ((p:ℤ):ZMod 2)=(1:ℤ) := by
    apply (ZMod.intCast_eq_intCast_iff' (p:ℤ) 1 2).mpr
    exact_mod_cast odd
  have E := congrArg (fun z : ℤ => (z:ZMod 2)) N
  simp only [normZ,Int.cast_add,Int.cast_pow,P] at E
  have T := mod2_table a.re a.im E
  simpa [pow_two,Zsqrtd.re_mul,Zsqrtd.im_mul,sub_eq_add_neg] using T

private theorem same_primitive_norm {X Y : G} {p q : ℕ}
    (cX : X.re.natAbs.Coprime X.im.natAbs) (cY : Y.re.natAbs.Coprime Y.im.natAbs)
    (N : normZ X=(p:ℤ)^2) (M : normZ Y=(q:ℤ)^2) (qpos : 0<q)
    (col : proj X Y=0) : p=q := by
  have ny : Y≠0 := by
    intro e
    rw [e] at M
    have n : (0:ℤ) < q := by exact_mod_cast qpos
    have zn : normZ (0:G)=0 := by decide
    rw [zn] at M
    nlinarith
  have E := primitive_norm_of_parallel cX ny col
  have H : Int.gcd Y.re Y.im=1 := cY
  have e : q^2=p^2 := by
    simpa [primitiveNorm,H,N,M,Int.natAbs_pow] using E
  nlinarith

/-- Every point on a linear component violates the odd, distinct prime norms. -/
theorem no_linear_direction {P Q : G} {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (op : p%2=1) (oq : q%2=1)
    (np : normZ P=(p:ℤ)) (nq : normZ Q=(q:ℤ)) (different : p≠q) :
    ¬ LinearDirection (P^2) (Q^2) := by
  intro h
  have A := primitive_gaussian_power hp op np 2
  have B := primitive_gaussian_power hq oq nq 2
  have pN : normZ (P^2)=(p:ℤ)^2 := by rw [normZ_pow,np]
  have qN : normZ (Q^2)=(q:ℤ)^2 := by rw [normZ_pow,nq]
  have pPar := square_mod2 np op
  have qPar := square_mod2 nq oq
  rcases h with h|h|h|h|h|h
  · apply different (same_primitive_norm A B pN qN hq.pos ?_)
    simp only [proj,Zsqrtd.im_mul,Zsqrtd.re_star,Zsqrtd.im_star]
    linear_combination h
  · have C : (star (Q^2)).re.natAbs.Coprime (star (Q^2)).im.natAbs := by
      simpa only [Zsqrtd.re_star,Zsqrtd.im_star,Int.natAbs_neg] using B
    apply different (same_primitive_norm A C pN ((normZ_star _).trans qN) hq.pos ?_)
    simp only [proj,Zsqrtd.im_mul,Zsqrtd.re_star,Zsqrtd.im_star]
    linear_combination -h
  all_goals
    have E := congrArg (fun z : ℤ => (z:ZMod 2)) h
    norm_num [pPar.1,pPar.2,qPar.1,qPar.2] at E

#print axioms no_linear_direction

end MagicSquareCenter.Witness.SharedInteriorSurface
