import MagicSquareResearch.OneInteriorFourThreeCase

/-! The twelve sign assignments with a unique highest power in the first block. -/
namespace MagicSquareCenter.OneInteriorFourThree
open ThreePrimeResidual ThreePrimeResidual.Physical.Binary

def sumCut (i : Fin 12) (r : Fin 4 → G) : G :=
  match i.val with
  | 0 => -(r 1) - r 0 + r 3
  | 1 => r 1 - r 0 + r 3
  | 2 => -(r 1) - r 0 - r 3
  | 3 => r 1 - r 0 - r 3
  | 4 => -(r 0) - r 1 + r 3
  | 5 => r 0 - r 1 + r 3
  | 6 => -(r 0) - r 1 - r 3
  | 7 => r 0 - r 1 - r 3
  | 8 => -(r 0) - r 2 + r 3
  | 9 => r 0 - r 2 + r 3
  | 10 => -(r 0) - r 2 - r 3
  | _ => r 0 - r 2 - r 3

def diffCut (i : Fin 12) (r : Fin 4 → G) : G :=
  match i.val with
  | 0 => r 2 - r 0 - r 3
  | 1 => -(r 2) - r 0 - r 3
  | 2 => r 2 - r 0 + r 3
  | 3 => -(r 2) - r 0 + r 3
  | 4 => -(r 2) - r 1 - r 3
  | 5 => -(r 2) - r 1 - r 3
  | 6 => -(r 2) - r 1 + r 3
  | 7 => -(r 2) - r 1 + r 3
  | 8 => -(r 1) - r 2 - r 3
  | 9 => -(r 1) - r 2 - r 3
  | 10 => -(r 1) - r 2 + r 3
  | _ => -(r 1) - r 2 + r 3

private def raw (Q T X Y Z S : G) (j : Fin 4) : G :=
  match j.val with
  | 0 => Q^3*T*X^2*Z*S
  | 1 => Q^4*X^2*Z^2
  | 2 => T^4*Y^2*Z^2
  | _ => T^4*X*Y*S^2

private def outer (i : Fin 12) : G :=
  match i.val with
  | 0 => -1
  | 1 => -1
  | 2 => -1
  | 3 => -1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => -1
  | 9 => -1
  | 10 => -1
  | _ => -1

private def linearPlus (i : Fin 12) : Bool :=
  match i.val with
  | 0 => true
  | 1 => false
  | 2 => true
  | 3 => false
  | 4 => true
  | 5 => false
  | 6 => true
  | 7 => false
  | 8 => false
  | 9 => true
  | 10 => false
  | _ => true

private def useSecond (i : Fin 12) : Bool := decide (i.val<4)

private def secondPlus (i : Fin 12) : Bool := decide (i.val=0 ∨ i.val=3)

private def linear (i : Fin 12) (Q T Z S : G) : G :=
  if linearPlus i then Q*Z+T*S else Q*Z-T*S

private def optionalSquare (i : Fin 12) (Q T X Y : G) : G :=
  if useSecond i then
    if secondPlus i then Q^2*X+T^2*Y else Q^2*X-T^2*Y
  else 1


private def leading (i : Fin 12) (Q X Z S : G) : G :=
  Q^(if i.val<4 then 5 else 7)*X^(if i.val<4 then 3 else 4)*Z*S^2

set_option maxHeartbeats 1500000 in
private def lower (i : Fin 12) (Q T X Y Z S : G) : G :=
  match i.val with
  | 0 => -Q^5*X^2*Z^3 - Q^4*T*X^2*Z^2*S + Q^3*T^2*X*Y*Z^3 - Q^2*T^3*X^2*S^3 + Q*T^4*X*Y*Z*S^2 + T^5*X*Y*S^3 - T^5*Y^2*Z^2*S
  | 1 => Q^5*X^2*Z^3 - Q^4*T*X^2*Z^2*S + Q^3*T^2*X*Y*Z^3 - Q^2*T^3*X^2*S^3 + Q*T^4*X*Y*Z*S^2 - T^5*X*Y*S^3 - T^5*Y^2*Z^2*S
  | 2 => Q^5*X^2*Z^3 + Q^4*T*X^2*Z^2*S + Q^3*T^2*X*Y*Z^3 + Q^2*T^3*X^2*S^3 + Q*T^4*X*Y*Z*S^2 + T^5*X*Y*S^3 + T^5*Y^2*Z^2*S
  | 3 => -Q^5*X^2*Z^3 + Q^4*T*X^2*Z^2*S + Q^3*T^2*X*Y*Z^3 + Q^2*T^3*X^2*S^3 + Q*T^4*X*Y*Z*S^2 - T^5*X*Y*S^3 + T^5*Y^2*Z^2*S
  | 4 => 2*Q^7*X^3*Z^3 - Q^6*T*X^3*Z^2*S + Q^5*T^2*X^3*Z*S^2
     - Q^4*T^3*X^3*S^3 - Q^4*T^3*X^2*Y*Z^2*S + Q^3*T^4*X^2*Y*Z*S^2
     + Q^3*T^4*X*Y^2*Z^3 - Q^2*T^5*X*Y^2*Z^2*S + Q*T^6*X*Y^2*Z*S^2
     - 2*T^7*X*Y^2*S^3 - T^7*Y^3*Z^2*S
  | 5 => 2*Q^7*X^3*Z^3 + Q^6*T*X^3*Z^2*S + Q^5*T^2*X^3*Z*S^2
     + Q^4*T^3*X^3*S^3 + Q^4*T^3*X^2*Y*Z^2*S + Q^3*T^4*X^2*Y*Z*S^2
     + Q^3*T^4*X*Y^2*Z^3 + Q^2*T^5*X*Y^2*Z^2*S + Q*T^6*X*Y^2*Z*S^2
     + 2*T^7*X*Y^2*S^3 + T^7*Y^3*Z^2*S
  | 6 => -2*Q^7*X^3*Z^3 + Q^6*T*X^3*Z^2*S - Q^5*T^2*X^3*Z*S^2
     + Q^4*T^3*X^3*S^3 - Q^4*T^3*X^2*Y*Z^2*S + Q^3*T^4*X^2*Y*Z*S^2
     - Q^3*T^4*X*Y^2*Z^3 + Q^2*T^5*X*Y^2*Z^2*S - Q*T^6*X*Y^2*Z*S^2
     + 2*T^7*X*Y^2*S^3 - T^7*Y^3*Z^2*S
  | 7 => -2*Q^7*X^3*Z^3 - Q^6*T*X^3*Z^2*S - Q^5*T^2*X^3*Z*S^2
     - Q^4*T^3*X^3*S^3 + Q^4*T^3*X^2*Y*Z^2*S + Q^3*T^4*X^2*Y*Z*S^2
     - Q^3*T^4*X*Y^2*Z^3 - Q^2*T^5*X*Y^2*Z^2*S - Q*T^6*X*Y^2*Z*S^2
     - 2*T^7*X*Y^2*S^3 + T^7*Y^3*Z^2*S
  | 8 => -Q^7*X^3*Z^3 - 2*Q^6*T*X^3*Z^2*S - 2*Q^5*T^2*X^3*Z*S^2
     - 2*Q^4*T^3*X^3*S^3 + Q^4*T^3*X^2*Y*Z^2*S + Q^3*T^4*X^2*Y*Z*S^2
     - 2*Q^3*T^4*X*Y^2*Z^3 - 2*Q^2*T^5*X*Y^2*Z^2*S - 2*Q*T^6*X*Y^2*Z*S^2
     - T^7*X*Y^2*S^3 + T^7*Y^3*Z^2*S
  | 9 => -Q^7*X^3*Z^3 + 2*Q^6*T*X^3*Z^2*S - 2*Q^5*T^2*X^3*Z*S^2
     + 2*Q^4*T^3*X^3*S^3 - Q^4*T^3*X^2*Y*Z^2*S + Q^3*T^4*X^2*Y*Z*S^2
     - 2*Q^3*T^4*X*Y^2*Z^3 + 2*Q^2*T^5*X*Y^2*Z^2*S - 2*Q*T^6*X*Y^2*Z*S^2
     + T^7*X*Y^2*S^3 - T^7*Y^3*Z^2*S
  | 10 => Q^7*X^3*Z^3 + 2*Q^6*T*X^3*Z^2*S + 2*Q^5*T^2*X^3*Z*S^2
     + 2*Q^4*T^3*X^3*S^3 + Q^4*T^3*X^2*Y*Z^2*S + Q^3*T^4*X^2*Y*Z*S^2
     + 2*Q^3*T^4*X*Y^2*Z^3 + 2*Q^2*T^5*X*Y^2*Z^2*S + 2*Q*T^6*X*Y^2*Z*S^2
     + T^7*X*Y^2*S^3 + T^7*Y^3*Z^2*S
  | _ => Q^7*X^3*Z^3 - 2*Q^6*T*X^3*Z^2*S + 2*Q^5*T^2*X^3*Z*S^2
     - 2*Q^4*T^3*X^3*S^3 - Q^4*T^3*X^2*Y*Z^2*S + Q^3*T^4*X^2*Y*Z*S^2
     + 2*Q^3*T^4*X*Y^2*Z^3 - 2*Q^2*T^5*X*Y^2*Z^2*S + 2*Q*T^6*X*Y^2*Z*S^2
     - T^7*X*Y^2*S^3 - T^7*Y^3*Z^2*S

private theorem conj_sum (i : Fin 12) (r : Fin 4 → G) :
    star (sumCut i r)=sumCut i (fun j => star (r j)) := by
  fin_cases i <;> simp [sumCut,star_sub,star_neg,star_add]

private theorem conj_diff (i : Fin 12) (r : Fin 4 → G) :
    star (diffCut i r)=diffCut i (fun j => star (r j)) := by
  fin_cases i <;> simp [diffCut,star_sub,star_neg,star_add]

set_option maxHeartbeats 3000000 in
private theorem polynomial_identity (i : Fin 12) (Q T X Y Z S : G) :
    sumCut i (raw Q T X Y Z S)*diffCut i (raw T Q Y X S Z) -
      sumCut i (raw T Q Y X S Z)*diffCut i (raw Q T X Y Z S) =
      outer i * linear i Q T Z S * optionalSquare i Q T X Y *
        (leading i Q X Z S+Y*lower i Q T X Y Z S) := by
  fin_cases i <;>
    simp [sumCut,diffCut,raw,outer,linear,linearPlus,optionalSquare,useSecond,secondPlus,
      leading,lower] <;> ring

private theorem raw_residual (P : G) (A : Fin 3 → G) (j : Fin 4) :
    (residualWord P A j)^2 =
      raw (P^2) ((star P)^2) ((A 0)^2) ((star (A 0))^2) ((A 2)^2) ((star (A 2))^2) j := by
  fin_cases j <;> simp [raw,residualWord] <;> ring

private theorem raw_star (Q T X Y Z S : G) (j : Fin 4) :
    star (raw Q T X Y Z S j) = raw (star Q) (star T) (star X) (star Y) (star Z) (star S) j := by
  fin_cases j <;> simp [raw,star_mul,star_pow] <;> ring

private theorem raw_expansion (i : Fin 12) (P : G) (A : Fin 3 → G) :
    sumCut i (fun j => (residualWord P A j)^2)*star (diffCut i (fun j => (residualWord P A j)^2)) -
       star (sumCut i (fun j => (residualWord P A j)^2))*diffCut i (fun j => (residualWord P A j)^2) =
    outer i * linear i (P^2) ((star P)^2) ((A 2)^2) ((star (A 2))^2) *
      optionalSquare i (P^2) ((star P)^2) ((A 0)^2) ((star (A 0))^2) *
      (leading i (P^2) ((A 0)^2) ((A 2)^2) ((star (A 2))^2) +
        ((star (A 0))^2)*lower i (P^2) ((star P)^2) ((A 0)^2) ((star (A 0))^2) ((A 2)^2) ((star (A 2))^2)) := by
  simp only [raw_residual,conj_sum,conj_diff,raw_star,star_pow,star_star]
  apply polynomial_identity

/-- Each case has a unique term of highest degree in the first block's
phase after the nonvanishing binomial factors are removed. A prime of
the conjugate of the first block then excludes the case at every height. -/
theorem excluded_signed_case (i : Fin 12) {P : G} {A : Fin 3 → G}
    (blocks : Blocks A) (pPrim : EFEComposite.Primitive P)
    (pOdd : Odd (normZ P)) (pBig : 1<normZ P)
    (pCop : ∀ i, (normZ P).natAbs.Coprime (normZ (A i)).natAbs)
    (lock : sumCut i (fun j => (residualWord P A j)^2)*star (diffCut i (fun j => (residualWord P A j)^2)) =
      star (sumCut i (fun j => (residualWord P A j)^2))*diffCut i (fun j => (residualWord P A j)^2)) : False := by
  let Q := P^2
  let T := (star P)^2
  let X := (A 0)^2
  let Y := (star (A 0))^2
  let Z := (A 2)^2
  let S := (star (A 2))^2
  have PP := cop_conj pPrim pOdd
  have PC : IsCoprime P (star (A 2)) := cop_gauss (by rw [normZ_star]; exact pCop 2)
  have PA : IsCoprime P (star (A 0)) := cop_gauss (by rw [normZ_star]; exact pCop 0)
  have AP : IsCoprime (star (A 0)) P := PA.symm
  have AA := (cop_conj (blocks.primitive 0) (blocks.odd 0)).symm
  have AC : IsCoprime (star (A 0)) (A 2) := cop_gauss (by rw [normZ_star]; exact blocks.cop 0 2 (by decide))
  have ACS : IsCoprime (star (A 0)) (star (A 2)) :=
    cop_gauss (by rw [normZ_star,normZ_star]; exact blocks.cop 0 2 (by decide))
  have outer_nz : outer i≠0 := by fin_cases i <;> decide
  have jn : linear i Q T Z S≠0 := by
    intro h
    have d : Q∣T*S := by
      unfold linear at h
      split at h
      · exact ⟨-Z,by linear_combination h⟩
      · exact ⟨Z,(sub_eq_zero.mp h).symm⟩
    have c : IsCoprime Q (T*S) := (PP.pow_left.pow_right).mul_right (PC.pow_left.pow_right)
    exact sq_not_dvd_one pBig (coprime_dvd_one c d)
  have kn : optionalSquare i Q T X Y≠0 := by
    intro h
    unfold optionalSquare at h
    split at h
    · have d : Q∣T^2*Y := by
        split at h
        · exact ⟨-(Q*X),by linear_combination h⟩
        · exact ⟨Q*X,by linear_combination -h⟩
      have t : IsCoprime Q (T^2) := PP.pow_left.pow_right.pow_right
      exact sq_not_dvd_one pBig (coprime_dvd_one (t.mul_right (PA.pow_left.pow_right)) d)
    · exact one_ne_zero h
  have hn : leading i Q X Z S+Y*lower i Q T X Y Z S≠0 := by
    intro h
    have d : Y∣leading i Q X Z S := ⟨-lower i Q T X Y Z S,by linear_combination h⟩
    have p : IsCoprime Y Q := AP.pow_left.pow_right
    have a : IsCoprime Y X := AA.pow_left.pow_right
    have c : IsCoprime Y Z := AC.pow_left.pow_right
    have cs : IsCoprime Y S := ACS.pow_left.pow_right
    have co : IsCoprime Y (leading i Q X Z S) :=
      ((p.pow_right.mul_right a.pow_right).mul_right c).mul_right cs.pow_right
    have big : 1<normZ (star (A 0)) := by rw [normZ_star]; exact blocks.big 0
    exact sq_not_dvd_one big (coprime_dvd_one co d)
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero outer_nz jn) kn) hn)
    ((raw_expansion i P A).symm.trans (sub_eq_zero.mpr lock))

#print axioms excluded_signed_case
end MagicSquareCenter.OneInteriorFourThree

