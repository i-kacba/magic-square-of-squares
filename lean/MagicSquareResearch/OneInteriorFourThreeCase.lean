import MagicSquareResearch.OneInteriorFourThreeGrid

/-! A signed corner assignment excluded by an extremal Gaussian valuation. -/
namespace MagicSquareCenter.OneInteriorFourThree
open ThreePrimeResidual ThreePrimeResidual.Physical.Binary

def cut03Sum (P : G) (A : Fin 3 → G) : G :=
  (residualWord P A 1)^2-(residualWord P A 0)^2-(residualWord P A 3)^2

def cut03Diff (P : G) (A : Fin 3 → G) : G :=
  -(residualWord P A 2)^2-(residualWord P A 0)^2+(residualWord P A 3)^2

private def remainder03 (Q T X Y Z S : G) : G :=
  -Q^5*X^2*Z^3 + Q^4*T*X^2*Z^2*S + Q^3*T^2*X*Y*Z^3 +
    Q^2*T^3*X^2*S^3 + Q*T^4*X*Y*Z*S^2 - T^5*X*Y*S^3 + T^5*Y^2*Z^2*S

private def core03 (Q T X Y Z S : G) : G := Q^5*X^3*Z*S^2+Y*remainder03 Q T X Y Z S

/-- This identity is in the original Gaussian ring. The three nonzero
factors arise after eliminating the middle block from both grid equations. -/
private theorem factor03 (P : G) (A : Fin 3 → G) :
    cut03Sum P A*star (cut03Diff P A)-star (cut03Sum P A)*cut03Diff P A =
      -((P^2*(A 2)^2-(star P)^2*(star (A 2))^2)*
        ((P^2)^2*(A 0)^2+((star P)^2)^2*(star (A 0))^2)*
        core03 (P^2) ((star P)^2) ((A 0)^2) ((star (A 0))^2) ((A 2)^2) ((star (A 2))^2)) := by
  let r₀ := P^3*star P*(A 0)^2*(A 2*star (A 2))
  let r₁ := P^4*(A 0)^2*(A 2)^2
  let r₂ := (star P)^4*(star (A 0))^2*(A 2)^2
  let r₃ := (star P)^4*(A 0*star (A 0))*(star (A 2))^2
  change (r₁^2-r₀^2-r₃^2)*star (-r₂^2-r₀^2+r₃^2)-
    star (r₁^2-r₀^2-r₃^2)*(-r₂^2-r₀^2+r₃^2)=_
  dsimp only [r₀,r₁,r₂,r₃,core03,remainder03]
  simp only [star_mul,star_pow,star_star,star_sub,star_neg,star_add]
  ring

theorem sq_not_dvd_one {X : G} (hx : 1<normZ X) : ¬X^2∣1 := by
  rintro ⟨q,E⟩
  have H := congrArg normZ E
  rw [normZ_mul,normZ_pow,show normZ (1:G)=1 by decide] at H
  have D : (normZ X)^2∣(1:ℤ) := ⟨normZ q,H⟩
  have L := Int.le_of_dvd (by decide : (0:ℤ)<1) D
  nlinarith only [L,hx,mul_nonneg (sub_nonneg.mpr hx.le) (sub_nonneg.mpr hx.le)]

theorem coprime_dvd_one {x y : G} (co : IsCoprime x y) (d : x∣y) : x∣1 :=
  co.dvd_of_dvd_mul_left (by simpa only [mul_one] using d)

/-- With canonical corners 0 and 3, the signed projections
`(r0²,r3²,r1²,-r2²)` are impossible at any height. -/
theorem signed_03_case_excluded {P : G} {A : Fin 3 → G}
    (blocks : Blocks A) (pPrim : EFEComposite.Primitive P)
    (pOdd : Odd (normZ P)) (pBig : 1<normZ P)
    (pCop : ∀ i, (normZ P).natAbs.Coprime (normZ (A i)).natAbs)
    (lock : cut03Sum P A*star (cut03Diff P A)=star (cut03Sum P A)*cut03Diff P A) : False := by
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
  have jn : Q*Z-T*S≠0 := by
    intro h
    have d : Q∣T*S := ⟨Z,(sub_eq_zero.mp h).symm⟩
    have c : IsCoprime Q (T*S) := (PP.pow_left.pow_right).mul_right (PC.pow_left.pow_right)
    exact sq_not_dvd_one pBig (coprime_dvd_one c d)
  have kn : Q^2*X+T^2*Y≠0 := by
    intro h
    have d : Q∣T^2*Y := ⟨-(Q*X),by linear_combination h⟩
    have t : IsCoprime Q (T^2) := by
      change IsCoprime (P^2) (((star P)^2)^2)
      exact PP.pow_left.pow_right.pow_right
    have co : IsCoprime Q (T^2*Y) := t.mul_right (PA.pow_left.pow_right)
    exact sq_not_dvd_one pBig (coprime_dvd_one co d)
  have hn : core03 Q T X Y Z S≠0 := by
    intro h
    have d : Y∣Q^5*X^3*Z*S^2 := by
      refine ⟨-remainder03 Q T X Y Z S,?_⟩
      unfold core03 at h
      linear_combination h
    have p : IsCoprime Y (Q^5) := AP.pow_left.pow_right.pow_right
    have a : IsCoprime Y (X^3) := AA.pow_left.pow_right.pow_right
    have c : IsCoprime Y Z := AC.pow_left.pow_right
    have cs : IsCoprime Y (S^2) := ACS.pow_left.pow_right.pow_right
    have co := (((p.mul_right a).mul_right c).mul_right cs)
    have big : 1<normZ (star (A 0)) := by rw [normZ_star]; exact blocks.big 0
    exact sq_not_dvd_one big (coprime_dvd_one co d)
  exact (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero jn kn) hn))
    ((factor03 P A).symm.trans (sub_eq_zero.mpr lock))

#print axioms signed_03_case_excluded
end MagicSquareCenter.OneInteriorFourThree

