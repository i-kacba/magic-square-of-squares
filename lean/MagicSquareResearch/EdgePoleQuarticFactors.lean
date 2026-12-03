import MagicSquareResearch.EdgePoleQuarticGrid

/-! The primitive center product and the four disjoint prime divisors it carries. -/
namespace MagicSquareCenter.EdgePole

/-- Prime divisors of the center root which are one modulo eight. -/
def oneModEight (e : ℕ) := e.primeFactors.filter (fun p => p%8=1)

theorem quartic_root_product {f : ℕ} {R S U : ℚ}
    (height : let N := 1309*R.num^8-189*(R.den:ℤ)^8
              let m := 10*((R.den:ℤ)*R.num*S.num*U.num).natAbs^2
              f^2=m/m.gcd N.natAbs)
    (content : Nat.gcd (1309*(R.num.natAbs:ℤ)^8-189*(R.den:ℤ)^8).natAbs
      (10*(R.den*R.num.natAbs*S.num.natAbs*U.num.natAbs)^2)=160)
    (bs : 2∣S.num.natAbs) (cu : 2∣U.num.natAbs) :
    f=R.den*R.num.natAbs*(S.num.natAbs/2)*(U.num.natAbs/2) := by
  dsimp only at height
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at height
  have E : (R.num.natAbs:ℤ)^8=R.num^8 := by
    rw [Int.natCast_natAbs,←abs_pow,abs_of_nonneg (by positivity)]
  rw [E,Nat.gcd_comm] at content
  rw [content] at height
  obtain ⟨b,hb⟩ := bs
  obtain ⟨c,hc⟩ := cu
  rw [hb,hc] at height ⊢
  simp only [Nat.mul_div_cancel_left _ (by decide : 0<2)]
  have scale : 10*(R.den*R.num.natAbs*(2*b)*(2*c))^2=
      (R.den*R.num.natAbs*b*c)^2*160 := by ring
  rw [scale,Nat.mul_div_cancel _ (by decide)] at height
  exact Nat.pow_left_injective (by decide : 2≠0) height

#print axioms quartic_root_product
end MagicSquareCenter.EdgePole
