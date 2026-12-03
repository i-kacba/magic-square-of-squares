import MagicSquareResearch.FourPrimeHadamard

/-! Exact controls for deductions from the two Hadamard discriminants. -/
namespace ThreePrimeResidual.Physical.Binary.FourPrime.AllUnit.Hadamard

open MagicSquareCenter

/-- Primitivity and equal norm alone allow a nonzero square discriminant. -/
theorem primitive_square_control :
    let P : G := ⟨559,456⟩
    let Q : G := ⟨721,24⟩
    Nat.Coprime P.re.natAbs P.im.natAbs ∧ Nat.Coprime Q.re.natAbs Q.im.natAbs ∧
    normZ P=normZ Q ∧ discriminant P Q=103103^2 := by decide +kernel

/-- Distinct prime generator norms, even in a pair of norm 1 modulo 8,
do not make the two factors in the discriminant coprime. -/
theorem prime_pair_gcd_control :
    let a : G := ⟨5,2⟩
    let b : G := ⟨1,-6⟩
    let P := a^4*b^4
    let Q := a^4*star (b^4)
    normZ a=29 ∧ normZ b=37 ∧
    (31:ℤ)∣P.re^2-P.im^2 ∧ (31:ℤ)∣Q.re*Q.im ∧ discriminant P Q<0 := by
  decide +kernel

/-- The extra product condition is genuinely stronger than the three
fourth-power tests at the center prime 401. -/
theorem fourth_powers_only_401 :
    ∃ t : ZMod 401, t^100=1 ∧ (1+t)^100=1 ∧ (1-t)^100=1 := by
  exact ⟨178,by decide +kernel⟩

/-- The local constraint has nonzero solutions at other center primes. -/
theorem local_survivor_113 :
    let t : ZMod 113 := 15
    t^28=1 ∧ (1+t)^28=1 ∧ (1-t)^28=1 ∧ (t*(1-t^2))^14=1 := by decide +kernel

#print axioms primitive_square_control
#print axioms prime_pair_gcd_control
#print axioms fourth_powers_only_401
#print axioms local_survivor_113

end ThreePrimeResidual.Physical.Binary.FourPrime.AllUnit.Hadamard

