# Congruences for the unit-abscissa seed

Write the slope as z=a/b and a finite projective abscissa as X=U/V=x². The seed X=1 and the point at infinity give the initial adjacent pair (1:0),(1:1). The integer differential-addition recurrence in [SeedOrbitModEight.lean](../lean/MagicSquareResearch/SeedOrbitModEight.lean) reads the binary digits of the index n. Its adjacent pair has indices n and n+1.

If 4 divides a and b is odd, at every index U≡1 and V≡n² modulo 16. The duplication and adjacent-addition identities preserve these two congruences because a²≡0 and b⁴≡1 modulo 16. The center test C=2(1+x²)(z²+x²) forces
```text
2(U+V)(a²V+b²U) = C(bV)²
```
to be an integer square. After reduction modulo 32 this gives a square congruent to 2(1+n²)b², which forces n≡1 or 7 modulo 8. This condition excludes every even index and both odd classes 3 and 5 for this seed, at every height. [Kernel audit](../evidence/logs/SeedOrbitModEight.log)

More generally, let m divide a² and let b be a unit modulo m. The theorem `ladder_scaled` gives (U,V)=(u,n²u) in ℤ/mℤ for some unit u. The three tests C and C±8x²z imply that all of
```text
2(1+n²),   2(1+n²)+8(a/b)n²,   2(1+n²)−8(a/b)n²
```
are squares modulo m. This follows by clearing the square denominator (bV)² before reduction, then removing the square of the unit bu. It includes cases where V vanishes modulo m. In particular 3∣a and 3∤b exclude 3∣n. If 5 divides a exactly once and 5∤b, the tests modulo 25 leave n≡±1 modulo 5. For n≡±2 modulo 5 the center would have to vanish modulo 25; adding 8(a/b)n² gives a nonzero multiple of 5 modulo 25, which cannot be square. [Formal sieve and both corollaries](../lean/MagicSquareResearch/SeedOrbitPrimePowers.lean) · [Kernel audit](../evidence/logs/SeedOrbitPrimePowers.log)

For 4∣a, b odd and ab≠0, each rational y with y²=1+(a/b)² gives the seed P=(1,y) on Y²=X³+(a/b)²X. The nonzero projective vectors from the recurrence represent the abscissae of nP and (n+1)P in the elliptic-curve group. The seed has infinite order. Thus the restrictions apply to actual multiples of P, at arbitrary height. Other rational points on the same curve require separate arguments. [Group interpretation and infinite order](SeedOrbitGroup.md) · [Five square tests and regularity conditions](../lean/MagicSquareResearch/CoupledAbscissa.lean)

## Reciprocal slopes and exact local conditions

The involution (x,z) ↦ (1/x,1/z) preserves all five square tests and regularity. At odd indices it interchanges the two projective coordinates of the ladder up to a nonzero common scale. This also imposes the three square tests modulo every divisor m of b² for which a is a unit. The coefficient of the offset term then uses b/a modulo m. The theorem applies to each integer multiple nP, including negative n. [Reciprocity of the ladder](../lean/MagicSquareResearch/SeedOrbitReciprocal.lean) · [Both legs](../lean/MagicSquareResearch/SeedOrbitBothLegs.lean)

Suppose an odd prime p divides one of a,b exactly once and is prime to the other. Write j for the quotient of the divisible leg by the unit leg in ℤ/p²ℤ. Then j is nonzero and j²=0. The three reduced tests modulo p² hold exactly when 2(1+n²) is a nonzero square modulo p. If the center vanished modulo p, the square center and the square with the plus sign would both vanish modulo p². Subtraction and the center equation would give 8j=0. Conversely each shifted value reduces to the same nonzero square modulo p, whose root lifts modulo p² by a single correction using the inverse of twice the root. [Local equivalence](../lean/MagicSquareResearch/SeedOrbitRegularResidues.lean) · [Audit](../evidence/logs/SeedOrbitRegularResidues.log)

At slope 20/21 the necessary classes are n≡±1 modulo 8, n≠0 modulo 3, n≡±1 modulo 5 and n≡0,±1 modulo 7. These four filters leave 24 of the 840 residue classes by the Chinese remainder theorem. For every fixed slope covered here, the full collection of leg tests and the mod-eight filter admits all n≡±1 modulo 8a²b². For these indices n²≡1 at every leg modulus and 2+2kj is an explicit square root of the form with shift k=0,±1. Passing these tests leaves the rational square conditions open. [Integer multiples and surviving classes](../lean/MagicSquareResearch/SeedOrbitBothLegs.lean) · [Audit](../evidence/logs/SeedOrbitBothLegs.log)
