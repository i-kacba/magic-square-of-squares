# Runge fibers for the A and C frames

The four small functions are in the original coordinates
\(x=(a/\bar a)^2,\ y=(c/\bar c)^2\). The functions for A+++ and both C representatives are reciprocal and real on the unit torus. The function for A++− is antireciprocal and imaginary. The sums of absolute coefficients are 62, 50, 8 and 8. Exact Laurent division verifies all four one-sided presentations and their common integer scale 1. Distinct odd prime norms make the supports of \(a,\bar a,c,\bar c\) pairwise disjoint, so the four presentations force a Gaussian integer value.

## Exact fiber replay

[EFERungeACFibersSieve.py](../evidence/EFERungeACFibersSieve.py) verifies the four sign transports for each representative by exact polynomial comparison. It retains the coordinate multipliers when testing residues. For a modulus 64 reduction, multiplying a generator by a Gaussian unit leaves its phase unchanged and allows an odd real coordinate and even imaginary coordinate. Consequently the phase is
\[
  \frac{(1+it)^4}{(1+t^2)^2},\qquad t=0,2,\ldots,14\pmod{16}.
\]
Replacing an even \(t\) by \(t+16\) preserves the numerator and denominator modulo 64. At each inert prime, use all finite slopes and the infinite slope, which has phase 1. A prime-norm Gaussian integer cannot reduce to zero there, and its norm is a unit.

The coefficient sum bounds the Gaussian value on its real or imaginary axis. The replay tests every integer on that bounded axis modulo 64, 3, 11 and 19. Twelve of the sixteen orientations retain a single value each. For a surviving value it eliminates \(y\) by resultant over \(\mathbb Q(i)\), then takes the exact polynomial gcd on each \(x\)-slice. The cleared monomial is invertible on the torus. Every recovered phase has fourth power 1. The split component killing \(a^2\) sends \(\bar a^2\) to a unit, which excludes this for an odd prime norm. [Exact fiber log](../evidence/logs/EFERungeACFibersSieve.log) · [Lean torsion obstruction](../evidence/logs/EFERungeACFibersTorsion.log)

## Short certificate from the positive x chart

In that same split component the phase of \(a\) is zero and the phase of \(c\) has unit denominator. The positive x formula for \(H\), multiplied by \(y\), and the saturated curve can therefore be specialized at \(x=0\) modulo \(p^2\). For the unrotated representatives, the values simplify as follows.

| Function | Equation at \(x=0\) | Value at \(x=0\) | Consequence for the real axis coordinate \(k\) |
| --- | --- | --- | --- |
| A+++ | \(y^2=-1\) | \(2y\) | \(p^2\mid k^2+4\) |
| A++− | \(y^2=-1\) | \(-12y\) | \(p^2\mid k^2-144\) |
| C−++ | \(y^2=2\) | \(-y\) | \(p^2\mid k^2-2\) |
| C−−− | \(y^2=-2\) | \(-y\) | \(p^2\mid k^2+2\) |

The Lean face calculation uses the sixteen transported coefficient lists in EFERungeACSmallCharts. In the twisted forms the common factor \(i\) is removed from the value, which switches the real and imaginary axes. The square of the coordinate \(k\) has the same divisibility condition in the transported form. Symmetric values are congruent to their values at \((1,1)\) modulo 64. Antisymmetric values are multiples of 16. Together with the coefficient bounds and \(p\ge5\) these conditions give a finite integer certificate.

The kernel-checked endpoint is `ThreePrimeResidual.EFERunge.ACFibers.determinant_ne_zero`. It applies to all signs and every choice of generators of distinct odd prime norms. The final axiom audit reports `propext`, `Classical.choice` and `Quot.sound`. [Theorem](../lean/MagicSquareResearch/EFERungeACFibersExclusion.lean) · [Lean audit](../evidence/logs/EFERungeACFibersAudit.log)
