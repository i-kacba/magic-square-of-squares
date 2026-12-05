# Full prime profile of a physical \(24/25\) edge

For an original integer magic square with distinct positive square cells and center \(e^2\), normalize either signed \(24/25\) edge and pull back the primitive representative. Its center root is \(5f\), and \(5f\mid e\) at every scale. The four blocks in the height identity are \(D,\lvert A\rvert,\lvert B\rvert/2,\lvert C\rvert/2\), where \(A,B,C\) are the signed reduced numerators of the coupled quartics and \(D\) is their common denominator. The identity
\[
f=D\lvert A\rvert(\lvert B\rvert/2)(\lvert C\rvert/2)
\]
has pairwise coprime factors greater than one. [Physical profile](../lean/MagicSquareResearch/EdgeFullPhysicalProfile.lean)

Every prime divisor of each block is \(1\bmod8\) and divides \(e\). The respective lower bounds are \(1409,3049,19441,12289\). The finite bounds use the full local minimum and its necessity for the reduced lift. The denominator bound uses the full infinity minimum. Thus the original center root satisfies
\[
e\ \ge\ 5(1409)(3049)(19441)(12289)
  =5\,131\,845\,421\,162\,045.
\]
There are four distinct prime divisors with their corresponding block bounds, in addition to the divisor \(5\). [Board statements](../lean/MagicSquareResearch/EdgeFullPhysicalProfile.lean) · [Finite minima](../lean/MagicSquareResearch/EdgeFinitePoleFullControls.lean)

If the original center lacks this prime profile, including when its root is smaller than the displayed bound, all four reduced normalized offset numerators have a prime divisor at least \(5\). The offsets are \(a,b,a+b,a-b\), divided by \(e^2\), where \(a\) and \(b\) are the two top corner displacements from the center. [Four numerator theorem](../lean/MagicSquareResearch/EdgeFullPhysicalProfile.lean)

## The denominator endpoint

At every nonzero \(z\in p\mathbf Z_p\), the normalized infinity equations, including both quartics, both curve equations, the four cover factors and all six signed square tests, are solvable exactly when \(\operatorname{PolePrime}(p)\) holds. The factor and quartic reductions force \(-1\) and \(2\) to be squares, so \(p\equiv1\bmod8\). The signed tests force \(6545\) to be square. Together with the quartic and factor classes this gives the classes of \(5,7,17\) in \(\operatorname{PolePrime}\). Conversely the criterion yields all unit factor roots and lifts by Hensel's lemma. The exceptional coefficient primes and \(2\) are excluded by reduction of the normalized equations. [Exact local criterion](../lean/MagicSquareResearch/EdgeFullPhysicalInfinity.lean)

The least prime is \(1409\), with a full \(\mathbf Q_{1409}\) point at \(z=1409\). The endpoint attainments apply to separate \(p\)-adic disks. [Local endpoint](../lean/MagicSquareResearch/EdgeFullPhysicalInfinity.lean) · [Existing modular control](../lean/MagicSquareResearch/EdgeDenominatorTestsBranch.lean)

[Infinity axiom audit](../evidence/EdgeFullPhysicalInfinityLean.log) · [Physical profile axiom audit](../evidence/EdgeFullPhysicalProfileLean.log)
