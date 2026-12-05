# Primitive center roots at the edge 24/25

Let the center be $e^2$. Fix either edge displacement $u=a+b$ or $u=a-b$ at $|u|/e^2=24/25$, and let $w$ be the other edge displacement. Then $e=5f$ and the six remaining square tests use $v=w/f^2$ in $(-25,25)$. On a primitive board $v$ has reduced denominator exactly $f^2$. Indeed, an odd prime dividing both $f$ and $w$ divides both edge displacements, contradicting primitivity. Every prime of $f$ is $1\bmod 8$, since it divides the fixed edge. In particular $5\nmid f$. [Grid and valuation lemmas](../lean/MagicSquareResearch/EdgePoleCenterGrid.lean)

Conversely, the six tests imply $\operatorname{den}(v)=f^2$ and $\operatorname{num}(v)=2k$. The square $25+v$ gives the square denominator. The test $2(26+v)$ gives the even numerator. Taking $a=12f^2+k$ and $b=12f^2-k$ constructs the board at root $5f$. Its fixed column has entries $f^2,25f^2,49f^2$. Any common prime would divide $f^2$ and the difference $a-b=\operatorname{num}(v)$, contradicting reduction of the fraction. Strict distinctness holds exactly when $v^2\ne576$. [Reconstruction](../lean/MagicSquareResearch/EdgePoleReconstruction.lean) · [Equivalence](../lean/MagicSquareResearch/EdgePolePrimitiveEquivalence.lean)

On the quartic cover put $D=\operatorname{den}(R)$. At $p\mid D$ the cubic has $2v_p(y)=3v_p(t)$, while the four factors of the quartic give $2v_p(y)+2v_p(v)=4v_p(t)$. Since $t=1309R^4$ and $p\nmid 2\cdot1309$, this yields $v_p(v)=2v_p(R)$. A distinct grid therefore forces $D>1$, $D\mid f$ and, at primitive height, $\gcd(D,f/D)=1$. Each prime $p\mid D$ is $1\bmod8$, the residues $5,7,17$ are squares, and $77/5,17/5$ are nonzero fourth powers. Lean checks all $8i+1<1409$ for the necessary power conditions, and verifies that the prime 1409 satisfies the residue tests. This gives the sharp minimum for those tests. [Denominator exponents](../lean/MagicSquareResearch/EdgePoleCenterDen.lean) · [Minimum and control](../lean/MagicSquareResearch/EdgePolePrimeMinimum.lean)

Write $A,B,C$ for the signed numerators of $R,S,U$ over their common denominator $D$. The quartic and cubic imply $v^2+z^2=625$, where
\[
z=\frac{1309A^8-189D^8}{10(DABC)^2}.
\]
The two squared ordinates have the same reduced denominator because their sum is an integer. The integer quartics force the displayed numerator and denominator to have gcd 160. Both $B$ and $C$ contain exactly one factor of 2. At primitive height this gives the exact factorization
\[
 f=D\,|A|\,\frac{|B|}{2}\,\frac{|C|}{2}.
\]
Its four factors are pairwise coprime. The real interval gives $D<3|A|$, $D<|B|$ and $D<|C|$. Together with $D\ge1409$ this makes each factor greater than one. [Rational denominator](../lean/MagicSquareResearch/EdgePoleQuarticHeight.lean) · [Integral gcd](EdgePoleIntegerContent.md) · [Primitive product](../lean/MagicSquareResearch/EdgePoleFivePrimes.lean)

Every grid with either normalized edge fixed at $24/25$ in absolute value therefore has five distinct prime divisors of its center root $e$. One is 5, and a prime from each of the four factors of $f$ is $1\bmod8$. For an arbitrary integral scale the reconstructed primitive root divides $e$. The lower bounds below come from reducing the two homogeneous quartics at each prime. The minima refer to the displayed individual residue tests together with $p\equiv1\pmod8$ (the $D$ row also uses the pole square conditions above).

| Coordinate divisible by $p$ | Two necessary fourth powers modulo $p$ | Least prime passing these tests |
|---|---|---:|
| $D$ | $77/5,17/5$ | 1409 |
| $A$ | $3/5,63/5$ | 17 |
| $B/2$ | $-3/77,960/77$ | 521 |
| $C/2$ | $-63/17,-960/17$ | 41 |

The equations used for these tests are undivided identities in the residue field. A vanishing coefficient with nonzero right side excludes that prime. The remaining listed ratios are defined on every admissible prime for their row. Lean proves completeness below each minimum and checks explicit residues at the minimum. `edge_prime_profile` gives four distinct primes with these bounds on the actual root, in addition to its divisor 5. [Residue tests](../lean/MagicSquareResearch/EdgePoleNumeratorPrimes.lean) · [Prime profile and all-scale support](../evidence/logs/EdgePoleFivePrimes.log)

`four_large_primes_of_missing_profile` gives a prime divisor at least 5 in each of the four reduced offset numerators whenever $e$ cannot supply the five distinct primes with the indicated bounds. `four_large_primes_of_small_support` specializes this to cases where $e$ has at most three distinct prime divisors congruent to 1 modulo 8, including roots of arbitrary multiplicity. `four_large_primes_of_center` applies to the original eight-line grid at every scale. Each of the four reduced offset numerators has a prime divisor at least 5 whenever $e$ has no divisor $5p$ with a prime $p$ satisfying the pole conditions above. On a primitive board the same conclusion holds if $e$ fails the stated $5f$ support condition. The general four-numerator theorem still requires excluding a noncolliding rational lift with the required center support. [Center theorem](../lean/MagicSquareResearch/EdgePoleCenterComplete.lean) · [Kernel audit](../evidence/logs/EdgePoleCenterComplete.log)
