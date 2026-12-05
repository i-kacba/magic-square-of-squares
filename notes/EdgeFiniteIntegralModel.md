# Integer square tests at the edge 24/25

Fix either edge displacement of a positive, pairwise distinct square grid at absolute value $24e^2/25$, where $e^2$ is the center. Such a grid exists if and only if there are integers $A,B,C,D$ satisfying the two quartics and the four square tests below with $A^2\ne D^2$. Existence of these integers remains open.

The two homogeneous quartics are
$$
77A^4+3D^4=5B^4,\qquad 17A^4+63D^4=5C^4.
$$
Write
$$
\begin{aligned}
K&=DABC, &H&=10K^2,\\
N&=1309A^8-189D^8,\\
M&=1309A^8+102A^4D^4+189D^8,\\
L&=1309A^8+9702A^4D^4+189D^8 .
\end{aligned}
$$
Require each of
$$
1250K^2+5N,\quad 1250K^2-5N,\quad 2600K^2+10M,\quad 7400K^2+10L
$$
to be an integer square. The tuple may be given at any integral scale. The forward proof takes the signed numerators and common denominator of the quartic cover. In the reverse direction, divide the first two square roots by $5K$, obtaining $i,j$ with $i^2=50+2N/H$ and $j^2=50-2N/H$. Then $v=ij/2$ satisfies $v^2=625-(N/H)^2$. The quartics give $(M/H)^2=(N/H)^2+51$ and $(L/H)^2=(N/H)^2+4851$. The last two tests and these identities imply all six individual rational square conditions, which reconstruct a primitive grid. The excluded value $N^2=49H^2$ corresponds to collision. The control $A=D=1, B=C=2$ passes the four tests with square roots $160,120,240,480$ and has precisely this value. [Equivalence and control](../lean/MagicSquareResearch/EdgeFiniteGridCriterion.lean) · [Square identities](../lean/MagicSquareResearch/EdgeFiniteIntegralModel.lean)

The interval and nonzero denominator follow from the tests off the diagonal. If $K=0$, the first two squares are opposites, forcing $N=0$. If $N/H=0$, then $(M/H)^2=51$. At the endpoints $(N/H)^2=625$, the positive-side test on $M/H$ would require 52 to be a rational square. On the two quartics the collision polynomial factors as
$$
N^2-49H^2=(A^4-D^4)(1309A^4-189D^4)
          (1309A^8+1302A^4D^4+189D^8).
$$
The second factor can vanish with $D\ne0$ only if $27/187$ is a rational square. The last factor is positive away from $A=D=0$. Thus collision is equivalent to $A^2=D^2$ even before imposing the four square tests. Proving that every integral solution of the tests lies on this diagonal would exclude this edge at all heights. [Kernel proof](../lean/MagicSquareResearch/EdgeFiniteCollisionLocus.lean)

## Prime divisors of the center

For a prime $p$ dividing a numerator block of the reconstructed primitive grid, $D$ is a unit modulo $p$. The first square reduces to $5N$. At $p\mid A$ it gives the square class $-945$ after division by $D^8$. The quartics give $77N=-14400D^8$ at $p\mid B$, and $17N=302400D^8$ at $p\mid C$. Multiplying the square by $77^2$ or $17^2$ and dividing by $(120D^4)^2$ gives the other two classes below. The divisors considered are $1\bmod8$, so 120 is invertible. [Residue-field proof](../lean/MagicSquareResearch/EdgeFiniteSquareClasses.lean)

| Block | Necessary fourth powers | Additional square | Least prime passing these tests and $p\equiv1\pmod8$ |
| --- | --- | --- | ---: |
| $\lvert A\rvert$ | $3/5,63/5$ | $-945$ | 3049 |
| $\lvert B\rvert/2$ | $-3/77,960/77$ | $-385$ | 4441 |
| $\lvert C\rvert/2$ | $-63/17,-960/17$ | $1785$ | 3137 |

The kernel checks the full range below each minimum by necessary exponent congruences. At the three endpoints it verifies explicit fourth and square roots. The denominator block $D$ retains the lower bound 1409. At primitive height $e=5D\lvert A\rvert(\lvert B\rvert/2)(\lvert C\rvert/2)$, and the four factors are pairwise coprime. At every scale the center root therefore has four distinct prime divisors with the respective bounds $1409,3049,4441,3137$, in addition to 5. In particular $e\ge299249693100485$ on this edge. When the center lacks this profile, every reduced numerator of the four physical displacements has a prime divisor at least 5. [Prime certificates](../lean/MagicSquareResearch/EdgeFinitePrimeMinima.lean) · [Original grid and all four displacements](../lean/MagicSquareResearch/EdgeFinitePrimeProfile.lean)
