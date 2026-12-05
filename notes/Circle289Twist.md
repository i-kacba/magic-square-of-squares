# Complete descent on the 289 fiber

For $d$ in $\{-1,119,161,-391\}$, let $E_d$ be the curve $y^2=x(x-64d)(x-289d)$. The only affine points with nonzero ordinate occur on $E_{-1}$. Their coordinates are $(136,\pm3400)$ and $(-136,\pm1224)$. On the unit circle, the two individual 240-corner tests select the four axis points. Adding the two 161-corner tests leaves $(0,1)$ and $(0,-1)$. [Unconditional Lean theorems](../lean/MagicSquareResearch/Circle289TwistEndpoint.lean)

## Upper halves and local classes

Write $F_d(x)=(x^2-18496d^2)^2/(4x(x-64d)(x-289d))$. For any finite point away from the three roots, all three differences at $F_d(x)$ are squares. If one vanishes, direct rational-square tests give the stated list of nonbranch points. This argument covers both signs of the original ordinate. The point at infinity and the three zero-ordinate branch points lie outside the nonbranch implication. [Doubling and branch cases](../lean/MagicSquareResearch/Circle289TwistBase.lean)

A split abscissa has three strictly positive square differences from the roots. Their positive square roots $p,q,r$ give an upper half with abscissa $u=(p+q)(p+r)$ and ordinate $u(q+r)>0$. Write $u=m/n$ in lowest terms with $n>0$. The cubic equation forces $n=Q^2$. The three translated cubic equations give positive squarefree representatives $k,j,l$ with $m=kR^2$, $m-64dn=jS^2$, $m-289dn=lT^2$, and $kjl$ a square. The proof bounds the prime support of each representative. [Homogeneous coordinates](../lean/MagicSquareResearch/Circle289TwistCoordinates.lean)

At each prime power $N$ in the sieve a unit $Q$ gives the affine chart after scaling by $Q^{-2}$. If $Q$ is a nonunit, primitivity forces $m,k,R$ to be units. Scaling by $R^{-2}$ gives normalized first coordinate $k$ and second coordinate $(Q/R)^2$. The latter vanishes modulo each odd $p^2$ and belongs to $\{0,4,16,36\}$ modulo 64. Lean checks that each residue mask contains the image of its full square polynomial modulo $N$. The intersection of the necessary conditions gives the following possibilities. [Local charts](../lean/MagicSquareResearch/Circle289TwistChart.lean)

| Twist | Possible classes on the upper component |
|---:|---|
| $-1$ | $(1,1,1)$, $(34,2,17)$ |
| $119$ | $(1,1,1)$, $(119,119,1)$ |
| $161$ | $(1,1,1)$, $(161,161,1)$ |
| $-391$ | $(1,1,1)$, $(1,391,391)$ |

## Termination and audit

Translation at the upper root handles the second class for the positive twists. Translation at zero handles the second class for $-391$. For $-1$, a secant through $(136,3400)$ gives a split representative whose doubled abscissa is $136^2/F_{-1}(u)$. In each case a split $x$ gives a split $s$ with $F_d(F_d(s))=F_d(x)$. [Translations](../lean/MagicSquareResearch/Circle289TwistTranslate.lean)

Reduction of an integral split abscissa modulo 128 gives $v_2(x)=0$ or $v_2(x)\ge6$. The duplication formula gives $v_2(F_d(x))<0$ for every split abscissa. Whenever $v_2(z)<0$, it also gives $v_2(F_d(z))=v_2(z)-2$. Thus the natural number $-v_2(F_d(s))$ is two smaller than $-v_2(F_d(x))$. A least such number would give a contradiction. [Dyadic descent](../lean/MagicSquareResearch/Circle289TwistDyadic.lean)

The audited declarations are `MagicSquareCircle289Individual.twist_points`, `MagicSquareCircle289Individual.individual_locus`, and `MagicSquareCircle289Individual.full_lifts`. Each uses only `propext`, `Classical.choice`, and `Quot.sound`. Lean checks the finite tables emitted by the generator. The earlier PARI quotient-rank calculations have their own external audit. [Lean audit and input hashes](../evidence/logs/Circle289TwistAudit.log)
