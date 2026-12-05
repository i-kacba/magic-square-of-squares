# The rational points of the individual 240/289 fiber

If rational numbers satisfy
\[
z^2+w^2=1,\qquad A^2=1+240w/289,\qquad B^2=1-240w/289,
\]
then \((z,w)\) is one of \((\pm1,0),(0,\pm1)\). All four occur. Adding the individual tests \(1\pm161z/289\) leaves exactly \((0,1),(0,-1)\). In particular the fixed triangle has no positive, noncolliding lift at any height. The argument applies to the actual corner roots before taking their product. [Lean endpoint](../lean/MagicSquareResearch/Circle289IndividualEndpoint.lean) · [2-descent program](../evidence/Circle289IndividualDescent.py) · [completed output](../evidence/logs/Circle289IndividualDescent.log)

## A split octic with four twists

Choose the nonnegative signs of \(A,B\). Since \(A^2+B^2=2\), the rational parameter \(t=(B-A)/(2+A+B)\) has positive denominator and
\[
 A=(1-2t-t^2)/(1+t^2),\qquad
 60w(1+t^2)^2=289t(t^2-1).
\]
In projective coordinates \(t=m/n\) with coprime integers \(m,n\), set
\[
 C=(16m^2-n^2)(m^2-16n^2),\qquad
 D=(25m^2-9n^2)(9m^2-25n^2).
\]
Then \(CD=(60z(m^2+n^2)^2)^2\). If any of the eight linear factors vanishes, \(z=0\) and \(w=\pm1\). The projective value \(n=0\) gives \(w=0\). The positive-root choice covers the whole circle projection. Restoring the signs gives 16 affine quadruples: four independent sign choices at each axis point. In the compactified octic, its two rational points at parameter infinity are already over \(w=0\). The projective circle itself has no rational point with vanishing homogenizing coordinate. [Parameter](../lean/MagicSquareResearch/Circle289Individual.lean) · [projective reduction](../lean/MagicSquareResearch/Circle289IndividualEndpoint.lean)

Suppose \(CD\ne0\). There is a common signed squarefree integer \(d\) with \(dC,dD\) integer squares, since their product is a square. Every prime of \(d\) divides both quartics. The identity
\[
 16D-225C=46529m^2 n^2,\qquad 46529=7\cdot17^2\cdot23
\]
bounds the support. A prime of both quartics dividing either coordinate would divide the other coordinate: at either axis the two leading coefficients are 16 and 225, which are coprime. Hence \(|d|\mid2737=7\cdot17\cdot23\). Modulo 5, \(C=(m^2-n^2)^2\) and \(D=(2mn)^2\), and at least one is nonzero. Thus \(d\) is a square modulo 5 and \(|d|\in\{1,119,161,391\}\). This support and the exclusion modulo 5 are proved in Lean. [Signed square classes](../lean/MagicSquareResearch/Circle289IndividualClasses.lean)

The identity \(C(m+n,n-m)=-D(m,n)\) gives a nonbranch point on \(v^2=dC(m,n)\) with the chosen sign \(d\in\{-1,119,161,-391\}\). The new coordinates can have zero denominator; this is a homogeneous identity and both axes are allowed. The map
\[
 X=136d\frac{4m-n}{m-4n},\qquad Y=\frac{2040dv}{(m-4n)^2}
\]
lands on \(E_d:Y^2=X(X-64d)(X-289d)\). Its denominator cannot vanish at a nonbranch point, and \(Y\ne0\). [Explicit map](../lean/MagicSquareResearch/Circle289IndividualEndpoint.lean)

## Full 2-descent

For finite nonbranch points on \(Y^2=\prod_{i=1}^3(X-e_i)\), the split Kummer map has coordinates \(X-e_i\) modulo squares. At a root \(e_j\), replace the zero coordinate with \(\prod_{i\ne j}(e_j-e_i)\). The identity maps to three trivial classes. The standard complete 2-descent theorem identifies the kernel with \(2E(\mathbb Q)\). In particular the number of rational classes is \(2^{r+2}\) by Mordell–Weil and the three rational nonidentity points of order two. This uses the algebraic rank and entails no analytic-rank assumption. [J. H. Silverman, *The Arithmetic of Elliptic Curves*, Chapters VIII and X](https://doi.org/10.1007/978-0-387-09494-6)

Here is the complete enumeration of possible classes. For \(X=m/n\) in lowest terms, \(n>0\), a prime of \(n\) has even valuation because the leading cubic term has strictly smallest valuation. Write each of \(m-e_i n\) and \(n\) as a signed squarefree integer times a square. The fourth class is 1. The first three represent the Kummer coordinates. At a prime outside the root differences, at most one of the four primitive linear forms can vanish modulo that prime. Their product is a square, so each valuation there is even. The signs come from the two real intervals where the cubic is positive. These arguments cover every numerator, every positive denominator, and both real components.

For each prime of a root difference, the program enumerates the primitive projective charts \((r,1)\) and \((1,r)\), with \(p\mid r\) in the second chart. Modulo \(p^2\), valuation 0 or 1 is determined for a nonzero residue, while the zero residue is allowed either parity. Only even total parity and an even denominator valuation are required. The program combines all parity masks and the real signs into global candidate tuples. For each candidate \(d_i\) it tests the simultaneous congruences \(m-e_i n\in d_i(\mathbb Z/M)^2\) and \(n\in (\mathbb Z/M)^2\) at every support prime, with \(M=64\) at 2 and \(M=p^2\) otherwise. Chart representatives are multiplied by every unit square class of \(\mathbb Z/M\). Thus a discarded tuple misses an entire local homogeneous space; a retained tuple need only pass these necessary congruences. Every retained class is actually realized by a torsion point. [Exact enumeration](../evidence/Circle289IndividualDescent.py) · [class lists and point counts](../evidence/logs/Circle289IndividualDescent.log)

| \(d\) | Kummer triples besides \((1,1,1)\) | \(E_d(\mathbb Q)\) |
|---:|---|---|
| −1 | \((-1,-1,1),(-34,-2,17),(34,2,17)\) | \(C_2\times C_4\) |
| 119 | \((1,-119,-119),(119,-1,-119),(119,119,1)\) | \(C_2\times C_2\) |
| 161 | \((1,-161,-161),(161,-1,-161),(161,161,1)\) | \(C_2\times C_2\) |
| −391 | \((-391,-391,1),(-391,-1,391),(1,391,391)\) | \(C_2\times C_2\) |

For the last three twists the listed classes are those of rational two-torsion. For \(d=-1\) the four affine points above \(X=\pm136\) have ordinates \(\pm3400\) above 136 and \(\pm1224\) above −136. They double to \((0,0)\). At good odd primes rational torsion injects into the reduced group; direct enumeration gives gcd 8 for \(d=-1\) and 4 for each other twist. Equivalently one can use only prime-to-characteristic injectivity, treating each possible torsion prime at the other good places in the log. This proves every group in the table. [Reduction and doubling checks](../evidence/logs/Circle289IndividualDescent.log)

At \(d=-1\), solving \(X=\pm136\) in the displayed map gives \(m=\pm n\). On the transformed chart this means one of the original coordinates vanishes. All these cases give \(w=0\). For \(z=\pm1\) the 161-corner squares would have to include \(128/289\), which is not a rational square. At \(z=0, w=\pm1\) the 240-corners are \((7/17)^2,(23/17)^2\), in either order. This completes the classification. [Lean endpoint](../lean/MagicSquareResearch/Circle289IndividualEndpoint.lean)

## Direct elliptic quotients and audit boundary

For each \(k\), the two sign cubics \((1-z^2)(1\pm kz)\) are isomorphic by reflection. The mixed-conic row uses \((289t^2+322t+289)(49t^2+529)\); the choices of signs are related by \(t\mapsto-t,1/t\). The rank intervals below have equal endpoints, and each torsion group was separately computed. The earlier preliminary quotients over \(z^2\) and the local restrictions at 17, 79 and 97 remain recorded in the existing fiber notes. [Existing controls](ExternalCircleBrief.md) · [PARI source](../evidence/Circle289IndividualQuotients.gp) · [PARI output](../evidence/logs/Circle289IndividualQuotients.log)

| Quotient | Rank | Rational torsion |
|---|---:|---|
| Sign cubic, 161/289 | 1 | \(C_2\times C_2\) |
| Even quartic, 161/289 | 1 | \(C_2\times C_8\) |
| Sign cubic, 240/289 | 1 | \(C_2\times C_4\) |
| Even quartic, 240/289 | 2 | \(C_2\times C_4\) |
| Mixed pair on the conic | 3 | \(C_2\times C_2\) |

Lean verifies the reduction from the original rational inputs, the square-class support, the projective map and its exceptional cases, and the implication from the explicitly quantified four-curve statement `TwistPoints` to the classification. The torsion-coordinate tangent identities and the good-reduction counts used for the torsion bounds are also checked in [Lean](../lean/MagicSquareResearch/Circle289IndividualTorsion.lean). The finite enumeration of Kummer classes proving `TwistPoints` are exact external integer computations, interpreted using the complete 2-descent theorem, Mordell–Weil, and good reduction. PARI independently verifies all four ranks and torsion groups. [Lean audit](../evidence/logs/Circle289IndividualAudit.log) · [Python certificate](../evidence/Circle289IndividualDescent.py) · [PARI certificate](../evidence/Circle289IndividualQuotients.gp)
