# Mutual prime restrictions for the two hypotenuses

Let \((A,B,H)\) and \((c,d,K)\) be primitive triangles with \(HK=e^2\). The plus corners \(e^2+Ac\) and \(e^2+Bd\) suffice for the restrictions below. Their two opposite partners are included in [the exact corner criterion](../lean/MagicSquareResearch/GridCollisions.lean).

## Pointwise conditions

For a prime \(p\mid K\), primitivity makes \(c,d\) units modulo \(p\), and \(c^2+d^2=0\). The prime is odd and \(p\equiv1\bmod4\). Put \(i=d/c\), so \(i^2=-1\). Reducing the two plus corners makes \(Ac,Bd\) squares. Dividing their product by \(d^2\) gives the square \(AB/i\). The identity
\[
  (1+i)^2=2i
\]
then makes \(2AB\) a square as well. If \(p\nmid AB\), this means that the class of \(AB\) equals that of \(i\), that \((i/p)=(2/p)\), and that \((2AB/p)=1\). The same proof with the triangles interchanged gives the condition \((2cd/p)=1\) at each \(p\mid H\) for which \(p\nmid cd\).

If \(p\mid A\), the \(2AB\) square condition is automatic because zero is a square in the residue field. The unit square-class and Legendre-\(+1\) statements require \(p\nmid AB\). In the exceptional case the root of \(e^2+Ac\) is divisible by \(p\). Since \(p\mid e\) and \(c\) is a unit, subtracting \(e^2\) shows that \(p^2\mid A\). This applies to \(B\) and to the interchanged triangles. In particular a prime dividing the opposite leg exactly once cannot divide the partner hypotenuse. More generally, if \(0<v_p(A)<v_p(K)\), the center has valuation \(v_p(K)\) because \(p\nmid H\) in this case. The valuation of \(e^2+Ac\) then equals \(v_p(A)\), which must be even. The Lean prime condition uses the \(p^2\) consequence.

The leg orientations give separate tests. For example, with \(c\) the even leg, the Euclidean identities make \(K+c\) and \(2(K+d)\) squares. At \(p\mid K\) they give \(c\) and \(2d\) square, so the two corners force \(A\) and \(2B\) square. This can rule out a prime where both of the separate symbols are negative even though their product is positive. Interchanging the leg positions interchanges these roles.

[MutualHypotenuse.lean](../lean/MagicSquareResearch/MutualHypotenuse.lean) contains these residue statements, the exceptional prime-square divisibility, and the symmetric formulation. [MutualHypotenuseApplications.lean](../lean/MagicSquareResearch/MutualHypotenuseApplications.lean) inserts the mutual prime conditions in the exact criterion. Thus a descent that preserves the full corner conditions on a fixed first triangle must keep the second hypotenuse supported on the permitted primes. In a fiber with \(H=s m^2\) and \(K=s n^2\) this applies to every prime of \(n\), including those with even exponent in \(K\).

## The product of signs

For a nondegenerate first triangle the positive class \(2|AB|\) is nonsquare. If it were \(r^2\), the sides \(2|A|/r,2|B|/r,2H/r\) would form a rational right triangle of area one. The application uses the existing kernel proof of Fermat's right-triangle theorem. The positive nonsquare class gives a genuine sign restriction among primes \(1\bmod4\). Quadratic reciprocity and the Chinese remainder theorem exhibit a reduced arithmetic progression with negative sign, and Dirichlet's theorem makes that exclusion infinite for each fixed nondegenerate first triangle.

At the first triangle's own hypotenuse primes the numerator \(2AB\) is already a square unit. Apply the same ratio calculation with \(Ac=A^2\) and \(Bd=B^2\). Thus the product of those Legendre symbols with multiplicity is automatically \(J(2AB\mid H)=1\). When the numerator is coprime to \(e\), \(HK=e^2\) gives \(J(2AB\mid K)=1\) already. Even without that coprimality, the product over the unit primes of \(K\), counted with multiplicity, is automatic. Each exceptional prime is absent from \(H\) and appears to even order in \(K\). This is why the pointwise condition at exclusive primes matters. The older restriction that a common prime is \(1\bmod8\) comes from the full grid and remains applicable. [Common-prime criterion](../lean/MagicSquareResearch/CircleHeight.lean)

## The fixed triangle (161,240,289)

Here \(2\cdot161\cdot240=16\cdot4830\), with \(4830=2\cdot3\cdot5\cdot7\cdot23\) squarefree. For a split prime \(p\nmid4830\), the product test excludes precisely the residue classes with negative sign for
\[
  \left(\frac{2}{p}\right)
  \left(\frac{p}{3}\right)
  \left(\frac{p}{5}\right)
  \left(\frac{p}{7}\right)
  \left(\frac{p}{23}\right).
\]
This describes classes modulo \(19320\). Examples are 37, 61, 89 and 97. The primes 3, 7 and 23 cannot divide a primitive hypotenuse because they are inert. The exceptional split prime 5 divides 240 only once, so 5 is also excluded. With \(c\) even the stricter separate tests have numerators \(161\) and \(480\), the latter in class 30. For example 41 passes the product test and fails the separate tests. The kernel checks the exclusions at 5, 37, 41 in that orientation, and 97. In particular \(97\nmid n\) when \(K=n^2\). [Signed class computation](../evidence/logs/MutualHypotenuseClasses.log)

The new condition constrains prime support beyond the fixed moduli from [HypotenuseResidues.md](HypotenuseResidues.md). For any given finite collection of moduli, choose an excluded split prime outside their support. Choosing the Gaussian parameter by the Chinese remainder theorem then preserves the boundary residues at all those moduli and puts the excluded prime in the partner root. For a concrete instance, fix \(Q\) with \(37\nmid Q\) and take \(M\equiv0\bmod2Q\), \(M\equiv6\bmod37\). The primitive triangle obtained by squaring \((M^2-1)+2Mi\) has even first leg \(c=4M(M^2-1)\), odd second leg \(d=M^4-6M^2+1\), and hypotenuse \(n^2=(M^2+1)^2\). Its parameters \((c,d,n)\) are congruent to \((0,1,1)\) modulo \(Q\), the known boundary. Thus any congruence checks with moduli dividing \(Q\) which admit the boundary also admit these reductions, while \(37\mid n\) violates the new support condition. A kernel control gives positive, noncolliding candidate offsets at one such \(M\), for \(Q=2\cdot289\cdot7\cdot23\cdot31\cdot47\cdot79\cdot97\). This separates the support condition from the named finite congruence checks and from the positive-rank controls. It gives no height bound or exclusion of the whole fiber. [Fixed-fiber controls](Circle289Coupled.md) · [Earlier square-class and geometric scope](CoupledKummer.md)
