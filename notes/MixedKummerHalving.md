# Halving in the kernel of function evaluation

Let \(g=X(X^4-16X^3+126X^2+80X+1)\). A reduced rational Mumford divisor has monic \(u\) of degree \(d\le2\) and \(u\mid g-v^2\). The following construction addresses the implication from trivial function-evaluation class to divisibility by two. Its input at each finite branch root \(\alpha\) of \(g\) is a square root of \((-1)^d u(\alpha)\) in \(\mathbb Q(\alpha)\). At a common root this value is zero. Triviality of the regularized evaluation gives these roots by using the ordinary evaluation at the other branch orbits. Choose once per Galois orbit and transport the root to its conjugates.

For a polynomial \(A\) and a quadratic polynomial \(S\), it suffices to obtain
\[
  g-A^2=C u S^2,\qquad A\equiv v\bmod u,\qquad C\in\mathbb Q^\times.
\]
At a nonbranch zero of \(g-A^2\), the order of \(y-A\) on the sheet \(y=A\) is its root multiplicity since \(y+A\) is a unit. At a branch zero \(g\) is simple and \(A=0\), so the root multiplicity is one and \(S\) does not vanish. The finite divisor of \(y-A\) therefore equals the prescribed effective divisor plus twice the effective divisor defined by \(S,y-A\), also when their nonbranch supports meet. Subtracting the pole at the unique infinity gives a half over \(\mathbb Q\) by negating the latter divisor class.

## One abscissa

Write \(u=X-a\) and choose \(r_\alpha^2=a-\alpha\). For \(L(t)=\prod_\alpha (t-r_\alpha)\) all coefficients are rational. Put \(X=a-t^2\) and write its even and odd parts as \(L(t)=A(X)+t S(X)\). Both have degree at most two in \(X\) and \(S\) has degree two. Multiplying by \(L(-t)\) gives \(g=A^2+(X-a)S^2\). At \(a\), choose the sign of \(A\) to agree with \(v(a)\). This yields the required identity and a pole of order five. In [the Lean proof](../lean/MagicSquareResearch/MixedHalvingPoint.lean), the quartic part of the polynomial is the characteristic polynomial of multiplication by the chosen root in the quartic field. Its evaluations are field norms. If the quartic coordinate is a square with root $r$, then $D(a)=N(r)^2$ is nonzero and the ordinate divided by $N(r)$ supplies the rational square root of $a$. The theorem `linear_chart_double` constructs a half in the affine ideal class group for every such degree-one chart.

## Two abscissae

Write \(u=X^2+hX+j=w^2-c\), where \(w=X+h/2\) and \(c=h^2/4-j\). If \(c=0\), then \(u=(X-a)^2\) for rational \(a\). The congruence \(v^2\equiv g\bmod u\) excludes a branch at \(a\) by simplicity. The divisor is already twice the point \((a,v(a))\) relative to infinity. The [ideal proof](../lean/MagicSquareResearch/MixedHalvingRepeated.lean) establishes this equality in the affine ideal class group. The empty divisor also has a half.

Assume \(c\ne0\). On \(z^2=u\) set \(t=w+z\), with conjugate \(c/t=w-z\). For each chosen \(r_\alpha^2=u(\alpha)\), set \(t_\alpha=w(\alpha)+r_\alpha\ne0\) and \(L(t)=\prod_\alpha(t-t_\alpha)\in\mathbb Q[t]\). Then
\[
 (t-t_\alpha)(c/t-t_\alpha)=-2t_\alpha(X-\alpha).
\]
Thus the norm of \(L(t)/t^2\) is \(k g(X)\) for \(k=(-2)^5\prod_\alpha t_\alpha/c^2\ne0\). In the Laurent expansion the exponents belong to \([-2,3]\). Replacing positive powers of \(t\) by \((w+z)^m\), and negative powers by \((w-z)^m/c^m\) for \(m>0\), gives \(R+zS\) with \(\deg R\le3,\deg S\le2\). Hence \(R^2-uS^2=k g\). The alternative \(L(t)/t^3\) has exponents in \([-3,2]\) and its norm is \((k/c)g\). Its rational part is \((wR-uS)/c\).

In \(\mathbb Q[X]/u=\mathbb Q[w]/(w^2-c)\), first assume \(v\) is a unit. As \((R/v)^2=k\), writing \(R/v=b_0+b_1w\) gives \(2b_0b_1=0\). If \(R/v=q\), use \(L/t^2\). If \(R/v=qw\), use \(L/t^3\), whose rational part divided by \(v\) is \(q\) at \(u=0\). In either case the resulting norm constant is \(q^2\) and the rational part divided by \(q\) equals \(v\bmod u\). This handles both irreducible \(u\) and split \(u\) with opposite signs at its two roots. [Scale calculation](../lean/MagicSquareResearch/MixedKummerHalving.lean)

If \(v\) is a zero divisor modulo squarefree \(u\), then \(u\) meets \(g\). The irreducibility of the quartic factor shows that \(u=X(X-a)\) with \(a\in\mathbb Q^\times\). At 0, \(v=R=0\). At \(a\), \(v(a)\ne0\), so \(q=R(a)/v(a)\ne0\), \(k=q^2\), and \(R/q=v\bmod u\). In all cases the resulting \(A=R/q\) satisfies \(g-A^2=-u(S/q)^2\). Degree and parity now force \(\deg A=3\) and \(\deg S=2\). The pole of \(y-A\) has order six.

Given the displayed factorization, [the tangent certificate](../lean/MagicSquareResearch/MixedHalvingTangent.lean) constructs a half in any Cantor interpretation. It normalizes the quadratic factor and reduces the ordinate modulo that factor. Smoothness shows that a common factor of the new ordinate and abscissa would have its square dividing the squarefree quintic. This gives the Bézout coefficients required by the tangent rule, including when a root of the given divisor is also a root of its complement. The [affine ideal class group](../lean/MagicSquareResearch/MixedCantorGeometry.lean) realizes these rules. The rational construction of the halving polynomials and the identification of the Kummer map on every class are separate steps.
