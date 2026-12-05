# Primitive two-prime centers with an exponent one

Kacper / i-kacba. A primitive grid with nine distinct positive squares
and center root \(e=p^kq^\ell\), for distinct primes and positive
exponents, forces \(k,\ell\ge 2\). This excludes \(pq\) and \(p^2q\).
The result applies to all orderings of the two prime powers.
[Lean entry points](../lean/MagicSquareResearch/TwoPrimeCenterExclusion.lean)

The four opposite pairs give Gaussian roots of norm \(e^2\). Factor
each root at fixed Gaussian primes over \(p,q\). A unit changes the
imaginary part of its square by a sign. A nonextreme allocation puts
the corresponding rational prime into the offset. Primitivity allows
at most one such offset per prime. At most two offsets can be extreme
in both blocks, because there are two relative conjugation choices up
to a common conjugation. Thus each prime has one exception and the
two exceptions are distinct. The three extreme words of each block
give \(P^2<3Q^2\) and \(Q^2<3P^2\), where \(P=p^k,Q=q^\ell\).
[Physical encoding](../lean/MagicSquareResearch/TwoPrimeCenterEncoding.lean) · [Shapes and bounds](../lean/MagicSquareResearch/TwoPrimeCenterShapes.lean)

Suppose the \(p\)-exception is a corner. Orient the other three
squared words as \(AD,AE,AF\), with \(A=\pi^{4k}\) and all three residual
norms equal to \(Q^4\). Write \(U=E+F,V=E-F\). The corner equations make
\(2T-AU\) and \(A(2D-V)\) real for the exceptional square \(T\).
The latter equation gives \(2D-V=m\bar A\). Reduce at the split
component above \(p\) modulo \(p^2\). Both \(T\) and \(\bar T\) vanish,
as does \(A\), while \(\bar A\) is a unit. The first equation kills
\(\bar U\). Now \(U\bar V+\bar U V=0\) and
\(U\bar U+V\bar V=4Q^4\) make \(\bar V\) a unit and kill \(U\).
Taking norms of \(2D=V+m\bar A\) then forces \(p^2\mid m\).
If \(m=0\) the two edge magnitudes are equal. Otherwise
\(p^2\le |m|<12\), from the real-coordinate bound and \(Q^2<3P^2\).
A split center prime is at least five. Thus both exceptions lie on edges.
[Modular calculation](../lean/MagicSquareResearch/TwoPrimeCenterCorner.lean) · [Physical corner equations](../lean/MagicSquareResearch/TwoPrimeCenterCornerGrid.lean)

For a balanced \(q\)-exception the edge magnitude is \(Q^2|Y|\), where
\(A=X+iY\) and \(B=U_0+iV_0=\rho^{4\ell}\). The two common extreme
corners give edge magnitudes \(2|YU_0|\) and \(2|XV_0|\).
The former contradicts oddness of \(Q\). The latter forces
\(Q^2\mid X\), since \(q\) is coprime to \(2V_0\). The bound on
\(|X|\) and its oddness give \(|X|=Q^2\), contradicting the checked
Fermat exclusion of \(Y^2=P^4-Q^4\). Exponent one forces a balanced
exception, which proves the two bounds on the exponents.
[Schwarz §5](https://github.com/uwe-schwarz/magic-squares-of-squares/blob/d35c18fd28ed6606e3d0c26c833c2fc2f8c73491/research/prime-support/two-block-exponent-one.md#L273-L300) · [Edge proof](../lean/MagicSquareResearch/TwoPrimeCenterBalancedEdge.lean)

The two intermediate edge equations also exclude every pair of positive exponents. The unrestricted center-root theorem combines this with primitive normalization and the squarefree three-prime exclusion. [Intermediate edges](TwoPrimeIntermediate.md) · [All scales](../lean/MagicSquareResearch/CenterPrimeSupport.lean) · [Kernel audit](../evidence/logs/CenterPrimeSupport.log)
