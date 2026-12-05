# Two-prime centers from the coupled edge equations

Kacper / i-kacba. `MagicSquareCenter.primitive_center_ne_two_prime`
excludes every primitive center root \(p^kq^\ell\) for distinct rational
primes and positive exponents. The input is a primitive centered grid
of nine distinct positive squares. The existing Gaussian encoding
provides two distinct exceptional offsets, and the corner exclusion
places both on edges. Each nonextreme allocation puts a rational prime
factor into its Gaussian root. This includes balanced allocations.
[Physical encoding](../lean/MagicSquareResearch/TwoPrimeCenterEncoding.lean) · [Corner exclusion](../lean/MagicSquareResearch/TwoPrimeCenterCornerGrid.lean) · [Grid theorem](../lean/MagicSquareResearch/TwoPrimeIntermediateExclusion.lean)

Put \(P=p^k,Q=q^\ell\) and orient the extreme squares \(A,B\) with
norms \(P^4,Q^4\). The corner magnitudes are the absolute imaginary
parts of \(AB,A\bar B\). One choice \(\epsilon=\pm1\) pairs their sum
and difference with the appropriate edges. Since
\(\operatorname{Im}(B\bar A)=-\operatorname{Im}(A\bar B)\), the two
real edge sums have the same conjugate coefficient. Their integer
quotients give Schwarz's equations (34),
\[
 C_q=B+\epsilon\bar B+\delta\bar A,\qquad
 C_p=A+\epsilon\bar A+\nu\bar B.
\]
The three constituent squared words in each real sum have real
coordinates of magnitude at most \(P^2Q^2\).
Consequently \(|\delta|P^2\le3Q^2\) and
\(|\nu|Q^2\le3P^2\), so \(|\delta\nu|\le9\).
[Schwarz §10, equation (34)](https://github.com/uwe-schwarz/magic-squares-of-squares/blob/d35c18fd28ed6606e3d0c26c833c2fc2f8c73491/research/prime-support/two-block-exponent-one.md#L849-L906) · [Physical signs](../lean/MagicSquareResearch/TwoPrimeIntermediateWords.lean) · [Integer quotients](../lean/MagicSquareResearch/TwoPrimeIntermediateQuotient.lean)

In the split component modulo \(p^2\), the image of \(A\) is zero
and the images of \(\bar A,B,\bar B\) are units. Both \(C_p\) and
\(\bar C_p\) vanish because the exceptional root contains the rational
factor \(p\). Write \(a,b,c\) for the images of \(\bar A,B,\bar B\).
The \(p\)-equation and its conjugate give
\(\epsilon a+\nu c=0\) and \(a+\nu b=0\).
Thus \(\nu\) is a unit and \(c=\epsilon b\).
The two projections of \(C_q\) are \((2-\delta\nu)b\) and \(2\epsilon b\).
Since \(N(C_q)=N(B)\), cancelling the unit \(bc\) gives
\(2(2-\delta\nu)=1\) modulo \(p^2\). The integer \(2\delta\nu-3\)
is nonzero and has magnitude at most 21. A split center prime is at
least five, giving \(p^2\ge25\) and the contradiction. The computation
uses the norm identity earlier than Schwarz's rational quartic descent.
[Split-component proof](../lean/MagicSquareResearch/TwoPrimeIntermediateResidue.lean) · [Kernel audit](../evidence/logs/TwoPrimeIntermediateExclusion.log)
