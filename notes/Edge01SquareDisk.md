# The square-abscissa cover of the 24/25 edge

On model 01, write \(X=x^2\ne0\). Dividing the ordinate by \(x\) gives the genus-one quotient
\[
W^2=3(21-20X^2)(80-77X^2),\qquad (z,w)=(4620X^2,4620XW).
\]
Its elliptic model is \(w^2=z(z-4851)(z-4800)\). PARI gives rank bounds \([2,2]\) and finds that the image \((4620,13860)\) of the collision has infinite order. The two individual quartics below also give elliptic curves of rank 2 in PARI, with coefficients \(-420\) and \(-55440\) in the models \(y^2=x^3+Bx\). [Replay](../evidence/Edge01SquareDiskQuotients.gp) · [Log](../evidence/logs/Edge01SquareDiskQuotients.log)

## Square classes

Write \(x=a/b\) in lowest terms, \(A=21b^4-20a^4\), and \(B=80b^4-77a^4\). A common divisor of \(A,B\) divides \(17a^4\) and \(17b^4\). The fourth power needed for either factor to vanish modulo 17 is \(7\), so the factors are coprime. If \(3\mid A\), then \(3\mid a\) and \(3\nmid b\). Dividing \(3AB=z^2\) by 9 then gives \(2\) as a square modulo 3. Thus \(A\) and \(3B\) are coprime. They are nonzero and have the same sign. The negative signs would require \(A=-r^2\) and \(B=-3s^2\). The fourth powers modulo 16 rule out this case for each parity of \(a,b\) allowed by coprimality.

Consequently \(21-20x^4=u^2\) and \(80-77x^4=3v^2\) for rational \(u,v\). Conversely \(Y=3xuv\) recovers the ordinate on model 01. This gives an elementary reformulation of the disk problem without the Richelot and Kummer identifications. [Integral factors](../lean/MagicSquareResearch/Edge01SquareDiskFactors.lean) · [Rational bridge](../lean/MagicSquareResearch/Edge01SquareDiskBridge.lean)

Dropping the assumption that \(X\) is a square leaves a counterexample in the disk itself:
\[
  (X,u,v)=\frac{(42304631753,\ 19554216779,\ 1617364873)}{41505022501}.
\]
It satisfies \(X\equiv1\bmod43\), \(X\ne1\), \(21-20X^2=u^2\), and \(80-77X^2=3v^2\). Its residue modulo 5 is 3, which rules out a rational square. This example tests the relaxation to two square factors. A physical lift requires \(X=x^2\) and the two factors in their specified fourth-power classes.

## The local period implication

In each ordinary disk use \(q=X-1\). The forms \(dX/(2Y)\) and \(X\,dX/(2Y)\) have the same unit constant coefficient at \(X=1\). Their primitives \(I_i\) differ from their linear terms by at most \(\lVert q\rVert_{43}^2\). The estimates use the same geometric majorant and ultrametric bound as the mixed curve at 7. The generic substitution inverse yields the formal ordinate over the integral ring, with twice the ordinate invertible in each disk. [Periods](../lean/MagicSquareResearch/Edge01SquareDiskPeriods.lean) · [Forms](../lean/MagicSquareResearch/Edge01SquareDiskForms.lean)

For an anchor log divided by \(43\) with coordinates \((L_0,L_1)\equiv(36,14)\), the two relations \(m I_i=k L_i\) with \(m\ne0\) force \(L_1I_0-L_0I_1=0\). The corresponding linear coefficient has norm one because \(14-36\not\equiv0\bmod43\). The error bound forces \(q=0\). For the translated anchor, the normalized primitives recover the residue vector \((36,14)\) from the certified parameter increments \((41,26)\) and the two pairs of constant coefficients. `DiskPeriods43` still requires the exact period relation on rational divisors. A proof via principal functions needs the Abel–Jacobi identity relating these periods to the principal divisor. [Anchor normalization](../lean/MagicSquareResearch/Edge01SquareDiskAnchor.lean) The mixed-curve theorem `exists_quintic_residue_sum` is generic over the coefficient field and useful for that part. Its principal-function support, normalization, and disk coefficient bounds are specialized to the mixed curve and to 7. [Cantor residue](../lean/MagicSquareResearch/EdgeOtherJacobiansCantor.lean) · [Generic residue sum](../lean/MagicSquareResearch/MixedAbelGlobalResidueCharts.lean)

## Verification

The Lean logs record the kernel checks on the verification machine. [SHA-256 manifest](../evidence/Edge01SquareDisk.sha256)

