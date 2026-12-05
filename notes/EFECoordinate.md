# Effective coordinate bounds for the four EFE frames

Use the four exact frames in [EFEFullPrime](../lean/MagicSquareResearch/EFEFullPrime.lean). Write \(a,c\in\mathbb Z[i]\) for the exceptional Gaussian generators, \(p=N(a)\), \(r=N(c)\) for their odd prime norms, and \(P\in\{A,B,C,D\}\) for the pattern. Let \(s,t,v\in\{\pm1\}\) encode the signs, with \(S=z_0+s z_1-t z_2\), \(T=z_0-s z_1-v z_3\) and
\[
D_P(a,c;s,t,v)=\operatorname{proj}(S,T)=\Im(\overline S T).
\]
Here \(z\) is the existing `strippedColumn`. The necessary condition is \(D_P(a,c;s,t,v)=0\) for at least one sign choice. The following bounds use this necessary condition alone.

**Effective bounds.** With \(D_r=D_P(1,c;s,t,v)\) and \(D_p=D_P(a,1;s,t,v)\), one has
\[
D_r\ne0,\quad D_p\ne0,\qquad
\Re(a)\Im(a)\mid D_r,\quad \Re(c)\Im(c)\mid D_p
\]
whenever the corresponding determinant vanishes. In particular
\[
p\le D_r^2+1\le81r^8+1,\qquad r\le D_p^2+1\le81p^{16}+1.
\]
At fixed \(r\), enumerate \(c\) with norm \(r\), the four patterns and eight sign triples. For each value \(D_r\), take the signed pairs \((x,y)\) with \(x,y\ne0\) and \(|xy|\mid|D_r|\), then filter by coprimality, prime norm and the determinant. At fixed \(p\), the same procedure with \(a,D_p\) enumerates \(c\). Each list uses only integer arithmetic and the input prime. The existing full-prime test handles the subsequent \(q\) step.

## Coordinate divisibility

The stripped columns are polynomials with integral real and imaginary coefficients. Each is of degree eight in the two coordinates of \(a\), and degree four in the coordinates of \(c\). Each only uses the fourth powers of the generators and their conjugates, and their squared norms. Hence replacing one variable by an axial coordinate \(x\) or \(ix\) scales each stripped column by \(x^8\) in the \(a\) slot, or \(x^4\) in the \(c\) slot, relative to replacing it by \(1\). The determinant scales by \(x^{16}\) or \(x^8\), respectively. The same description shows invariance under Gaussian unit rotations.

For \(a=x+iy\), reducing its coordinates modulo \(y\) replaces it by \(x\), and reducing modulo \(x\) replaces it by \(iy\). At a zero of the determinant this gives
\[
y\mid x^{16}D_r,\qquad x\mid y^{16}D_r.
\]
A prime norm implies \(x,y\ne0\) and \(\gcd(x,y)=1\), so \(xy\mid D_r\). In the \(c\) slot the same argument uses powers eight and gives \(\Re(c)\Im(c)\mid D_p\). If the product divides a nonzero integer \(D\), then \(x^2+y^2\le x^2y^2+1\le D^2+1\).

## The constant at fixed r

Put \(X=c^4=R+iI\), \(H=r^2\). The four column lists at \(a=1\) are
\[
(\bar X,X,H,X),\quad(\bar X,X,X,H),\quad
(\bar X,X,H,\bar X),\quad(\bar X,\bar X,H,X).
\]
In each case \(D_r=I(LR+MH)\). For patterns \(A,B,C,D\) respectively, the coefficients \(M\) are
\[
t(1+s+v),\quad v(s-1-t),\quad t(1+s-v),\quad t(1-s+v).
\]
All have absolute value \(1\) or \(3\). The respective possibilities for \(L\) are \(\{\pm2,\pm6\},\{\pm2,\pm6\},\{\pm2,\pm6\},\{0,\pm4\}\). The coefficient check in Lean uses the two evaluations \((R,I,H)=(1,1,0),(0,1,1)\).

For a generator \(z=u+iv\) of odd prime norm \(n\), the fourth power has
\[
\Re(z^4)=u^4-6u^2v^2+v^4\equiv 8u^4\pmod n,\qquad
\Re(z^4)^2+\Im(z^4)^2=n^4.
\]
Neither coordinate of \(z\) is divisible by \(n\); otherwise the norm identity would give \(n^2\mid n\). Both coordinates of \(z^4\) are therefore nonzero modulo \(n\). In particular \(\gcd(R,r)=1\) and \(I\ne0\). A zero of \(D_r\) would give \(r^2\mid L\). Since \(r\ge5\) and \(|L|\le6\), this forces \(L=0\) and then \(M=0\), which is excluded. Also \(|R|,|I|\le r^2\) gives \(|D_r|\le9r^4\).

## The constant at fixed p

Put \(U=a^4=R+iI\), \(F=p^2, F^2=p^4=R^2+I^2\), \(W=U^2\). At \(c=1\) the lists are \((\bar W,\bar W,FU,W)\) for \(A,B\), and \((\bar W,W,F\bar U,W)\) for \(C,D\).

- For \(A,B\) with \(s=-1\), \(S=-tFU\). The quotient \(D_p/(tFI)\) is \(2(3R^2-I^2)+vF\), which reduces to \(8R^2\bmod p\).
- For \(A,B\) with \(s=1\), \(D_p/(vI)=-8R(R^2-I^2)+tF^2\), which reduces to \(-16R^3\bmod p\).
- For \(C,D\), \(D_p/I\) reduces to \(-8(2s+v)R^3\bmod p\).

Each reduction is nonzero since \(p\ge5\), \(R\not\equiv0\bmod p\) and \(2s+v\in\{\pm1,\pm3\}\). All factors removed before reducing are nonzero over \(\mathbb Z\). Thus \(D_p\ne0\). Each stripped column at \(c=1\) has complex absolute value \(p^4\); consequently \(|S|,|T|\le3p^4\) and \(|D_p|\le9p^8\).

Odd prime norms represented as two squares are at least five. In particular \(3\) is excluded by reducing the norm modulo four.

## Verification scope

[EFECoordinateAlgebra.lean](../lean/MagicSquareResearch/EFECoordinateAlgebra.lean) handles coordinate congruences, coprimality, fourth-power reduction, and the bound from a product divisor. [EFECoordinate.lean](../lean/MagicSquareResearch/EFECoordinate.lean) links the determinants to the four actual `strippedColumn` definitions and checks the axis constants, coordinate divisors and the bounds with \(D_r^2+1,D_p^2+1\). The theorem `bounds_of_layout` takes the original layout hypothesis via `exact_frame`. The coarser estimates \(81r^8+1,81p^{16}+1\) and the finite-enumeration procedure are written above.

