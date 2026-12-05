# The orthogonal \(3\times3\) locus

The only \(X\) over \(\mathbb Q(\sqrt3)\) with \(XX^T=3e^2 I\) and both diagonal square sums \(3e^2\) is the zero matrix. The obstruction for \(e\ne0\) holds over \(\mathbb Q_3(\sqrt3)\) and covers repeated and distinct squared entries.

## Normal form

For \(e\ne0\), invertibility gives \(X^TX=3e^2 I\) as well. The four lines through the center count each cell once and the center three extra times, so the center entry of \(X\) has square \(e^2\). Divide by the center entry and simultaneously move the middle row and column to the last position. Write the resulting matrix as
\[
M=\begin{pmatrix}A&u\\v^T&1\end{pmatrix},
\qquad u=(p,q)^T,\quad v=(r,s)^T,\quad J(x,y)^T=(-y,x)^T.
\]
Orthogonality gives \(u^Tu=v^Tv=2\), \(Av=-u\), \(A^Tu=-v\), and \(A^TA=3I-vv^T\). Hence \(AJv=\alpha Ju\), with \(\alpha^2=3\) by comparing squared norms. The vectors \(v,Jv\) are a basis, so
\[
A=\frac{-uv^T+\alpha (Ju)(Jv)^T}{2}.
\]
Conversely this formula gives \(MM^T=M^TM=3I\) for any such \(u,v,\alpha\). The sum of the squares of all four entries of \(A\) is \(4\), so the remaining diagonal conditions are equivalent to \(A_{11}^2+A_{22}^2=2\). The formula gives
\[
A_{11}^2+A_{22}^2
=p^2r^2+q^2s^2-\alpha pqrs
=2+\tfrac12(p^2-q^2)(r^2-s^2)-\alpha pqrs.
\]
Thus the exact condition on the two pairs of roots is
\[
(p^2-q^2)(r^2-s^2)=2\alpha pqrs. \tag{1}
\]

## Obstruction over \(\mathbb Q_3(\sqrt3)\)

Use the valuation \(\nu\) with \(\nu(\sqrt3)=1\) and residue field \(\mathbb F_3\). For any pair \(x^2+y^2=2\), put \(n=\min(\nu(x),\nu(y))\). After factoring out \((\sqrt3)^{2n}\), at least one of the two squared terms is a unit. The nonzero square residues are \(1\), so their sum is congruent to \(1\) or \(2\) and is a unit. Consequently \(2n=\nu(2)=0\), and the sum modulo \(\sqrt3\) forces both squares to be \(1\). In particular all four of \(p,q,r,s\) are units, and each difference \(p^2-q^2,\ r^2-s^2\) is divisible by \(\sqrt3\).

The left side of (1) is divisible by \((\sqrt3)^2\). Its right side has valuation \(1\), a contradiction. Over the real field \(\mathbb Q(\sqrt3)\), the affine case \(e=0\) has only \(X=0\), by the row sums of squares.

## Exact projection and a distinct example over an extension

Set \(a=(p^2-q^2)/2\) and \(b=(r^2-s^2)/2\). The projection of the normalized locus over any characteristic-zero field containing \(\sqrt3\) is exactly
\[
a^2b^2+3a^2+3b^2=3,\qquad 1\pm a,\ 1\pm b\text{ all squares}.
\]
Indeed, squaring (1) gives \(4a^2b^2=3(1-a^2)(1-b^2)\). Conversely choose roots of the four square tests. The equality of squares allows one of the two signs of \(\alpha\) in (1), including when both sides vanish. The block formula then supplies the root matrix. The squared entries consist of \(1\), \(1\pm a\), \(1\pm b\), and \(1\pm(a\pm b)/2\), with the latter four signs independent.

Take \(a=1/2,\ b=3/\sqrt{13}\). Choose the positive roots \(p=\sqrt{1+a}\), \(q=\sqrt{1-a}\), \(r=\sqrt{1+b}\), and \(s=\sqrt{1-b}\), with \(\alpha=\sqrt3\). Then \(pq=\sqrt3/2\), \(rs=2/\sqrt{13}\), and (1) holds. The offsets satisfy
\[
0<(b-a)/2<a<(a+b)/2<b<1,
\]
so all nine squares are positive and distinct. The signed root matrix lies in the real field \(\mathbb Q(\sqrt2,\sqrt3,\sqrt{13},\sqrt{1+3/\sqrt{13}})\) by the block formula and \(s=2/(\sqrt{13}\,r)\). The local obstruction assumes \(XX^T=3e^2 I\) over \(\mathbb Q(\sqrt3)\), while the displayed example satisfies the same equations in the larger field.
