# The two coupled projections in binary class 15

The word pattern is `0000/0101/*001`. Let the three Gaussian generators be primitive, with pairwise coprime odd norms greater than one. Put $P=A_0^4$, $Q=A_1^4$, $u=A_2^2$, $v=\bar u$ and $k=\mu h$. The two quotient bounds give $|k|<6$ for either assignment of the first two blocks. Their retained columns intersect in columns 0 and 2, where the prescribed imaginary coordinates agree. Nonzero displacements force the same sign at each shared column. After cancelling common factors, four signs $a,b,c,d\in\{-1,1\}$ satisfy
\[
 aQv+b\bar Q u+cQu=\mu v\bar P,\qquad
 2aPv+cPu+d\bar P u=2hv\bar Q.
\]
[Physical alignment](../lean/MagicSquareResearch/ThreePrimeBinaryCornerMixedAlignment.lean) · [Quotient bounds](../lean/MagicSquareResearch/ThreePrimeBinaryQuotients.lean)

Eliminate $P$ and $\bar P$ to obtain $A(u,v)Q+B(u,v)\bar Q=0$, where
\[
\begin{aligned}
 A&=2abv^3+bcu v^2+adu^2v+cdu^3,\\
 B&=2acv^3+(3-2k)uv^2+acu^2v+dbu^3.
\end{aligned}
\]
Taking norms and cancelling $uv$ gives
\[
 L(u^4+v^4)+M(u^3v+uv^3)+Nu^2v^2=0,\qquad
 (L,M,N)=(2kbd-2,\,6(k-1)ac,\,1-(3-2k)^2).
\]
The primitive Gaussian integer $u$ is coprime to $v$. Reduction modulo $u$ therefore gives $u\mid L$, so $N(u)\mid L$ in the rational integers. The norm of $A_2$ is odd, exceeds one, and cannot be three by reduction of its two squares modulo four. Thus $N(u)>12$. Since $|L|\le12$, one has $L=0$ and $k=\pm1$. Dividing the remaining identity by $uv$ gives $N(u)\mid M$. Now $|M|\le12$ forces $k=1$ and $d=b$.

With these signs $A=bcB$. Both coordinates of $Q$ are nonzero, so $bcQ+\bar Q\ne0$ and $B=0$. Reducing this cubic modulo $u$ gives $N(u)\mid2ac$, which contradicts $N(u)>12$. This proof includes the additional multiplier in the ordering repair. It uses only the product bound and applies equally to blocks of composite norm. [Phase proof](../lean/MagicSquareResearch/ThreePrimeBinaryCornerMixedPhase.lean) · [Primitive norm divisibility](../lean/MagicSquareResearch/ThreePrimeCommonDivisor.lean) · [Original class and ordering repair](ThreePrimeBinary.md)
