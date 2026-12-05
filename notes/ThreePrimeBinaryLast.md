# Binary class 17

The class 0000/0101/00*1 has a 111 quotient and a 211 quotient from the same physical fit. Their shared columns have correlated projection signs. Write $P=A_0^4$, $Q=A_1^4$, $u=A_2^2$, and $v=\overline u$. After normalizing the sign of the first column, the alignments are

$$
\begin{aligned}
Qu+b\overline Q u+cQv&=\mu v\overline P,\\
2Pu+cPv+d\overline P u&=2h v\overline Q.
\end{aligned}
$$

Here $b,c,d$ are signs. The two quotient bounds give $|\mu h|<6$ in either order of the full block norms. [Alignment](../lean/MagicSquareResearch/ThreePrimeBinaryLastAlignment.lean) · [Quotients](../lean/MagicSquareResearch/ThreePrimeBinaryQuotients.lean)

Eliminate $P,\overline P$ and take the determinant with the conjugate equation. For $k=\mu h$, the determinant after cancelling $uv$ is

$$(2kbd-2)(u^4+v^4)+6(k-1)c(u^3v+uv^3)+(1-(3-2k)^2)u^2v^2.$$

Primitivity, odd norm, and coprimality with $v$ imply that $N(u)$ divides the first coefficient. The coefficient is at most 12 in absolute value, whereas $N(u)>12$. With the first coefficient zero, the same argument applies to the second. This gives $k=1$ and $d=b$. The second aligned equation, multiplied by $u$ and reduced modulo 8, gives $\mu=h=1$ and $c=-b$. The determinant also excludes the extra repaired row $\mu=3$, $h=1$. [Phase elimination](../lean/MagicSquareResearch/ThreePrimeBinaryLastPhase.lean)

For the real row write $u=C+iD$ and $T=N(u)$. For the imaginary row exchange the real and imaginary coordinates of $u,P,Q$. For the resulting coordinates $(X,Y)$ of $Q$, the aligned equations yield $CTY=DX(5D^2-3C^2)$. Primitivity of $Q$ gives a nonzero integer $j$ with $j(X,Y)=(CT,D(5D^2-3C^2))$. The corresponding coordinates of $jP$ are $(C(C^2-3D^2),D(5D^2-7C^2))$. Both squared lengths are strictly less than $25T^3$. With $M=\max(N(A_0),N(A_1))$ and $s=N(A_2)$, this gives $M^2<5s^3$. [Heights](../lean/MagicSquareResearch/ThreePrimeBinaryLastHeight.lean)

The conjugated first alignment gives $u(P+b\overline Q)=v(\overline Q+bQ)$. The last bracket lies on an axis, so $u\mid(\overline Q+bQ)$ and primitivity of $u$ give $N(u)\mid(\overline Q+bQ)$ in Gaussian integers. Cancelling $u$ gives $v^2\mid P+b\overline Q$. Factor the sum as $(A_0^2+i\overline{A_1}^2)(A_0^2-i\overline{A_1}^2)$ and the difference as $(A_0^2+\overline{A_1}^2)(A_0^2-\overline{A_1}^2)$. The odd, primitive, prime-power norm of $A_2$ confines it to a single Gaussian prime. That prime cannot divide both factors, since it would divide $2A_0^2$. Thus one nonzero quadratic factor contains all of $v^2$, giving $s^4\le (N(A_0)+N(A_1))^2\le4M^2<20s^3$. The prime-power assumption is used here. Every permutation of $(p^2,q,r)$ supplies it. [Placement](../lean/MagicSquareResearch/ThreePrimeBinaryLastFactors.lean) · [Physical theorem](../lean/MagicSquareResearch/ThreePrimeBinaryLast.lean)

The endpoint uses $s<20$ directly. The two nonzero coordinates of $A_2$ have opposite parity and absolute value at most 4. Squaring these generators gives $(|C|,|D|)$ in $\{(3,4),(5,12),(15,8)\}$ and their swaps. In all six cases $C^2T^2+D^2(5D^2-3C^2)^2$ lies strictly between consecutive integer squares. It must equal $j^2N(Q)=(jN(A_1)^2)^2$, a contradiction. [Endpoint](../lean/MagicSquareResearch/ThreePrimeBinaryLastEndpoint.lean)

The sources are Schwarz at revision d35c18fd28ed6606e3d0c26c833c2fc2f8c73491 and the MagicNumbers ordering repair at revision 28f3de3f5c1cd0535d1f7dc3dd9f71e7dae8a0d5. [Schwarz §16](https://github.com/uwe-schwarz/magic-squares-of-squares/blob/d35c18fd28ed6606e3d0c26c833c2fc2f8c73491/research/prime-support/three-block-squarefree.md#16-the-final-ff-class-is-impossible) · [Ordering repair](https://labs.ofertiber.com/magic-square/research.html?doc=research%2Fthree-prime-20260909%2Faudit%2FORDERING_REPAIR.md)

