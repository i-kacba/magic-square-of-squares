# All-half 1112 with a heavy edge

This calculation concerns `MagicSquares.exists_magic_square_squares`. The three tag generators $P,Q,R$ are primitive Gaussian integers of pairwise coprime odd norms $p,q,r>1$. The first two tags are corners, and the third is the other edge. A tag block can be composite. In an all-half row of depth $2d$ the exponents are $3d$ at the heavy direction, zero at the minority tag, and $4d$ at the other two lights. Grouping by tag uses the products of the oriented generators to the powers $d$ and gives the same words at arbitrary depth. [Primitive block grouping](../lean/MagicSquareResearch/TripleLightSixAllHalfBlocks.lean)

Write the integer offsets of
$$
 (\bar P Q R)^4,\quad(P\bar Q R)^4,\quad(PQ\bar R)^4,\quad
 pqr(PQR)^2
$$
as $L_P,L_Q,L_R,H$, respectively. An offset is the imaginary part of the square of the word. At either heavy edge, the fit is equivalent to the two equations with the same four signs
$$
 sL_P+tL_Q=uL_R,\qquad vH=sL_P-tL_Q,\qquad s,t,u,v\in\{1,-1\}.
$$
Reflecting the board interchanges the plus and minus edge conventions. Simultaneous reversal of all four signs lets us take $u=1$. Exchanging the corner tags exchanges $s,t$ and reverses $v$. [Board fit](../lean/MagicSquareResearch/TripleLightAllHalfEdgeCurve.lean) · [Sign symmetries](../lean/MagicSquareResearch/TripleLightAllHalfEdgeOrbit.lean)

## Exact two-block elimination

Set
$$
 L=(pq)^4,\qquad A=(PQ)^8,\qquad B=(\bar P Q)^8,\qquad
 K=sB+t\bar B+u\bar A,\qquad D=sB-t\bar B.
$$
Write $\Delta=N(K)$, $M=\operatorname{Re}(A\bar K)$ and $J=\operatorname{Im}(D\bar K)$. The light equation is $\operatorname{Im}(KR^8)=0$. The coordinates of $R^8$ are coprime, and $K$ has odd real part. Thus $K=k\overline{R^8}$ for a nonzero integer $k$ with $|k|=\gcd(K_{\mathrm{re}},K_{\mathrm{im}})$.

For the norm-one phases $\alpha=P/\bar P$, $\beta=Q/\bar Q$, $\gamma=R/\bar R$, the retained phases are
$$
 A/L=(\alpha\beta)^4,\qquad B/L=(\beta/\alpha)^4.
$$
Their quotient and product are $\alpha^8$ and $\beta^8$. Both fourth powers also have the specified square roots $(\alpha\beta)^2$ and $(\beta/\alpha)^2$. The third fourth power $C=\gamma^4=R^8/r^4$ is recovered as $\bar K/m$, where $m=kr^4$. The heavy phase is the square $T=(\alpha\beta\gamma)^2$, so $T^2=(A/L)C$. These are power conditions on the actual Gaussian generators. A rational point on the plane curve alone gives only a pair of components.

Since $2(\operatorname{Im}T)^2=1-\operatorname{Re}(T^2)$, the signed heavy equation gives
$$
 \Delta=m^2,\qquad L^2m^2-LMm=2J^2.
$$
The integer $M$ is odd, so elimination and selection of the signed $m$ give
$$
 (L^2\Delta-2J^2)^2=L^2M^2\Delta,\qquad
 m=\frac{L^2\Delta-2J^2}{LM}.
$$
The selected $m$ determines the sign of $k$ since $r^4>0$. Divide $\bar K$ by this signed coordinate gcd and require it to be $R^8$ for an actual primitive Gaussian integer of odd norm with the required support. The exact final sign condition is $kJ\,vH\ge 0$. The selected value and the sign condition together are equivalent to the original heavy equation once the eighth power has been lifted. The four offsets yield a genuine board when they are nonzero and pairwise distinct in absolute value. The entries are the positive squares $(\operatorname{Re}W\pm\operatorname{Im}W)^2$ for the four words $W$, with center root $(pqr)^2$. [Elimination and signed equivalence](../lean/MagicSquareResearch/TripleLightAllHalfEdgeCurve.lean) · [Exact selection, content and full board](../lean/MagicSquareResearch/TripleLightAllHalfEdgePhysical.lean)

## The sign charts and the eliminated orbit

With $u=1$, take the following coordinates on the common plane equation.

| Signs | $x$ | $y$ |
| --- | --- | --- |
| $s=t$ | $\operatorname{Re}(A)/L$ | $s\operatorname{Re}(B)/L$ |
| $t=-s$ | $\operatorname{Im}(A)/L$ | $-s\operatorname{Im}(B)/L$ |

Writing $\delta=1+4y^2+4xy$ and $\mu=2x^2-1+2xy$, the equation and its factorization are
$$
 \begin{aligned}
 [\delta-8(1-y^2)(x+2y)^2]^2-\delta\mu^2
  &=-4(x-4y^3+3y)\,G(x,y),\\
 G(x,y)
  &=4x^4y+32x^3y^2-15x^3+96x^2y^3-69x^2y\\
  &\quad +128xy^4-112xy^2+3x+64y^5-64y^3+5y .
 \end{aligned}
$$

The cubic component is excluded in both charts. Use integral coordinates $X=Lx$, $Y=Ly$ and choose a prime $\ell\mid p$. The cubic becomes $L^2X-4Y^3+3L^2Y=0$. Since $\ell$ is odd and divides $L$, it would divide $Y$. The norm of $B$ is divisible by $\ell$. If either coordinate were divisible by $\ell$, primality would force both to be divisible, contradicting primitivity.

In the orbit $s=t=u$, normalize all three light signs to $1$. For every odd-norm Gaussian integer $z$,
$$
 \operatorname{Re}(z^8)=N(z)^4-2\operatorname{Im}(z^4)^2\equiv1\pmod{16}.
$$
Here $\operatorname{Im}(z^4)$ is divisible by $4$. Thus $L,X,Y\equiv1\pmod{16}$. The degree-five homogenization of $G$ takes value $72\equiv8\pmod{16}$ at $(1,1,1)$. This excludes the quintic and hence the whole orbit, for either heavy sign and at arbitrary block norms.

The remaining cases after normalizing $u=1$ are $s=t=-1$ and the opposite corner signs. They must lie on the respective quintic charts and pass the same signed eighth-power reconstruction. The dyadic base values $G(1,-1)=G(0,0)=0$ show why this modulo-16 test does not exclude those cases. The unrestricted primitive lifts in the two remaining charts are open. [Factorization, primitive exclusion, dyadic controls and remaining charts](../lean/MagicSquareResearch/TripleLightAllHalfEdgeOrbit.lean)

