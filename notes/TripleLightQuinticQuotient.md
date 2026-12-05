# The genus-one quotient of the heavy-edge quintic

This is the all-half 1112 heavy-edge branch of `MagicSquares.exists_magic_square_squares`. The three tag generators $P,Q,R$ are primitive Gaussian integers of pairwise coprime odd norms $p,q,r>1$. Write $L=(pq)^4$, $A=(PQ)^8$, and $B=(\bar P Q)^8$. Normalize the other light edge sign to $1$, and denote the two corner signs by $s,\tau$. The equal positive corner signs have already been excluded. For the two remaining cases the coordinates on the quintic are
$$
\begin{aligned}
(s,\tau)=(-1,-1)&\colon &(x,y)&=(\operatorname{Re}A,-\operatorname{Re}B)/L,\\
\tau=-s&\colon &(x,y)&=(\operatorname{Im}A,-s\operatorname{Im}B)/L.
\end{aligned}
$$
The complementary coordinates of $A/L$ and $B/L$ give the rational squares $1-x^2$ and $1-y^2$. Both coordinates of either eighth power are nonzero by primitivity, oddness and norm greater than one. In particular $0<x^2,y^2<1$. These statements apply to composite blocks. [Physical charts](../lean/MagicSquareResearch/TripleLightQuinticQuotientPhysical.lean)

## Quotient and exceptional fibres

For $t=x/y$ and $z=y^2$, put
$$
 a=4(t+2)^4,\qquad b=15t^3+69t^2+112t+64,\qquad c=3t+5.
$$
The quintic at $(ty,y)$ is $y(az^2-bz+c)$. Its quadratic discriminant factors as
$$
 b^2-4ac=(3t+4)^2D(t),\qquad D(t)=25t^4+158t^3+385t^2+424t+176.
$$
On the regular part the quotient is $w^2=D(t)$, with the signed reconstruction
$$
 w=\frac{2az-b}{3t+4},\qquad z=\frac{b+(3t+4)w}{2a}.
$$
The physical chart never has $y=0$. At $t=-2$ the equation forces $z=1/4$, and $1-z=3/4$ would imply that $3$ is a rational square. At $t=-4/3$ the repeated root is $z=9/8$, contradicting the complementary square. The remaining candidates require $z,1-z,1-t^2z$ to be rational squares and $0<z,t^2z<1$. [Quartic and exceptions](../lean/MagicSquareResearch/TripleLightQuinticQuotient.lean) · [Transport of the squares](../lean/MagicSquareResearch/TripleLightQuinticQuotientPhysical.lean)

## Weierstrass coordinates and the two square tests

Set
$$
 \delta=1+4z(t+1),\qquad \mu=2t(t+1)z-1,\qquad
 m=\frac{\delta-8z(1-z)(t+2)^2}{\mu}.
$$
On both physical charts $\mu L^2$ is odd, and the cubic component $t=4z-3$ is already excluded. The quintic implies $\delta=m^2$. Put
$$
 X=-2m,\qquad Y=8z+2m^2+2m-5,\qquad F=2Y-X^2+2X+10.
$$
Then the quotient has Weierstrass model
$$
 E\colon Y^2+XY=X^3-X+9,\qquad F=16z.
$$
Its Weierstrass discriminant is $-35584$. The inverse is $m=-X/2$, $z=F/16$, $t=(m^2-1)/(4z)-1$ on the same regular part. The selected $m$ is the signed norm in the equal-corner chart and its negative in the opposite-corner chart, after dividing the integer selected norm by $L$. [Forward and inverse maps](../lean/MagicSquareResearch/TripleLightQuinticQuotientElliptic.lean) · [Discriminant and translations](../lean/MagicSquareResearch/TripleLightQuinticQuotientTranslate.lean)

If $Z=(X,Y)$ on $E$ and $X\ne\pm2$, the two conditions are exactly
$$
 \begin{aligned}
 F\text{ is a square}&\iff \tfrac12 X(Z+(-2,-1))\text{ is a square},\\
 16-F\text{ is a square}&\iff X(Z+(2,3))+2\text{ is a square}.
 \end{aligned}
$$
Here $X(\cdot)$ denotes the abscissa on $E$. The chord identities give the right-hand quantities as $F/(X+2)^2$ and $4(16-F)/(X-2)^2$. The vertical fibres $X=-2$ and $X=2$ give $F\in\{0,8\}$ and $F\in\{0,16\}$, respectively. All those values are excluded by $0<F<16$ and squarehood. The endpoint controls $(2,3)$ and $(2,-5)$ both pass the two bare square tests and fail the strict bounds. [Translated tests on the same physical point](../lean/MagicSquareResearch/TripleLightQuinticQuotientPhysical.lean) · [Endpoint controls](../lean/MagicSquareResearch/TripleLightQuinticQuotientElliptic.lean)

The algebra of the square functions also gives the genus of their covers. The function $F$ has an order-four pole at infinity and simple zeros at $(2,-5)$ and $(8,19)$, with an additional double zero at $(-2,-1)$. The function $16-F$ has an order-four pole and zeros of orders three and one at $(2,3)$ and $(0,3)$. The fibre factorizations give the orders since $2Y+X$ is nonzero at all these finite points. The odd-valuation supports are disjoint. Riemann–Hurwitz gives genus two for either individual double cover and genus five for their compositum. The two translated genus-two models are the even sextics
$$
 8a^6+a^4-2a^2+9\qquad\text{and}\qquad 4b^6-23b^4+40b^2+16
$$
with a square on the other side. The other elliptic quotients of these sextics have equations $\eta^2=\xi^3-2\xi^2+9\xi+648$ and $\eta^2=\xi^3+40\xi^2-368\xi+1024$. PARI returns rank bounds $[1,1]$ for $E$, $[1,1]$ for the first companion and $[2,2]$ for the second, with trivial torsion in all three cases. These are computational diagnostics. The algebraic transport does not depend on them. [Fibre identities and sextics](../lean/MagicSquareResearch/TripleLightQuinticQuotientTranslate.lean) · [Rank probe](../evidence/TripleLightQuinticQuotientRanks.gp)

## Scope of a lift

A quotient point must recover a signed $y$ with $y^2=z$ and $x=ty$ in the chosen chart. The square tests give the complementary rational coordinates. The normalized phases must still come from the actual fourth powers $A/L=(P/\bar P\cdot Q/\bar Q)^4$ and $B/L=(Q/\bar Q\,/\, (P/\bar P))^4$. Their quotient and product remain the eighth powers of the two individual phases. Keep the corner and heavy signs and apply the exact signed recovery to $R^8$ with the required primitive coprime support. Distinct nonzero absolute offsets then give the actual board. Both remaining sign cases are open with these constraints. [Signed eighth-power recovery and board](../lean/MagicSquareResearch/TripleLightAllHalfEdgePhysical.lean)

