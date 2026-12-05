# Two edges and one corner

For corner displacements $a,b$ the ordered directions are
$(a,b,a+b,a-b)$. After normalization by the center, the two corners are
the half-sum and the half-difference of the edge displacements. The theorem
`GlobalQuartet.grid_signed_edge_edge_corner_product` takes phase units
projecting to these four directions. It excludes both values $1,-1$ of a
three-factor product, for either edge order, either corner, and every
independent inversion. Its grid hypotheses are injectivity and positive
square cells. The wrapper `full_grid_signed_edge_edge_corner_product` uses
the magic lines to derive this form directly on the original integer board.

For either edge, let $r,s$ be the opposite square roots divided by the
center root. They satisfy $r^2=1+c$ and $s^2=1-c$. The rational unit
$((r+s)/2,(r-s)/2)$ squares to $(rs,c)$. Reversing the sign of one root
accounts for the opposite real coordinate. Multiplication of the half
angle by $i$ accounts for a minus sign on the phase.

For the projected product, choose edge representatives with imaginary
parts $c,d$. The two real coordinates can be reversed together to replace
the negative product-imaginary case by the positive one. If $u,v$ are their
rational half angles, let $M=uv$ and $N=u/v$. Then
$c+d=2\Im(M)\Re(N)$ and $c-d=2\Re(M)\Im(N)$. The asserted projection gives
$\Im(M)(\Re(N)-2\Re(M))=0$. In the second case the two unit-circle
identities put
$(4\Re(M)^2,4\Re(M)\Im(M)\Im(N))$ on
$Y^2=X(X-1)(X-4)$. The existing Lean lemma
`MagicSquareCollisionCurve.zero_ordinate` forces a zero corner or equal
edge magnitudes. Both are excluded by injectivity.

## Separate investigation of weights (1,1,2)

Choose the signed projections so that the selected corner is the mean of
the two edge projections. The relation permits independent inversions and
both product signs throughout this section.

For weight two on the corner, consider $UV=\pm W^2$ after absorbing the
three exponent signs into the orientations. Negations used to normalize
the edge imaginary parts preserve the union of the two product signs.
With the same $M,N$ as above, $W=\pm M$ or $W=\pm iM$. The former case gives
$|\Re(N)|=1$ because the corner is nonzero, so the edges coincide. The
latter gives $(\Im(M)\Re(N))^2=\Re(M)^2$. Write $t=\Re(N)$,
$n=\Im(N)$ and $k=1/|\Im(M)|$. Then $t\ne0$ and
$n^2=1-t^2$, $k^2=1+t^2$. The rational triangle with legs $k+n,k-n$ and
hypotenuse $2$ has positive square area $t^2$, contradicting Fermat's
right-triangle theorem. This is a mathematical argument outside the Lean
certificate.

For weight two on an edge, writing the squared edge as $(x,c)$, the other
as $(y,d)$, with $cx\ne0$ by distinctness and the positivity of both cells,
and the product sign as $\varepsilon=\pm1$, the equation becomes
$4xc\,y+(2(x^2-c^2)-\varepsilon)d=\varepsilon c$. The unit-circle
discriminant is $1+7c^2$ in the positive case and $9(1-c^2)$ in the negative
case. The positive case therefore supplies a point with nonzero ordinate on
$Y^2=X(X-1)(X+7)$, by taking $X=-7c^2$ and $Y=7cx\sqrt{1+7c^2}$.
PARI/GP gives rank zero and torsion $(\mathbb Z/2\mathbb Z)^2$ for the
model `ellinit([0,6,0,-7,0])`, which leaves only points with ordinate zero
and the point at infinity. See `logs/EdgeEdgeCharacterProgression.log`.

In the negative case put $A=4xc$, $B=2(x^2-c^2)+1$, and $L=A+iB$. The line
on the unit circle is the quadratic $\bar L Z^2+2cZ+L=0$. One root is
$Z_1=-\bar U$, which would repeat the edge magnitude. The product of this
root with the other root is $L^2/(A^2+B^2)$. Both root phases are squares in
$\mathbb Q(i)$, since their rational half angles exist. Thus the positive real
number $A^2+B^2=1+8x^2$ is a square in $\mathbb Q$. This yields
$(X,Y)=(-8x^2,8xc\sqrt{1+8x^2})$ on $Y^2=X(X-1)(X+8)$ with $Y\ne0$.
With $z=X-1$ this is the dual curve $Y^2=z(z+1)(z+9)$. The isogeny to the
collision curve has ordinate $Y(z^2-9)/(8z^2)$. Since $z< -1$ and the
ordinate must vanish, $z=-3$, which gives $x^2=1/4$ and $c^2=3/4$ over
$\mathbb Q$, an impossibility.


Thus all placements of the exponent two are excluded by this separate
mathematical argument. The rank calculation and the reductions for these
weights are outside the Lean certificate.
