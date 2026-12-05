# Binary class 17 with composite block norms

Write $P=A_0^4$, $Q=A_1^4$, $z=A_2$, $u=z^2$, $v=\bar u$, and
$s=N(z)$. The physical input is an injective grid and an actual fit of
`namedWord 17 A`, with three primitive Gaussian blocks of pairwise coprime
odd norms greater than one. The existing quotient and phase reductions
normalize both physical norm orders to the signs $b=\pm1$, $c=-b$, $d=b$,
with both quotient multipliers equal to one.

## Exact lift and exclusion

Primitivity determines an integer scale $j$ for the coordinates of $Q$.
For $(C,D)=(\Re u,\Im u)$ in the positive sign row and the swapped
coordinates in the negative sign row, the scaled coordinates are
$(C T,D(5D^2-3C^2))$, where $T=C^2+D^2=s^2$. Coprimality of $C,D$ and oddness
of $T$ imply that $j\mid5$. In the original Gaussian coordinates these
identities are

$$
jQ=\begin{cases}
v^3-u(u-v)^2 & b=1,\\
u^3+2u^2v+uv^2+v^3 & b=-1.
\end{cases}
$$

Set $w=-1$ when $b=1$ and $w=1$ otherwise, and $t=v/u$. Then
$jQ/u^3=w((wt)^3+(wt+1)^2)$. Take $d=1$ for $j=\pm1$ and $d=-5$ for
$j=\pm5$. There is a Gaussian integer $\eta$ with $\eta^2jw=d^3$.
Thus $X=dwt$ and $Y=\eta jA_1^2/z^3$ satisfy

$$
Y^2=X^3+d(X+d)^2,\qquad X\bar X=d^2,\qquad \Im X\ne0.
$$

The line through the point and its conjugate has rational slope $m$ and
rational intercept $k$. Its third intersection is affine over $\mathbb Q$.
For $d=-5$ the rational projective curve has only the point at infinity.
For $d=1$ its affine rational points have abscissa zero. In that case the
line identity gives $k^2=1$, $2mk=1$, and $m^2=1+2\Re X$. Consequently
$\Re X=-3/8$ and $(8\Im X)^2=55$, impossible over $\mathbb Q$.

`BinaryLastCompositeCurve.lean` proves
`ThreePrimeResidual.Physical.Binary.Last.Composite.excluded_of_rational_points`.
Its only inputs beyond the actual fit and standard block hypotheses are
the two rational affine point classifications `RationalOne` and
`RationalMinusFive` in `BinaryLastCompositeTrace.lean`.
`BinaryLastCompositeRanks.gp` verifies rank zero for the two curves using
PARI/GP and verifies torsion orders 3 and 1, respectively. It also checks
that $(0,1)$ has order three on the first curve. This supplies both rational
point classifications for the mathematical argument. The rank and torsion
calculations are external to Lean.

## Independent necessary conditions proved in Lean

The physical fit gives a Gaussian factorization $\bar z=v_+v_-$. The norm
parts $s_+=N(v_+)$ and $s_-=N(v_-)$ are coprime and both exceed one. The
fourth powers are assigned to opposite factors
$A_0^2+T_0$ and $A_0^2-T_0$, where $T_0=i\overline{A_1^2}$ or
$\overline{A_1^2}$ according to the sign. Each part satisfies
$s_\pm^4\le (N(A_0)+N(A_1))^2$ and $s_\pm<20s_\mp^3$.
A unit part would put all of $\bar z^4$ on the other side and contradict
the existing small-norm endpoint.

The two aligned equations also imply
$s^2\mid N(A_0)^4-2N(A_1)^4$. In particular, 2 has a fourth root modulo
$s^2$. Every rational prime of $s$ is 1 modulo 8, and its only possible
value below 89 is 73. The coprime nonunit parts therefore force
$s\ge73\cdot89=6497$.
