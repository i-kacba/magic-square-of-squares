# Addition of the physical parameter at positive depth

Work on the integral short model $E_D:y^2=x^3-D^2x$. Write
$a_4=-D^2$, $t=-x/y$, $w=-1/y$, with both parameters zero at infinity.
The curve equation in this chart is $w=t^3+a_4tw^2$.

For two finite chart points, put

$$
\lambda=\frac{t_1^2+t_1t_2+t_2^2+a_4w_1^2}
 {1-a_4t_2(w_1+w_2)},\qquad \nu=w_1-\lambda t_1.
$$

The difference of the chart equations gives $w_i=\lambda t_i+\nu$
for both inputs. In affine coordinates this is $\nu y=\lambda x-1$.
When the inputs coincide the same quotient gives the tangent. The chart
formula proved using Mathlib's affine addition and cubic coefficient
identities is

$$
t(P+Q)=t_1+t_2+\frac{2a_4\lambda\nu}{1+a_4\lambda^2},
\qquad w(P+Q)=\lambda t(P+Q)-\nu.
$$

The case $\nu=0$ is an inverse pair and the sum is infinity.
`chart_add_finite` assumes the two displayed denominators are nonzero.

For a prime $p$ and $s>0$, `depthSubgroup` consists of rational points
at infinity or in the chart with $t\in p^s\mathbb Z_p$ and
$w\in p^{3s}\mathbb Z_p$. At this depth for $t$, integrality of $w$
implies the cubic depth bound. The first denominator is $1$ modulo
$p^{4s}$, so $\lambda\in p^{2s}\mathbb Z_p$ and
$\nu\in p^{3s}\mathbb Z_p$. The second denominator is also $1$ modulo
$p^{4s}$. Addition preserves the subgroup. Its error
in $t$ lies in $p^{5s}\mathbb Z_p$. `parameterMod` is the resulting
homomorphism into $\mathbb Z/p^{2s}\mathbb Z$.

On the oriented physical axis with step $S=p^s k$ and $p\nmid k$,
`physical_parameterMod` sends the two endpoint differences to residues
whose products with $2y_0$ are $-S$ and $S$. An affine relation
$aP_-+bP_0+cP_+=0$ with $a+b+c=0$ therefore gives
$p^{2s}\mid(c-a)S$. Cancelling $p^s$ and the unit factor $k$ gives
$p^s\mid c-a$.

The physical-axis specialization needs an odd prime, $D\ne0$, $S\ne0$,
$p\nmid y_0$, and endpoint signs chosen to agree with $y_0$ modulo $p$.
It works at primes dividing $D$. The coefficient-sum constraint when
$a+b+c\ne0$ still requires the separate point reduction homomorphism.
The same divisibility holds when an integer prime to $p$ kills the
affine relation. Use on half-points modulo torsion requires a lift to the
physical points with such an annihilator.
