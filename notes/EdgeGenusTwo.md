# Genus-two quotients of the coupled edge quartics

The workshop previously counted the six quotients by character type.
The equations and maps below specify them over $\mathbb Q$.

## Rational maps

Write $z=(R,S/2,U/2,1)$. For a pair of labels $i,j$ and its complement
$k,l$, set
$$
X=(z_i/z_j)^2,\qquad
Y=m(z_i/z_j)(z_k/z_j)^2(z_l/z_j)^2.
$$
The following table gives $Y^2=qX(aX^2+b)(cX^2+d)$ and the value of
$m$. The labels $0,1,2,3$ stand for $R,S/2,U/2,1$ in that order.

| Pair | $q$ | $(a,b)$ | $(c,d)$ | $m$ |
| --- | ---: | --- | --- | ---: |
| 01 | 3 | $(-20,21)$ | $(-77,80)$ | 3 |
| 02 | 3 | $(20,1)$ | $(-17,80)$ | 63 |
| 03 | 1 | $(77,3)$ | $(17,63)$ | 80 |
| 12 | 3 | $(21,-1)$ | $(-17,77)$ | 60 |
| 13 | 1 | $(80,-3)$ | $(17,60)$ | 77 |
| 23 | 1 | $(80,-63)$ | $(77,-60)$ | 17 |

Indeed, $z_i^4$ are the four distinct affine forms
$x,(77x+3)/80,(17x+63)/80,1$ in $x=R^4$. For each pair, the two
complementary forms satisfy linear equations with coefficients from
the table. The fourth power of $Y$ has Kummer exponents $(1,3,2,2)$
on $(i,j,k,l)$, modulo four. Thus over $\mathbb Q(i)$ this is precisely
the cyclic quotient for that odd pair. The displayed maps already
descend to $\mathbb Q$. The nonzero discriminant factors in Lean
ensure smooth odd-quintic genus-two models. On the image of the
coupled cover, $X$ is a positive square and $X=1$ is equivalent to
$R^4=1$. The points at $X=1$ are $(1,\pm m)$.
[Maps and collision fibers](../lean/MagicSquareResearch/EdgeGenusTwo.lean)

## Torsion of the collision images

Take the classes of $P=(1,m)$ and the point at infinity. For the
following pairs of good primes, the table gives the Jacobian orders
and their gcd.

| Model | First prime and order | Second prime and order | Gcd |
| --- | --- | --- | ---: |
| 01 | $13,144$ | $29,788$ | 4 |
| 02 | $13,148$ | $19,392$ | 4 |
| 03 | $13,272$ | $19,328$ | 8 |
| 12 | $13,272$ | $19,328$ | 8 |
| 13 | $13,148$ | $19,392$ | 4 |
| 23 | $13,200$ | $37,1332$ | 4 |

For the counts over $\mathbb F_{p^2}$ use $u^2=2$. The norm of
$a+bu$ is $a^2-2b^2$, which determines its square character.
With $N_1,N_2$ the two curve counts, the Jacobian order is
$(N_1^2+N_2)/2-p$. This follows by counting degree-two effective
divisors and applying Riemann–Roch in degree two. All classes have
one effective divisor except the canonical class, whose fiber is
$\mathbb P^1$. The cross-prime divisibility checks allow
prime-to-characteristic torsion injection to give the displayed gcd
bounds on the full rational torsion.

For 03 and 12, the models modulo 19 have the three distinct finite
rational branch roots $0,\pm4$ and $0,\pm3$, respectively. Their
classes relative to infinity give three independent 2-torsion
classes by the even-subset description of hyperelliptic 2-torsion.
Since the Jacobian order is $8\cdot41$, this accounts for its entire
2-Sylow subgroup. Both exceptional gcd bounds therefore also give
rational torsion of exponent two. Over $\mathbb Q$ each quintic has
one irreducible linear factor and two irreducible quadratic factors,
so its rational Jacobian torsion is $(\mathbb Z/2)^2$.
The class $[P-\infty]$ has infinite order in all six cases.
A function with pole at most $2\infty$ is a linear polynomial in
$X$. Its zeros over $X=1$ occur at both points, since $m\ne0$, so
$2P-2\infty$ cannot be principal.

Lean checks the finite counts, branch roots, gcds, and nonsplit
quadratics. The geometric deductions are written above.
[Reduction arithmetic](../lean/MagicSquareResearch/EdgeGenusTwoReduction.lean)

## The rank-one disk criterion on model 03

The curve is
$$
C_{03}:Y^2=X(77X^2+3)(17X^2+63),\qquad X=R^2.
$$
The exact edge conditions put every image in the two residue disks
of $(1,\pm80)$ at 19. The common denominator is a unit at 19 by
the denominator-prime theorem. The two diagonal quartics at 19
leave $R^4=1$ or $4$. The square class 935 of $5049-1309R^4$
excludes 4. Since $-1$ is nonsquare at 19 the remaining case has
$X=1$ in the residue field. Lean proves the implication from
uniqueness in these two disks to collision on the full edge.
[Exact disk statement](../lean/MagicSquareResearch/EdgeGenusTwoNineteen.lean)

At 19 put $D_P=[(1,80)-\infty]$ and $D_W=[(0,0)-\infty]$.
An exact Cantor calculation gives $41D_P=0$ after reduction.
The rational divisor $42D_P+D_W$ has Mumford polynomials modulo
$19^2=361$
$$
u=X^2+132X,\qquad v=327X+152.
$$
After reduction this is $P+(0,0)-2\infty$. The two roots of $u$
give the lifts $X_P=229$ and $X_W=0$ modulo 361.
Thus $(X_P-1)/19=12$ and $v(X_W)/19=8$ modulo 19.
For the differentials $(dX/(2Y),X\,dX/(2Y))$, the log of $41D_P$,
divided by 19, is
$$
\left(\frac{12}{160}+\frac{8}{189},\frac{12}{160}\right)
=(3,11)\pmod {19}.
$$
At $P$ this uses the local coordinate $X-1$. At the Weierstrass
point use $Y$ and $dX/(2Y)=dY/f'(X)$ with $f'(0)=189$.
The two distinct reductions make this translated Mumford chart
regular. The eight-step certificate checks the five doublings through $32D_P$
and the three compositions forming $34D_P$, $8D_P+D_W$, and their
sum. For tangents it verifies the inverse of $2v$ modulo $u$.
For secants it verifies the Bézout identity for the two monic
polynomials. The lifted ordinate congruences, reduction identity
and unit leading coefficients then determine the reduced Mumford
pair modulo 361 at each step. [Kernel certificate](../lean/MagicSquareResearch/EdgeGenusTwoCantor.lean) ·
[Exact rational Cantor computation](../evidence/logs/EdgeGenusTwoNineteenCantor.log) ·
[Trace inputs](../evidence/logs/EdgeGenusTwoNineteenTrace.log)

If the rank is at most one, the nonzero class $D_P$ spans the
logarithm line. An annihilating differential has coefficients
congruent to $(11,-3)$ modulo 19, so it is nonvanishing in the
two disks with $X=1$ and $Y=\pm80$ modulo 19. Its integral from
the known point in either disk has a unit linear coefficient.
All higher terms have larger valuation there, since integration
divides the $n$th term by $n$ and the disk parameter is divisible
by 19. Each disk therefore has just the known rational point
under the rank-one hypothesis. In combination with the disk
restriction this proves collision on the exact edge.

The rank-one hypothesis is false. The exact two-way Richelot descent
gives rank three for $J_{03}$. Among the six quotients, $01$ is the only
remaining rank-one candidate. Rank one for $J_{01}$ would suffice by
the disk calculation at $43$. [Rank of 03](EdgeRichelot.md) ·
[Other Jacobians and their disk criterion](EdgeOtherJacobians.md)

[Map audit](../evidence/logs/EdgeGenusTwo.lean.log) ·
[Reduction audit](../evidence/logs/EdgeGenusTwoReduction.lean.log) ·
[Disk audit](../evidence/logs/EdgeGenusTwoNineteen.lean.log) ·
[Cantor audit](../evidence/logs/EdgeGenusTwoCantor.lean.log)
