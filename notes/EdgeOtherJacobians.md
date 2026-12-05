# Jacobians of the other genus-two edge quotients

The six Jacobians are pairwise nonisogenous over $\mathbb Q$. Five have
rank at least two. The remaining rank-one candidate is $J_{01}$. For that quotient,
rank one now implies collision on the full edge by Chabauty at $43$.

| Quotient | Original and dual Richelot image orders | Rational rank |
| --- | --- | --- |
| 01 | $8\le i\le32,\ j=4$ | $1\le r\le3$ |
| 02 | $i=16,\ j=4$ | $2$ |
| 03 | $i=16,\ j=8$ | $3$ |
| 12 | $8\le i\le32,\ j=8$ | $2\le r\le4$ |
| 13 | $i=16,\ j=4$ | $2$ |
| 23 | $i=16,\ j=8$ | $3$ |

Here $i=[J:\psi J']$ and $j=[J':\phi J]$, with $\phi$ the Richelot
isogeny and $\psi$ its dual. The earlier exact rank of $J_{03}$ is
from [EdgeRichelot.md](EdgeRichelot.md).

## Separation over the rationals

The three columns give $p+1-\#C_{ij}(\mathbb F_p)$ at good primes.

| Quotient | 13 | 29 | 37 |
| --- | ---: | ---: | ---: |
| 01 | 2 | 0 | 0 |
| 02 | 0 | 2 | -6 |
| 03 | -6 | 10 | 14 |
| 12 | -6 | -10 | 14 |
| 13 | 0 | 2 | 6 |
| 23 | -2 | 4 | 0 |

An isogeny over $\mathbb Q$ induces equal traces on the rational Tate
modules. These distinct triples also rule out any isomorphism of two
quotient curves over $\mathbb Q$. Lean checks good reduction of the
models at these primes and computes the three traces by counting
affine ordinates and the point at infinity. [Trace certificate](../lean/MagicSquareResearch/EdgeOtherJacobians.lean)

## Two-way Richelot descent

For an equation $Y^2=qX(aX^2+b)(cX^2+d)$ in the quotient table, put
$$
L=qac,\quad A=q^2ac^2b,\quad B=q^2ca^2d,\qquad
(Z,W)=(LX,L^2Y).
$$
The monic equation is $W^2=Z(Z^2+A)(Z^2+B)$. The same Richelot
correspondence as for $03$ gives the monic dual with coefficients
$(-4A,-4B)$. Its equation in the smaller coordinates is
$Y^2=-2qX(aX^2-b)(cX^2-d)$, with scale $-2L$. The two quadratic
branch factors are nonsplit over $\mathbb Q$ in each model. Thus
each rational kernel has order four and agrees with the rational
2-torsion. Evaluation of $Z$ and $Z^2+A$ gives the two coordinates
of the Kummer map on $J/\psi J'$, with the analogous formula for
the dual. The index formula is $ij=16\cdot2^r$.

The original and dual monic quintic discriminants have support in
$\{2,3,5,7,11,17\}$. At any other finite place the Kummer images
are unramified, so the two entries of a global candidate may be
represented by signed squarefree products of these six primes.
The Richelot composition index over $\mathbb Q_p$ gives the
product of the two local image orders as $64$ at $2$ and $16$
at odd $p$, including when local 2-torsion grows. On the real
locus the sign image is trivial when both coefficients are
positive and full when both are negative. When $A<0<B$ its
nonidentity pair is $(-,-)$, and when $B<0<A$ it is $(-,+)$.
These are read off from the intervals with positive quintic.
Norms on conjugate pairs are positive.

At each finite place start with the two quadratic branch classes.
The table gives the additional abscissae in monic coordinates on
the original and the dual, in that order. A dash denotes an
empty list. $D$ is the quadratic local divisor below.

| Quotient | 2 | 3 | 5 | 7 | 11 | 17 |
| --- | --- | --- | --- | --- | --- | --- |
| 01 | $(-3,-18);(-48,32)$ | $3;\text{--}$ | — | — | $-11;\text{--}$ | — |
| 02 | $-2;32$ | $(6,-12);\text{--}$ | — | $2;1$ | $1;-2$ | — |
| 12 | $-7;D$ | $-9;\text{--}$ | $(1,6);(1,6)$ | — | $-1;\text{--}$ | $51;102$ |
| 13 | $(-48,-288);(-12,-56)$ | — | — | $2;1$ | $4;1$ | $51;102$ |
| 23 | $-32;-12$ | $3;\text{--}$ | — | — | $-11;\text{--}$ | $(4,28);(2,3)$ |

Every generator has a local ordinate by the valuation and unit
square tests. The generated orders have the required product in
each column, which proves completeness on both sides. The global
intersections have respective sizes $(32,4),(16,4),(32,8),(16,4)$
and $(16,8)$. The selected rational affine divisors are as follows,
in the smaller coordinates of their models.

| Quotient | Original points | Dual points |
| --- | --- | --- |
| 01 | $(1,3)$ | — |
| 02 | $(1,63),\,(-5/2,315/2)$ | — |
| 12 | $(1,60)$ | quadratic divisor |
| 13 | $(1,77),\,(2/5,392/25)$ | — |
| 23 | $(1,17),\,(10/7,5780/49)$ | $(-3/56,3547152/56^3)$ |

Together with the branch classes, the independent
rational squareclass pairs give image orders at least $(8,4)$,
$(16,4)$, $(8,8)$, $(16,4)$ and $(16,8)$.
[Local and global certificate](../lean/MagicSquareResearch/EdgeOtherJacobiansLocal.lean)

### The two quadratic divisors for 12

The small dual is $Y^2=-6X(21X^2+1)(-17X^2-77)$.
With $T=hX$ and $T^2+lT+hm=0$, reduce $h^6f(T/h)$ to $aT+b$.
If $n^2=b^2-abl+a^2hm$ and $k^2=2b-al+2n\ne0$, its square
root is $k/2+(a/k)(T+l/2)$. The monic abscissa polynomial
has constant term $r=(2142)^2m/h$ and linear coefficient
$s=2142l/h$. The Kummer pair is represented by
$(r,(218484-r)^2+218484s^2)$.

Over $\mathbb Q$ take $(h,l,m)=(3,-48,7)$,
$(a,b)=(33786408960,-14918722560)$,
$n=-339655680$ and $k=1261440$. This irreducible quadratic
gives the pair $(21,30)$ modulo squares. It is independent of
the branch classes $(21,21)$ and $(1309,1)$, proving the
dual lower bound of $8$.

Over $\mathbb Q_2$ take $(h,l,m)=(1,-20,-23)$.
The trace and norm calculation gives
$(a,b)=(407119872,443962560)$ and $N=-149207396216832$.
The integer $r_0=222400$ has valuation $6$, with
$v_2(r_0^2-N)=25$. Hensel's lemma gives a square root of
$N$ congruent to $r_0$ modulo $2^{19}$. Choose its negative for
$n$. The value of $2b-al-2r_0$ is $2^{16}\cdot137785$, with
odd unit $1\bmod8$. This class is stable after replacing $r_0$
by the exact root, so $k$ exists. The new evaluation has code
$24$ and doubles the known dual local image at $2$.
[Quadratic certificate](../lean/MagicSquareResearch/EdgeOtherJacobiansQuadratic.lean)

## The remaining 01 rank premise

On the original side the known rational subgroup has order $8$,
generated by $(-105,-105)$, $(-385,1)$ and $(1155,-5)$.
Its quotient in the order-$32$ Selmer group has basis represented
by $(2,30)$ and $(-5,-5)$. The four cosets are represented by
$(1,1)$, $(2,30)$, $(-5,-5)$ and $(-10,-6)$. To prove rank one it
suffices to exclude rational realization of the three nonidentity
cosets. A rational divisor in any of them excludes rank one.

The full 2-descent uses the odd-degree $Z-\theta$ map into the
kernel of the norm from
$\mathbb Q\times\mathbb Q(\sqrt{105})\times\mathbb Q(\sqrt{385})$
on squareclasses. The roots are $0,\pm462\sqrt{105},\pm240\sqrt{385}$.
There are $26$ global binary coordinates. Seven come from the
rational factor, nine from $\mathbb Q(\sqrt{105})$, and ten from
$\mathbb Q(\sqrt{385})$. The lists of field elements are in the
certificate. Their completeness can be verified as follows.

- The Minkowski bounds $\sqrt{105}/2$ and $\sqrt{385}/2$ show
  that the class groups are generated by primes in the six-place
  set. Since the localized class groups are trivial, any element
  with even valuations outside this set is an $S$-unit modulo a square.
- The displayed $S$-unit valuation lattices have determinant of
  absolute value $2$ in both fields. Order the two primes above
  $2$ first. The first two valuation columns are $(2,0)$ and
  $(1,1)$ in these two rows, and the remaining entries form an
  identity matrix in the other rows. No element with valuation
  vector $(1,0,0,\ldots,0)$ can exist. Such an element would be
  integral of norm $\pm2$, which would give $u^2-Dv^2=\pm8$
  in half-integral coordinates. Both signs are nonsquares modulo
  $5$ since $5\mid D$. Hence the index-$2$ lattice is the full
  valuation lattice.
- The two ordinary unit generators of squareclasses in each field
  are $-1$ and the listed totally positive norm-one unit. If
  $a+b\sqrt D$ is a square of norm $\pm1$, the square of the
  rational part of its root is $(a+1)/2$ or $(a-1)/2$.
  Both are nonsquares for each listed unit. Dirichlet's unit
  theorem then gives generation modulo squares.
  [Valuation replay](../evidence/logs/EdgeOtherJacobiansUnits.log)

At the finite places every local basis uses the two rational branch
divisors and the following additional monic abscissae. At $2$ use
$4620,-3,55440,-18$, and at $3$ and $11$ use $4620$. The dimensions
at $2,3,5,7,11,17$ are $6,3,2,2,2,2$. They reach
$\log_2 |J(\mathbb Q_p)[2]|+2\,\mathbf 1_{p=2}$.
At the real place the two branch classes span dimension two.
All admissible sign patterns are in their span, as can be checked
along the three real intervals of the quintic.

For an odd ramified quadratic place use $\sqrt D$ as uniformizer.
The two terms have valuations of opposite parity, and after
normalization the dominant term gives the residue. At an inert
place the residue-square character is that of its norm. At split
places, Lean checks that the specified root approximations give
enough precision for each evaluation. The norm equations and
membership in all these local images give a binary matrix of
rank $21$ on the $26$ columns. At the remaining odd good primes,
valuation parity zero is the unramified condition, and all
unramified classes lie in the good-reduction Kummer image.
The resulting dimension is $5$. The full 2-descent therefore
leaves the same upper bound $r\le3$.
[Full 2-descent certificate](../lean/MagicSquareResearch/EdgeOtherJacobiansFullTwo.lean) ·
[Matrix replay](../evidence/logs/EdgeOtherJacobiansFullTwo.log)

## A consequence for all lifts through 01

On the exact cover let $X=(R/(S/2))^2$. The original Richelot
classes are $([1155],[-5])$, the classes of $(1,3)-\infty$.
Indeed $Z/1155=4X$ and
$(Z^2-22411620)/(-5)=462^2(U/S)^4$. On $01$ the dual Selmer group
is attained by the two branch classes and has order $4$. The
composition index gives $\psi J'(\mathbb Q)=2J(\mathbb Q)$.
Thus every lifted divisor is in the collision class modulo $2J$.

By the full Kummer map the two relative elements
$$
\frac{X-\sqrt{105}/10}{1-\sqrt{105}/10},
\qquad
\frac{X-4\sqrt{385}/77}{1-4\sqrt{385}/77}
$$
are squares in their respective quadratic fields. Their rational
parts are $21-20X$ and $(80-77X)/3$. Their norms are $(U/S)^4$
and $(2/S)^4$. Taking traces of square roots supplies two necessary
rational square tests
$$
2(21-20X)\ \pm\ 2(U/S)^2,\qquad
\frac{2(80-77X)}3\ \pm\ 2(2/S)^2,
$$
where at least one sign works in each expression. This applies
without a rank-one hypothesis. [Lift arithmetic](../lean/MagicSquareResearch/EdgeOtherJacobiansLift.lean)

## The conditional disk step on 01

At $43$ the common denominator is a unit by the existing
exact-edge theorem. Modulo $43$, the two quartic equations and
the two factor square tests
$
238(1309R^4+2499),\qquad 22(1309R^4+99)
$
force $R^4=1$. The first quartic then gives $S^4=16$.
As $-1$ is nonsquare, $R^2=1$ and $(S/2)^2=1$.
Thus the exact-cover image on $01$ reduces to $(1,\pm3)$.
Lean proves the implication from uniqueness in these two disks
to the collision on the original edge. [Disk transport](../lean/MagicSquareResearch/EdgeOtherJacobiansDisks.lean)

Put $P=(1,3)$, $W=(0,0)$ and write $D_P,D_W$ for their
classes relative to infinity. Cantor composition modulo $43^2$
gives $483D_P+D_W$ the Mumford polynomials
$
u=X^2+85X,\qquad v=1551X+1118.
$
After reduction this is $P+W-2\infty$, so $482D_P$ reduces to zero.
The two abscissae are $1764=1+43\cdot41$ and $0$ modulo $43^2$.
The ordinate at the latter is $1118=43\cdot26$. In the chart
translated by $P+W-2\infty$ the two points have distinct
reductions. With differentials $(dX/(2Y),X\,dX/(2Y))$ the log of
$482D_P$ divided by $43$ is
$
\left(\frac{41}{6}+\frac{26}{5040},\frac{41}{6}\right)
=(36,14)\pmod {43}.
$
At $W$ the local parameter is $Y$, and $f'(0)=5040$.
The composition checks all used inverses, Bézout identities,
ordinate congruences, reductions and unit leading coefficients.
[Cantor certificate](../lean/MagicSquareResearch/EdgeOtherJacobiansCantor.lean)

If $J_{01}$ has rank one, the nonzero log spans its rational
Mordell–Weil log line. An annihilator then reduces to the
differential with coefficients $(14,-36)$, which is nonzero
at both disk centers. On either disk its integral from the
center has a unit linear coefficient in $X-1$. Higher terms
have strictly greater valuation there, even after division by
their integration indices. A rational point in the disk must
therefore be its center. In particular **rank one for $01$
implies collision on the full edge**. The disk argument is
classical, with its finite transport and first-order computation
checked in Lean.
[Cantor replay](../evidence/logs/EdgeOtherJacobiansDisksGood.log)

## Audit boundary

Lean checks the model identities, traces, rational and local
evaluation data, span orders, global class counts, full 2-descent
matrix rank, the rational trace-square implications, transport to
the two disks at $43$, and the Cantor calculation. The
geometric Richelot and full Kummer identifications, local square
criteria, good-reduction argument, and class group and unit
arguments are classical. The witness searches only selected
explicit divisors for the lower bounds.

[Models](../evidence/logs/EdgeOtherJacobians.lean.log) ·
[Quadratic tests](../evidence/logs/EdgeOtherJacobiansQuadratic.lean.log) ·
[Richelot intersections](../evidence/logs/EdgeOtherJacobiansLocal.lean.log) ·
[Full 2-descent](../evidence/logs/EdgeOtherJacobiansFullTwo.lean.log) ·
[Lift arithmetic](../evidence/logs/EdgeOtherJacobiansLift.lean.log) ·
[Disk transport](../evidence/logs/EdgeOtherJacobiansDisks.lean.log) ·
[Cantor trace](../evidence/logs/EdgeOtherJacobiansCantor.lean.log)
