# Higher descent on the 01 quotient

The first 2-descent bounded the rank of $J_{01}(\mathbb Q)$ by
$[1,3]$. The subsequent Fisher–Yan computation proves rank one.
This note constructs a rational point on the twisted Kummer surface
of one of the two residual basis classes. It lifts on the $-3$ twist and
supplies a point for the Fisher–Yan Cassels–Tate calculation.
[Rank-one result and full edge](EdgeJ01FisherYan.md)

## Full 2-Selmer representatives

Write $J$ for the monic model
$$
W^2=Z(Z^2-22411620)(Z^2-22176000).
$$
The odd-degree squareclass algebra is
$$
L=\mathbb Q\times\mathbb Q(\sqrt{105})\times\mathbb Q(\sqrt{385}),
\qquad \theta=(0,462\sqrt{105},240\sqrt{385}).
$$
Projection to the original Richelot image is the rational
coordinate and the norm of the second coordinate. On the full
2-Selmer group this projection is an isomorphism. Its kernel is
the image of $\operatorname{Sel}(\phi)$ modulo the connecting
image of $J'[\psi](\mathbb Q)$ in the exact sequence
$$
0\longrightarrow J[\phi]\longrightarrow J[2]\longrightarrow
J'[\psi]\longrightarrow0.
$$
Both groups have order four and the connecting map is injective
because $\phi(J[2](\mathbb Q))=0$. Locally a lift in the
kernel comes from a rational divisor $\psi(P')$, and its
preimage differs from the Kummer class of $P'$ by a connecting
class of a local kernel point. Thus the local Selmer conditions
on the kernel are exactly the ones for $\phi$. The domain and
codomain of the projection have order 32 by the earlier descent.
[First descent](EdgeOtherJacobians.md#the-remaining-01-rank-premise)

Adding the known rational classes changes the three nonidentity
cosets to the diagonal pairs $(70,70),(21,21),(30,30)$.
Their lifts to $L^\times/L^{\times2}$ are as follows.

| Previous pair | $c$ | $a+b\sqrt{105}$ | $d$ | 26-bit mask |
| --- | ---: | --- | ---: | ---: |
| $(2,30)$ | 70 | $(35+\sqrt{105})/2$ | 22 | 668442 |
| $(-5,-5)$ | 21 | $(483-47\sqrt{105})/2$ | 1 | 11028 |
| $(-10,-6)$ | 30 | $(15+\sqrt{105})/2$ | 22 | 661518 |

The masks use the $S$-unit order from the full 2-descent.
Multiplication by $(41-4\sqrt{105})^2$ simplifies the first two
quadratic coordinates. The square change in the third coordinate
is $191662+9768\sqrt{385}=22(66+(37/11)\sqrt{385})^2$.
Lean checks the mask products and their orthogonality to the
replayed norm and local equations. [Mask replay](../lean/MagicSquareResearch/EdgeJ01SecondDescentClasses.lean) ·
[Exact row data](../evidence/logs/EdgeJ01SecondDescentReps.log)

The same exact sequence explains a limitation of a second
Richelot pairing on the dual Jacobian. Every class of
$\operatorname{Sel}(\psi)$ lifts to $\operatorname{Sel}_2(J)$.
Consequently its image in $\Sha(J')[\psi]$ is in $\phi\Sha(J)$.
Adjunction for the Cassels–Tate pairing makes the pairing of
these classes with $\Sha(J')[\psi]$ zero. The relevant remaining
pairing is on $\operatorname{Sel}_2(J)$ itself.

## Equations for the covers

For one row in the table, let
$$
P(T)=(H/4620)^2T^2+wT+cx^2.
$$
Require $P(\theta)=(c,a+b\sqrt{105},d)
(x,y+z\sqrt{105},m+n\sqrt{385})^2$.
Equating the coefficients and eliminating $w=dmn/120$ gives
$$
\begin{aligned}
21H^2+20cx^2&=20\{a(y^2+105z^2)+210byz\},\\
80H^2+77cx^2&=77d(m^2+385n^2),\\
20\{b(y^2+105z^2)+2ayz\}&=77dmn.
\end{aligned}
$$
This formulation uses three explicit quadrics in projective
five-space. At a reduced degree-two Mumford divisor away from
the branch points the full Kummer evaluation is $u(\theta)$.
Hence a rational realization of a row gives these equations with
$H\ne0$, along with the ordinary condition that the monic
abscissa polynomial divides $f-v^2$.

One may move to this degree-two chart within a fixed class
modulo $2J(\mathbb Q)$ by translating by even multiples of the
infinite-order collision divisor. The excluded loci are the
theta divisor, its branch translates and the image of the
diagonal of $\operatorname{Sym}^2(C)$. None contains a translate
of a positive-dimensional abelian subvariety. For theta this
uses that its normalization is the genus-two curve. The diagonal
maps by multiplication by two from a translate of theta, so
the same statement follows from finiteness of $[2]$. In
particular, the Zariski closure of an infinite cyclic subgroup
cannot be contained in the excluded loci. The two equations for
the coefficients of each square in $L$ and the elimination are
checked in Lean. [Quadrics](../lean/MagicSquareResearch/EdgeJ01SecondDescent.lean)

## A rational Kummer point for $(21,21)$

In the order $(x,H,y,z,m,n)$ take
$$
(1925,-8393,\ 161469/16,\ 80157/80,\ -10395,-334).
$$
This point satisfies all three quadrics. In the small abscissa
$X=Z/4620$, its polynomial is
$$
11881X^2+22545X+13125.
$$
Write $h=11881$, $l=22545$, $m_0=13125$, and put $T=hX$.
In the quadratic field with $T^2+lT+hm_0=0$, the remainder
of $h^6 f_{01}(T/h)$ is $AT+B$, with
$$
A=-2046063903003096726096360,\quad
B=-19002696556808258347668496875.
$$
Its norm has square root $N=11719737294369529115091405375$.
The trace test gives
$$
2B-Al-2N=-3k^2,\qquad k=71452448078310.
$$
Thus the ordinate
$$
V=\frac{3k/2-(A/k)(T+l/2)}{h^3}
$$
satisfies $V^2=-3f_{01}(T/h)$. The quadratic discriminant is
$-115475475=-3\cdot38491825$. The positive factor is nonsquare,
so $-3$ is nonsquare in this quadratic field. This particular
Kummer point therefore lifts to the $-3$ twist and provides no
ordinary rational Mumford divisor on $J$. The squareclass in
the 2-torsion cohomology is the same on the twist, since the
quadratic twist acts trivially on 2-torsion and the evaluation
at a degree-two divisor uses the same $u(\theta)$.

For the twisted Kummer interpretation, use the standard
square-root coordinates for halving a degree-two divisor.
The roots of $u(\theta)$ are $\sqrt{\eta_i}\,ξ_i$ after
normalizing $H$. Their product has the global square-root
normalization because $N_{L/\mathbb Q}(\eta)$ is a square.
The Galois ratios of the square roots give the $J[2]$ cocycle
of $\eta$. Replacing the two ordinates by their negatives
preserves the product constraint and changes the lift by
the Kummer involution. This gives the point on
$\mathcal K_\eta$ and the lift over $\mathbb Q(\sqrt{-3})$.
The reduced divisor is distinct from its negative since
its ordinate is nonzero and the abscissa polynomial avoids
the branch roots.
[Fisher–Yan, Sections 2.2 and 2.6](https://arxiv.org/abs/2306.06011) ·
[Anchor certificate](../lean/MagicSquareResearch/EdgeJ01SecondDescentAnchor.lean) ·
[Discovery log](../evidence/logs/EdgeJ01SecondDescentKummer.log)

## The two direct tangent symbols for $(70,70)$

For this row the equations give the norm identities
$$
\begin{aligned}
847mn&=5\{(y+35z)^2-70(4z)^2\},\\
(x-11n)(x+11n)&=(11/35)\{m^2-70(2H/77)^2\}.
\end{aligned}
$$
They give tangent functions $n$ and $x-11n$ valued in the
same quadratic norm quotient. A primitive local point at $7$
has $y,H,x,m,z$ divisible by $7$ and $n$ a unit. To see this,
reduce the first norm identity modulo $7$ to get $7\mid y$.
The equation $40H^2+2695x^2=847m^2+326095n^2$ forces
$7\mid H$. The first quadric in the form
$3H^2+200x^2=50(y^2+6yz+105z^2)$ gives $7\mid x$.
Reducing the second quadric modulo $49$ then gives $7\mid m$.
The first norm identity now gives $7\mid z$, because
$1120=7\cdot160$. Thus the Hilbert symbol
$(70,n(x-11n))_7$ is nontrivial, its unit test being
$-11$ modulo $7$.

At $2$ and $5$, the same symbol takes both signs. The rational
reflection $x\mapsto-x$ preserves the equations and the
underlying abscissa polynomial. By the second norm identity
it changes the local symbol by $(70,-11/35)_v=-1$ at each
of these places. The generic local divisors from the Selmer
calculation can be used away from the zero sets of the
functions. Hence the direct product of these two tangent
functions does not furnish a constant adelic obstruction.
The norm identities and numerical inputs to the local symbols
are in Lean. [Finite exploration](../evidence/logs/EdgeJ01SecondDescentHilbert.log)

## Remaining pairing and scope

Let $\epsilon$ and $\eta$ be the rows $(70,70)$ and $(21,21)$.
The relevant Cassels–Tate pairing is alternating because the
curve has a rational Weierstrass point. It kills the three
known Mordell–Weil classes. A nonzero
$\langle\epsilon,\eta\rangle_{\rm CT}$ would make it
nondegenerate on the residual two-dimensional quotient and
prove rank one. The anchor above supplies the rational
Kummer point for $\eta$ required in the Fisher–Yan formula.
The evaluation of the twisted addition form $\Phi_{\epsilon,\eta}$
at this anchor and suitable local lifts on the $\epsilon$ cover
gives Hilbert-symbol sum $1$ in $\mathbb F_2$.
[Exact evaluation](EdgeJ01FisherYan.md) ·
[Fisher–Yan, Theorems 3.5, 3.9 and 3.20](https://arxiv.org/abs/2306.06011)

Rank one would feed directly into the previously certified
transport and Cantor calculation at $43$, which give the
conditional collision conclusion for the full edge.
[Conditional edge bridge](EdgeOtherJacobians.md#the-conditional-disk-step-on-01)

The kernel checks the squareclass arithmetic, the equations
of the covers, the anchor and its twist, and the inputs to
the tangent symbols. The Kummer interpretation, the
Cassels–Tate exact-sequence argument and the use of local
Hilbert symbols are classical.

[Cover audit](../evidence/logs/EdgeJ01SecondDescent.lean.log) ·
[Class audit](../evidence/logs/EdgeJ01SecondDescentClasses.lean.log) ·
[Anchor audit](../evidence/logs/EdgeJ01SecondDescentAnchor.lean.log)
