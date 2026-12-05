# The Fisher–Yan pairing on the 01 quotient

The Cassels–Tate entry between the residual classes represented by
$(70,70)$ and $(21,21)$ is **$1$ in $\mathbb F_2$**. Only the place
$17$ contributes in the normalization below. It follows that
$\operatorname{rk}J_{01}(\mathbb Q)=1$ and the exact $24/25$ edge
cover has only collision lifts.

## The pencil convention

Starting with $Y^2=f_{01}(X)=3X(21-20X^2)(80-77X^2)$, put
$x=1/(X-1)$ and $y=x^3Y$. Then the sextic of the transformed
curve is
$$
f(x)=3x(x+1)(x^2-40x-20)(3x^2-154x-77), \qquad f_6=9.
$$
Order the root embeddings as
$$
0,\ -1,\ 20+2\sqrt{105},\ 20-2\sqrt{105},\
(77+4\sqrt{385})/3,\ (77-4\sqrt{385})/3.
$$
Use the product algebra $L=\mathbb Q\times\mathbb Q\times
\mathbb Q(\sqrt{105})\times\mathbb Q(\sqrt{385})$ in that order.
The new first coordinate belongs to the old point at infinity.
The transported representatives $(\xi,m)$ are

| Class | $\xi$ in the product basis | $m$ |
| --- | --- | ---: |
| $\epsilon$ | $(1,70,(35+\sqrt{105})/2,22)$ | $3080$ |
| $\eta$ | $(1,21,(483-47\sqrt{105})/2,1)$ | $84$ |
| $\rho=\epsilon+\eta$ | $(1,30,(15+\sqrt{105})/2,22)$ | $-660$ |

The negative orientation on $\rho$ is deliberate. The relation
$\xi_\epsilon\xi_\eta=\xi_\rho\nu_0^2$ uses
$\nu_0=(1,7,(49-5\sqrt{105})/2,1)$, with norm $-392$.
Thus $m_\epsilon m_\eta=m_\rho N(\nu_0)$.

To specify the models in §2.4, write $E$ for the matrix evaluating
the power basis at the ordered roots and $D$ for multiplication
by $\theta^2$ on the finite-old-root blocks and by $1$ at the
old infinity. The raw Gram matrix in these coordinates is that
of
$$
(u,v)\longmapsto
\operatorname{Tr}_{L/\mathbb Q}\!\left(\frac{9\xi}{f'(\theta)}
     (Du)(Dv)\right).
$$
For instance, on the two quadratic blocks it is
$(-20/119)\begin{pmatrix}a&105b\\105b&105a\end{pmatrix}$
and $(231d/1360)\operatorname{diag}(1,385)$ for
$\xi=(1,c,a+b\sqrt{105},d)$. The rational blocks are $3/1540$
and $-c/560$. These weights follow from
$f'_{\mathrm{new}}(x)=-x^4 f'_{01}(X)$ at each nonzero root.
The determinant of $E$ is $-1993868800/81$ and that of $D$ is
$2371600/9$. The three explicit basis matrices satisfy
$$
M^T G_{\mathrm{raw}} M=G,\qquad
H=M^T G_{\mathrm{raw}}\Theta M,\qquad
\det(E^{-1}DM)=1/m,
$$
where $G_{ij}=1$ for $i+j=5$ in zero-based indices and $0$
otherwise. Here $\Theta$ is multiplication by $\theta$. In
particular $\det(xG-H)=-f(x)/9$. This gives the correct signed
Jacobian determinant for the specialized Selmer element.
[Oriented matrices and identities](../lean/MagicSquareResearch/EdgeJ01FisherYan.lean)

## The point and the function

For $\eta$ the old square-root coordinates give the new
product-coordinate vector
$$
(8393,-1925,68607/160,231/32,3715,-206).
$$
Here the sign at the first rational coordinate chooses the
product of ordinates for the $-3$ lift. Reversing just that
sign selects the alternative quadratic lift rather than the
one used in the pairing. In standard pencil coordinates,
applying the common-kernel map of Remark 2.2 gives the point
$$
P_\eta=(-3982079384165147265000:-7823485:-13337555:40421428047).
$$
For $B_\eta=\Lambda(P_\eta)H_\eta\Lambda(P_\eta)^T$, the
principal minor on indices $0,1$ is
$27(8839589794155064945/16)^2$. In the convention that this
minor equals $-9$ times a square on the double cover, the
required field is exactly $\mathbb Q(\sqrt{-3})$.
[Pencil anchor](../lean/MagicSquareResearch/EdgeJ01FisherYan.lean) ·
[Original anchor](../lean/MagicSquareResearch/EdgeJ01SecondDescentAnchor.lean)

Use $z=(1,0,0,0)$ for the last argument of $\Phi$. The rational
function used for evaluation is $g=\gamma/x_1^2$. The
coefficients of the primitive quadratic $\gamma$, in order,
are

| Monomial | Coefficient |
| --- | ---: |
| $x_1^2$ | -210479547059 |
| $x_2^2$ | 242152934314022043683232153600 |
| $x_3^2$ | -719418993518686920560640 |
| $x_4^2$ | -4118437365033926398464000 |
| $x_1x_2$ | -163456024468396154880 |
| $x_1x_3$ | 15092925579091217088 |
| $x_1x_4$ | 3344553544074980160 |
| $x_2x_3$ | -8076369625564706137441566720 |
| $x_2x_4$ | -904252420273785558132326400 |
| $x_3x_4$ | -25352841491975764457349120 |

The exact numerator replay constructs the $F_i$ of §2.6 from
the matrices, forms the ten partition quartics in (56) and
checks the full polynomial identity $P_i=\alpha_iQ_i^2$ for
each of the three models. It specializes (59) at
$u=(1,5,11,19,29,41)$ in standard pencil coordinates and
checks $-9w_i=\alpha_i\chi_i^2$ for each partition. In this
substitution the specialized norm root is
$m_iN(DM_i u)$, with the sign above.

If $v_i=DM_i u$, the square change in (60) is
$\nu=\xi_\rho\nu_0v_\epsilon v_\eta v_\rho$ with $r=1$.
For each partition the oriented formula (61) gives $\mu_0$,
and the script verifies $\mu_0^2=w_\epsilon w_\eta w_\rho$.
The coefficient actually used in Theorem 3.20 is
$$
\mu=\mu_0\chi_\rho/(w_\rho\chi_\epsilon\chi_\eta),
\qquad \alpha_\epsilon\alpha_\eta/\alpha_\rho=-9\mu^2.
$$
This computes the relative signs before taking the trace.
The dual form is evaluated with the inverse symmetric
matrix as in Lemma 3.12. The trace is taken by summing
over the ten partitions inside the biquadratic splitting
field and every resulting coefficient is rational.
The result is $(141837884404125/518144)\gamma$.
Omitting this one global scalar leaves the Hilbert sum
unchanged by reciprocity.
[Exact numerator replay](../evidence/EdgeJ01FisherYanGamma.py) ·
[Fisher–Yan, §§2.4, 2.6, 3.2 and 3.6](https://arxiv.org/abs/2306.06011)

## Local symbols

The discriminant of the sextic is
$2^{22}3^{13}5^6 7^6 11^3 17^4$. The denominators of
$H_\epsilon$ are supported at the same finite primes.
The numerator is primitive as an integral quadratic.
Theorem 4.4 therefore gives zero outside
$\{2,3,5,7,11,17,\infty\}$.

At each tabulated finite place the certificate gives an
integral starting vector for the three equations on the
$(70,70)$ cover. Write $N$ for the common lower bound on
the valuations of the residuals and $d$ for the valuation
of a specified $3\times3$ Jacobian minor. Holding the other
three coordinates fixed, $N>2d$ gives a Hensel lift
congruent modulo $p^{N-d}$. The formula
$X=\operatorname{row}(Z\,W^*)$ uses a nonzero row.
The certificate checks the precision after applying this
quadratic map, forming the indicated principal minor
$t$ and evaluating $\gamma$. In particular $-t/9$ stays
a nonzero local square. This certifies a lift to
$\mathcal J_\epsilon(\mathbb Q_p)$ rather than just a point
on its Kummer quotient. One nonzero projective coordinate
can be used as the squared denominator. Equivalently a
nearby point can avoid the hyperplane $x_1=0$ without
changing the symbol.

| $p$ | $d$ | $N$ | $v_p(t)$, unit residue | $v_p(\gamma)$, unit residue | $(-3,g)_p$ |
| --- | ---: | ---: | --- | --- | ---: |
| 2 | 4 | 184 | $(-28,7)$ | $(4,1)$ | 0 |
| 3 | 0 | 19 | $(-2,2)$ | $(3,1)$ | 0 |
| 5 | 2 | 20 | $(2,1)$ | $(0,4)$ | 0 |
| 7 | — | — | — | — | 0 |
| 11 | 4 | 58 | $(-8,7)$ | $(4,1)$ | 0 |
| 17 | 0 | 13 | $(-2,15)$ | $(-1,6)$ | 1 |

The unit residue is modulo $8$ at $2$ and modulo $p$
otherwise. At $7$, $-3$ is locally square since
$2^2\equiv-3\bmod7$. At $3$ the symbol is the character
of the gamma unit. In the other four finite rows the
quadratic extension by $\sqrt{-3}$ is unramified and the
symbol is valuation parity.

For the real place use the Kummer coordinates above
$2[(4620,3\cdot4620^2)-\infty]$. The monic abscissa
polynomial is $(Z-4620)^2$. Choose the square roots of
its evaluations divided by the positive components of
$\xi_\epsilon$ with the signs in the interval replay,
and take $H=4620$. Exact rational interval arithmetic
gives a negative principal minor and
$$
9840438586473331860940\le\gamma\le9840438586473331860941.
$$
Thus the point lifts over $\mathbb R$ and the real
symbol is zero. The local replay uses the recorded
integer vectors with no point search.
[Local replay](../evidence/EdgeJ01FisherYanLocalReplay.py) ·
[Local inputs](../evidence/logs/EdgeJ01FisherYanLocal.log) ·
[Finite-place arithmetic](../lean/MagicSquareResearch/EdgeJ01FisherYanLocal.lean)

## Rank and the full edge

The Hilbert-symbol sum is $1$. The pairing is
alternating since the curve has a rational Weierstrass
point. On the two-dimensional quotient of the
2-Selmer group by the three known Mordell–Weil classes,
the pairing now has rank two. Since $\dim\operatorname{Sel}_2=5$
and $J_{01}(\mathbb Q)[2]$ has dimension two, the
Mordell–Weil rank is at most one. The collision divisor
has infinite order, so the rank is one. The argument
is unconditional.

The existing full-edge transport puts every admissible
point on model 01 in the two residue disks of
$(1,\pm3)$ at $43$. The kernel-certified Cantor
calculation gives $(36,14)$ for the log of the
collision divisor after dividing by $43$ in the
translated chart. The annihilator $(14,-36)$ has
unit value in both disks. In rank one the integral
therefore vanishes only at the two disk centers,
since its unit linear term dominates all higher
terms in $X-1$. The existing disk implication
then gives $v^2=576$ for every full edge lift.
[Disk proof](EdgeOtherJacobians.md#the-conditional-disk-step-on-01) ·
[Kernel implication](../lean/MagicSquareResearch/EdgeJ01FisherYanLocal.lean)

The Lean kernel checks the transformation identities,
oriented pencils, Kummer-coordinate anchor, primitive
numerator and discriminant arithmetic, and finite
local certificates and their sum. The exact
covariant and trace replay and real interval replay
are separate computations. Fisher–Yan's formula,
multivariable Hensel, the Hilbert norm criterion,
the alternating pairing on Sha, and Chabauty's
analytic argument are used classically.

[Pencils audit](../evidence/logs/EdgeJ01FisherYan.lean.log) ·
[Function audit](../evidence/logs/EdgeJ01FisherYanFunction.lean.log) ·
[Local audit](../evidence/logs/EdgeJ01FisherYanLocal.lean.log) ·
[Replay result](../evidence/logs/EdgeJ01FisherYanLocalReplay.log)
