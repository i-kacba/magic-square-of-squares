# The reciprocal quotient at the corner 5544/7225

The target `MagicSquareCommonAbscissa.RankInput` asserts that every
rational point of the short integral model in `CommonAbscissa.lean`
has ordinate zero. The change `x = x_input + 20085402875153` gives
```text
E:  y² = x(x−2175183219209)(x−58081025406250) = x³ + a x² + b x
a = −60256208625459
b = 126336871818126592028656250
E': y² = x³ + a' x² + b' x
a' = −2a = 120512417250918
b' = a²−4b = 3125463190642333222028335681
```
The second equation is the quotient of the first by `(0,0)`.

## Local 2-isogeny certificate

The $x$-squareclass $d$ of a point with nonzero abscissa divides $b$
and has a primitive integral quartic
`n²=d r⁴+a r²s²+(b/d)s⁴`. The point `(0,0)` gives the class
`[b]`, and the point at infinity gives 1. On $E$, positivity of
the abscissa gives $d>0$. On $E'$ both signs are allowed.
The squarefree supports are
`{2,5,7,11,13,17,41,769}` and `{7,11,61,73,113}` respectively.
The same support bound applies to everywhere locally soluble
quartics. If a prime divides the squarefree representative but
fails to divide the constant coefficient $b$, normalize the two
variables to have minimum valuation zero. When $s$ is a unit the
quartic has valuation $-1$. When $s$ is a nonunit and $r$ a unit,
it has valuation 1. Both are impossible for a square. The same
argument applies on the dual model.

At a prime power, at least one of the two primitive variables is a
unit. Test the charts `s=1` and `r=1` by evaluating the quartic and
looking up its residue in the list of squares. The normalized ordinate
is integral because its square is integral. The moduli
`4,343,73,113` give exactly these 16 surviving candidates for $E$.
```text
1  2  77  85  154  170  6545  9997
13090  19994  769769  849745  1539538  1699490  65430365  130860730
```
The moduli `32,5,343,121,169,41` leave only 1 for $E'$.
The rational 2-torsion gives `T={1,154,19994,769769}` on $E$.
The 16 classes form the four cosets $T,2T,85T,170T$.

The exact sequence of the 2-isogeny with kernel `(0,0)` sends the
full 2-Selmer group of $E$ to the $x$-squareclass group on $E$.
On rational 2-torsion the map onto the dual kernel is surjective, over
the rationals and over every completion. A class in the kernel of the
Selmer projection therefore lifts uniquely in cohomology. The exact
sequence on the local Kummer images gives the dual quartic conditions
on this lift. The dual list of size one proves injectivity and bounds
the dimension of the full 2-Selmer group by four.
[Silverman, *The Arithmetic of Elliptic Curves*, X.4](https://doi.org/10.1007/978-0-387-09494-6)

## Selmer generators

Use the full Kummer triples
`A=(85,−671,−57035)` and `B=(9997,44516641,4453)`. The first
coordinates represent $85T$ and $2T$, respectively.
Let $e_i$ be the three roots of $E$ in order. With $(i,j,k)$ cycling
over $(1,2,3),(2,3,1),(3,1,2)$, the equations of a triple $d$ are
```text
H_i = (e_j−e_k)t²+d_j z_j²−d_k z_k² = 0.
```
Each triple has square product. The formulas `coverA`, `formsA`,
`coverB`, and `formsB` give integer polynomials $F(X),f_i(X)$
satisfying all three equations at $t²=F(X)$, $z_i=f_i(X)$.
Both covers have real points since `coverA 0` and `coverB 2` are positive.

All primes dividing $2bb'$ or any triple component occur in
`S={2,5,7,11,13,17,41,61,73,113,769}`.
At each $p$ in $S$, the tables `localA` and `localB` give
$X,t_0,M$ with $M>v_p(2t_0)$ and
`t₀²−F(X) ≡ 0 mod p^(M+vₚ(2t₀))`. Hensel's lemma gives
a nonzero root $t$ congruent to $t_0$ modulo $p^M$.

Outside $S$, the two diagonal quadrics have smooth genus-one
intersection. The four coefficient columns of the pencil are pairwise
nonproportional because the three roots are distinct. A singular point
would have at most one nonzero coordinate, which is impossible on
the intersection. Over the algebraic closure, the three functions
$x-e_i$ have independent squareclasses by their orders at distinct
roots, so the cover is geometrically integral. The Hasse bound gives
a point over the residue field and smooth lifting gives a local point.
Thus $A,B$ are Selmer classes, independent modulo the image of the
2-torsion.

## Cassels pairing and the rank

On the conics of $A$, use the rational points
`(3,−1672739,204304)`, `(14,−281775,−8980675)`, and
`(−18,536239,−1006919)` in coordinates `(t,z_j,z_k)`.
For diagonal coefficients $c_0,c_j,c_k$ at a point $P_i$, the
tangent form is the dot product of $(c_0 P_{i0},c_j P_{ij},c_k P_{ik})$
with $(t,z_j,z_k)$. Cassels's formula for the pairing of $A$ and $B$
is the product of the Hilbert symbols `(L_i(P_p),B_i)_p` over $i$
and all places $p$, with $P_p$ a local point of the cover of $A$.
The pairing is alternating and the rational Kummer image lies in its
radical. [Cassels, *Second descents for elliptic curves*, pp. 101–127](https://doi.org/10.1515/crll.1998.001)

At the primes in $S$, each tangent value has valuation at most $M-3$
at $t_0$. Evaluation at the true root, congruent to $t_0$ modulo
$p^M$, preserves the valuation and the unit part modulo $p$ at odd
primes and modulo 8 at 2. The ordinary Hilbert-symbol formulas give
the local products in the order of $S$.
```text
−1 −1 +1 +1 +1 +1 +1 +1 +1 +1 −1
```
Their product is `−1`. The real factor is 1 since every component of
$B$ is positive.

At an odd prime outside $S$, each conic has unit coefficients and its
chosen point is primitive. Complete that isotropic vector to a unimodular
hyperbolic plane and an orthogonal unit vector over the local integers.
The conic is then `λUV+μW²=0` with unit coefficients and its tangent
is a unit times $V$. If $V$ is nonunit at a primitive point, $W$ is
nonunit and $U$ is a unit, so $V$ has even valuation. A primitive
local point on the intersection projects to a primitive point on each
conic since all coefficients are units. One can choose the local point
outside the finite set where a tangent vanishes. The components of $B$
are units, so all these Hilbert symbols are 1.

The nonzero alternating pairing has rank at least two on a space of
dimension at most four. The rational Kummer image has dimension two
plus the Mordell–Weil rank, since there is full rational 2-torsion.
Thus the rank is zero. Good reduction at 3 and 23 gives group orders
4 and 28. Prime-to-residue-characteristic torsion injects under
reduction, so the rational torsion has order four and is exactly the
rational 2-torsion. Consequently all rational affine points have
ordinate zero, which proves `RankInput` classically.
[Silverman, VII.3, Proposition 3.1(b)](https://doi.org/10.1007/978-0-387-09494-6)

## Lean verification

`MagicSquareCorner5544.original_classes` and `isogenous_classes`
certify the local lists. `shifted_model` and `rational_shifted_class`
connect them to rational points on the input model. The companion module
checks the cover identities, conic points, Hensel arithmetic, Hilbert
formula evaluations, class decomposition, and good-reduction counts.
The argument above uses the classical Cassels pairing theorem. A second proof in the kernel applies the rational Hilbert product formula directly to all primitive points on the three covers. It supplies the unconditional theorem `MagicSquareRank5544.rankInput5544`. [Three-cover descent](Rank5544Bridge.md) · [Final audit](../evidence/logs/Rank5544BridgeConclusion.log)

[Local proof](../lean/MagicSquareResearch/Corner5544.lean) · [Pairing arithmetic](../lean/MagicSquareResearch/Corner5544Pairing.lean) · [Local audit](../evidence/logs/Corner5544.log) · [Pairing audit](../evidence/logs/Corner5544Pairing.lean.log)
