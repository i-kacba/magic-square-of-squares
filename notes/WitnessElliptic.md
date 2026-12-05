# Elliptic point lifting through a horizontal secant

## Bremner's map

Bremner I, pp. 290–291, uses `E_c: y²=x(x²−c²)` with `c != 0`. The progression uses the abscissae of the doubled points `2P_i`. For an affine parent `P=(x,y)` with `y != 0`, the three roots are

```text
R₀ = (x²+c²)/(2y)
R₊ = (x²+2cx−c²)/(2y)
R₋ = (x²−2cx−c²)/(2y)
```

Their squares are `X(P)=x(2P)`, `X(P)+c`, and `X(P)−c`. Both shifted roots are nonzero. A zero shifted numerator would make `((x±c)/c)²=2`. For `L=X(P₀), M=X(P₁), H=X(P₂)`, the lifted value grid is

```text
L       H+c     M−c
H−c     M       L+c
M+c     L−c     H
```

Six row and column sums and the principal diagonal equal `L+M+H`. The remaining diagonal is `3M`, so its equality is exactly `L+H=2M`. With `L=M−b` and `H=M+b`, collisions occur exactly when `b=0`, `c=0`, `b=±c`, `b=±2c`, or `2b=±c`. These identities and conditions are checked in Lean. In the converse direction Bremner uses the classical split two-descent characterization of membership in `2E_c(Q)`. [Bremner I, equations (2)–(4)](http://www.multimagie.com/Bremner1.pdf#page=2) · [Lean](../lean/MagicSquareResearch/WitnessElliptic.lean)

## Dynamic construction and exact exclusion

The immediate secant choice `P,Q,P+Q` gives the doubled triple `2P,2Q,2(P+Q)`. Negating the last point makes the three collinear without changing their abscissae. The sum of the abscissae is the square of the line slope, by the cubic's second coefficient. An arithmetic progression would make that sum three times its middle abscissa, which is a nonzero square. This would make 3 a rational square. A tangent counted with multiplicity repeats an abscissa. [Lean](../lean/MagicSquareResearch/WitnessEllipticLift.lean) · [Related MagicNumbers classification](https://labs.ofertiber.com/magic-square/research.html?doc=research%2Fthree-prime-20260909%2Fgroup-law%2FPROOF.md)

The next modification in this experiment uses the tangent at the secant sum: parents `P,Q,2(P+Q)`, so the tested abscissae are those of `2P,2Q,4(P+Q)`. Use a single rational parameter t, with

```text
h = t²+t+1
u = (t²−1)/h
v = −t(t+2)/h
w = (2t+1)/h
c = u³−u = v³−v = w³−w
P = (cu,c²), Q = (cv,c²), P+Q = (cw,−c²)
```

The horizontal line is genuinely a secant whenever `c != 0`: the two parent abscissae are distinct because equality would make `(2t+1)²=3`. The tangent stays on the same curve. Singular specializations have `c=0`. Bremner's §2 already combines independent points on dynamic twists. The calculation here uses the specific equal-ordinate conic and the indicated extra tangent; no literature priority is asserted. [Bremner I, pp. 292–295](http://www.multimagie.com/Bremner1.pdf#page=4) · [Lean](../lean/MagicSquareResearch/WitnessEllipticParam.lean)

Write `t=n/d` in lowest terms, `H=n²+nd+d²`, `U=n²−d²`, `V=−n(n+2d)`, `W=d(2n+d)`. Put

```text
A=(U²+H²)², B=(V²+H²)², E=(W²+H²)²
K=4HU(U²−H²), L=4H⁴
F=4E(E²−K²), G=(E²+K²)²
```

The three doubled abscissae are `A/L`, `B/L`, and `G/(LF)`. Thus multiply by `LF` and select any of the three middle placements from `(AF,BF,G)`. The three progression residuals are homogeneous of degree 32. For each of them, the only zero modulo 7 is `(n,d)=(0,0)`, which cannot occur for a reduced rational parameter. Lean checks the residue calculation and transfers it back to every rational parameter with defined denominators. The independent SymPy calculation found no rational root of any of the three degree-32 numerators. Neither calculation scans a center range. [Lean](../lean/MagicSquareResearch/WitnessEllipticLift.lean) · [Script](../evidence/witness/elliptic_lift.py) · [Run](../evidence/witness/elliptic-lift.log)

## Real lifting test at t=2

At `t=2`, square scaling changes `c=-120/343` to `-210`, which gives the same curve as `E_210`. The parents are `P=(-90,1800)` and `Q=(240,1800)`. The secant sum is `(-150,-1800)`; its double is `(1369/4,39997/8)`. The two seeds are independent modulo torsion by the usual two-descent squareclass homomorphisms `x`, `x-c`, and `x+c`. Every nonzero torsion class has a 7 in at least one component and neither seed does. Then the 2- and 3-valuations of the first component distinguish their two parity classes. The Lean certificate checks all twelve products of a nonzero seed parity with a torsion class. The group-theoretic implication uses the standard two-descent homomorphism and Bremner's torsion description. [Bremner I, p. 291](http://www.multimagie.com/Bremner1.pdf#page=3) · [Lean](../lean/MagicSquareResearch/WitnessEllipticLift.lean)

The direct secant recovers the Sallows entries after simultaneously exchanging the last two rows and columns. Using the doubled secant instead, clearing the root denominators and dividing the common gcd gives the following nine roots:

```text
2319826   5079619   1131359
3879709   2579761   3279754
3468481     79994   4519661
```

They are positive and distinct. Their squares have seven equal line sums of `32464095042318`; the other diagonal sums to `19965500451363`. Lean checks the root scaling, the curve equations and every reported line sum. This is a constructive check of the point lift. [Lean](../lean/MagicSquareResearch/WitnessEllipticLift.lean) · [Axiom audit](../evidence/logs/WitnessEllipticLift.log)
