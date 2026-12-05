# Genus-two quotients of two-seed grid interpolations

The center is 1. Two noncentral fields are squares by interpolation,
and three further fields \(q_1(t),q_2(t),q_3(t)\) are squares at both
seeds \(t=0,1\). Set

\[
G(t)=\frac{q_1(t)q_2(t)q_3(t)}{q_1(0)q_2(0)q_3(0)}.
\]

The denominator is a positive rational square. A point on
\(Y^2=G(t)\) imposes one product square test. A grid lift requires
each of the three fields to be a square, followed by the tests on
the other three noncentral fields. The replay reconstructs the
48 conics selected in the previous interpolation census and checks
that each \(G\) has degree 6 and \(\gcd(G,G')=1\). Each smooth
projective quotient then has six simple branch points and genus two.
The six roots are disjoint between the quadratics, so the three
classes are independent even over \(\overline{\mathbb Q}(t)\).
The simultaneous square-root cover has degree eight, with four
points of index two over each of the six roots. Riemann–Hurwitz
gives genus five for that cover.
[Interpolation census](WitnessQuadraticInterpolation.md)

## Exact search range

Take four models from each of the pencil–pencil, pencil–tangent and
tangent–tangent seed pairings. Within a pairing, minimize the largest
bit length of an absolute numerator or positive denominator of a
reduced coefficient of \(G\). Break ties by the order of the
interpolation census. This limits coefficient growth in the
divisor arithmetic and covers all three source pairings.

Let \(I\) be the sum of the two geometric points above infinity.
For each sextic start with the point \((0,1)\) and both signs
above \(t=1\).

- For \(m=1,2,3\) and each sign, find a cubic \(h\) agreeing with the
  local square-root series through orders \(m-1\) and \(3-m\) at 0
  and 1. Divide \(G-h^2\) by \(t^m(t-1)^{4-m}\) and make the result
  monic. If the quotient \(u\) has degree two, the residual divisor
  after conjugation has coordinates \((u,-h\bmod u)\).
- Double each of these six divisors and take the sum and one
  difference for each unordered pair. For disjoint supports the
  Chinese remainder theorem interpolates their ordinates. For
  doubling \((u,v)\), require \(2v\) invertible modulo \(u\) and use
  \(h=v+u[((G-v^2)/u)(2v)^{-1}\bmod u]\). These steps divide
  \(G-h^2\) by the product of the two support polynomials and
  check \(u_{\rm out}\mid G-v_{\rm out}^2\).
- For each \(k=4,5\), use functions \(h-gY\) with
  \(\deg h\leq k\) and \(\deg g\leq k-3\). For each
  \(1\leq m\leq 2k-3\) and each sign, impose \(m\) contacts at 0
  and \(2k-2-m\) at 1. A small rational nullspace gives a unique
  function up to scale in every case checked. Dividing
  \(Gg^2-h^2\) by the endpoint factors leaves at most two finite
  parameters. At a common zero of \(h,g\), the replay checks
  \(G(t)\) directly.

For the cubic with two degree-two inputs \(D,E\), the divisor of
\(Y-h\) is \(D+E+R-3I\) when the remaining divisor \(R\) is finite
of degree two. Hyperelliptic conjugation sends \(R-I\) to its
negative, so the recorded class is \([D-I]+[E-I]\).
The higher contacts apply the same intersection method with pole
divisor bounded by \(kI\). A degree drop leaves a contribution
above infinity. In the chart \(s=1/t\), the coordinate \(s^3Y\)
has square equal to the leading coefficient of \(G\) at \(s=0\).
The interpolation extends with homogeneous center coordinate
\(S^2\), which is zero at \([1:0]\).
Thus even rational curve points there could give no positive grid.
At a rational branch point one of the \(q_i\) would vanish.

## Results

The twelve quotients gave 792 degree-two residuals, counting
operations with repetitions. This comprises 72 initial cubics,
72 doublings, 180 sums, 180 differences, 120 order-six contact
steps and 168 order-eight contact steps. There were no skipped
overlaps, nonunique contact functions, degree drops, rational
points at infinity or rational branch points. The exact quadratic
discriminant test rejected 720 residuals. The other 72 gave 120
finite parameter occurrences. These were the 24 seed parameters
across the twelve models and 96 repetitions. The three individual
tests and all nine fields were checked at each seed parameter.
Each has six square fields. No new grid occurred in this range.

The replay also checks the three individual field norms on every
degree-two residual, for 2,376 exact square tests. A square norm
means the product of the field's values at the two geometric
points is square. It can hold when neither point is rational.
Each rational parameter is checked by the three individual tests.
The norm condition comes from evaluating \(Gg^2-h^2=KEu\)
at the two roots of \(q_i\). Their product makes the left-hand
side a square. By resultant symmetry, passing from the norm of
\(Eu\) at the roots of \(q_i\) to the norms of \(q_i\) at the roots
of \(E\) and \(u\) changes the result by a square, since the total
degree is even. When the input norm is a nonzero square, the
residual norm is a square as well. If the residual splits over
\(\mathbb Q\) with both values nonzero, the two values have the
same square class for each \(q_i\).

The result is limited to the listed divisor operations on the twelve quotients.
[Replay script](../evidence/witness/genus_two_interpolation.py) · [Exact run](../evidence/witness/genus_two_interpolation.log)

Run the replay in the workshop with the shared slot.

```sh
python3 -B witness/genus_two_interpolation.py
lake build +MagicSquareResearch.WitnessGenusTwoInterpolation
```

## Kernel control

The tangent–tangent control interpolates the positive roots of
\(1-b\) and \(1+a-b\). The endpoint pairs of roots are

\[
\begin{aligned}
 (U(0),V(0)) &= (1353688916441/2755509200245,\ 547347220817/810443882425),\\
 (U(1),V(1)) &= (12190795012381/12243269761045,\ 5069862850097/3600961694425).
\end{aligned}
\]

The three fields used in the sextic are \(2U^2-V^2,\ 1+U^2-V^2,\
2-V^2\). Use one contact at \((0,1)\) and three at the negative
point above \(t=1\). The exact cubic satisfies

\[
G(t)-h(t)^2=K\,t(t-1)^3(t^2+B t+C).
\]

The run log gives the coefficients. The discriminant of the monic
quadratic reduces to 3 modulo 17, a nonsquare. Lean checks the
field identities, both endpoint square tests for all three fields,
the factorization, \(K\ne 0\), and the rational nonsquare
discriminant directly. It proves that the cubic meets the curve
at a rational abscissa only for \(t=0\) or \(t=1\).
[Lean certificate](../lean/MagicSquareResearch/WitnessGenusTwoInterpolation.lean) · [Axiom audit](../evidence/witness/genus_two_interpolation_lean.log)
