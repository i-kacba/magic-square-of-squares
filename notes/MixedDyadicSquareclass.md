# Dyadic squareclass comparison in the two factor fields

For every exact labeled factorization $D=FG$ from `MixedDyadicDivisors`, the four global generators $-1,\theta,\eta,\pi_1\pi_2$ match exactly eight products of the four local rows. Bits are numbered from zero in the displayed order. The local generators are $T$, the point above $-124$, the Weierstrass pair of $F$, and the quadratic divisor with $u=X^2-30X-23$.

| Global mask | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| Unique local mask | 0 | 2 | 3 | 1 | 11 | 9 | 8 | 10 |

Global masks 8 through 15 have no match. The trivial global product matches only the empty local product, so the four local rows generate a subgroup of order 16 in the product of squareclass groups. [Equality of the original rows](../lean/MagicSquareResearch/MixedDyadicSquareclassRows.lean) · [Component comparison](../lean/MagicSquareResearch/MixedDyadicSquareclass.lean)

## Computation in the actual fields

The maps from the global quartic send `MixedQuarticOrder.theta` to the distinguished root of the exact polynomial $F$ or $G$. They evaluate the named integral elements using the proved formulas for `eta`, `piOne` and `piTwo`. Each local quotient has an explicit isomorphism with a quadratic algebra over $\mathbb Q_2$, in coordinates $z=x+k j$, $j^2=m$. The basis changes when the labeled coefficients change. Their residues suffice uniformly.

| Quotient | Width $k$ | $x\bmod 2^{15}$ represented by | $m\bmod 256$ represented by |
|---|---:|---:|---:|
| By $F$ | 4 | −96571 | 582812382 |
| By $G$ | 16 | −427709 | 714586775 |

The two bases have $m=6,7\pmod 8$, respectively. The coordinate order is $\mathbb Z_2[j]$. Every square root of an integral pair has integral coordinates. Indeed, the norm form $r^2-ms^2$ can be divisible by 4 on integral pairs only when both coordinates are even. Clearing denominators and applying this observation repeatedly proves the assertion. A unit that is square modulo 8 lifts to a square. The proof lifts the coefficients of a root of $1+8(a+bj)$ by scalar dyadic Hensel and then applies this to the quotient by an approximate square. These two statements establish the finite test used for each product. [Bases and field maps](../lean/MagicSquareResearch/MixedDyadicSquareclassFields.lean) · [Integrality](../lean/MagicSquareResearch/MixedDyadicSquareclassIntegral.lean) · [Unit lifting](../lean/MagicSquareResearch/MixedDyadicSquareclassHensel.lean)

The Weierstrass row is divided by $2^2$ in each field. The fourth local row is divided by $2^2$ in the $F$ field and multiplied by $((1+j)/4)^2$ in the $G$ field. Each square multiplier is nonzero. After these changes the following are the coefficients of $1,j$ modulo 8.

| Evaluation | In $F$ | In $G$ |
|---|---|---|
| $T$ | (3,4) | (5,0) |
| Point above −124 | (7,4) | (1,0) |
| Weierstrass pair | (3,0) | (1,0) |
| Quadratic divisor $u$ | (3,4) | (4,3) |
| −1 | (7,0) | (7,0) |
| $\theta$ | (5,4) | (3,0) |
| $\eta$ | (7,4) | (0,5) |
| $\pi_1\pi_2$ | (4,1) | (5,7) |

The certificate clears the common denominator 64 and works modulo 512 to prove these residues of the exact elements. For a normalized product with global mask below 8 its norm is odd. For a mask at least 8 its norm is 2 modulo 4 in each field, so it cannot be square. For the units, the kernel checks membership in the four square residues in each finite ring, for every global and local mask. This proves equality of the actual squareclasses of `Factors.localRows` and the evaluated global products. [Denominator clearing](../lean/MagicSquareResearch/MixedDyadicSquareclassResidues.lean) · [Actual evaluations and square multipliers](../lean/MagicSquareResearch/MixedDyadicSquareclassEvaluation.lean) · [Finite test](../lean/MagicSquareResearch/MixedDyadicSquareclassFinite.lean)

This comparison supplies the dyadic intersection before the real-place test. It uses no PARI characters or discrete logarithms. To turn the generated subgroup into the full local Kummer image one still needs the abstract function-evaluation descent for the Jacobian and its local quotient order.
