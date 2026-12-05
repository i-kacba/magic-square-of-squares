# The exceptional-row 4:-3:-1:2 profile

The strict depth-two row is at canonical position 0. The binary rows
have types (1,1,1,0), (1,1,-1,-1), and (0,1,-1,1), up to row sign.
The corresponding Gaussian blocks A, B and C use the generators
raised to their actual depths. Their norms a, b and c are pairwise
coprime and each is coprime to p, the norm of the exceptional prime P.
The original center root is e = p²abc. The aggregation retains the
physical column permutation and the conjugation of each original word.

## Pair quotients and the dense-block criterion

The phase kernel has dimension one. Each nonzero torsion normal has four
distinct coefficient magnitudes. Two disjoint pair quotients raised to
powers would give repeated magnitudes, even if one of the powers is
two or some columns are conjugated. The canonical normal supplies the
identity u₂/u₁ = (u₀²u₃/u₁²)² in the phase group modulo torsion.
Its right hand side uses a composite quotient. The disjoint-pair
argument for four squares in arithmetic progression is unavailable.

Absorbing the exceptional row into (P²A, (star P)B, PC) multiplies
each word by p². The inflated norms share p, whereas the dense-block
exclusion requires pairwise coprime norms.

## Recovery from both grid equations

Conjugate canonical columns 2 and 3 to expose the common factor B²
in the four words. Square the residual words, transport them to the
physical order, and include the actual offset signs to obtain v. The
two equations make B⁴U and B⁴V real, where

- U = v[2] − v[0] − v[1]
- V = v[3] − v[0] + v[1]

Then U·star V = star U·V. The equal positive norms and the
parallelogram identity ensure that at least one error is nonzero.
Either nonzero error is an integer multiple of (star B)⁴, and
b⁴ ≤ 9(p²ac)⁴. This recovers the primitive fourth power of the
middle block from an error up to sign.

## Signed exclusions at arbitrary height

For q = (P/star P)², x = (A/star A)² and z = (C/star C)², the
normalized squared residuals in canonical order are
(qx, q²xz, z/(q²x), 1/(q²z)). The elimination replay covers all
48 choices after normalizing the order within each pair and the
overall sign. Swapping the corners negates the difference edge,
while swapping the edges negates the second corner. Global
negation fixes the first sign to plus.

The theorem `signed_grid_case_excluded` excludes the following
twelve configurations using both signed grid equations. The signs
apply after the conjugations of columns 2 and 3.

| Ordered corners | Ordered edges | Excluded signs in physical order |
|---|---|---|
| 0, 3 | 1, 2 | (+,−,−,+), (+,−,+,−), (+,+,−,+), (+,+,+,−) |
| 1, 3 | 0, 2 | (+,−,−,−), (+,−,+,−), (+,+,−,−), (+,+,+,−) |
| 2, 3 | 0, 1 | (+,−,−,−), (+,−,+,−), (+,+,−,−), (+,+,+,−) |

The eliminated equation factors in the Gaussian ring. The
binomial factors can only vanish if a nonunit divides a coprime
factor. The remaining factor has a unique highest power in x,
with monomial coefficient. At a prime of star A the leading
term is a unit and the other terms vanish.

The replay finds a factorization in 20 of the 48 configurations.
It reports an irreducible cleared polynomial over the rationals
in the other 28. The signed exclusions leave 36 configurations
open to this argument.

## Conditional bound on the center

When canonical position 0 is a physical corner and position 2 is
an edge, the relevant extreme pair in each of two deleted triples
has unit coefficients. Reducing the two cuts at the first and last
block gives a² < pc and c < p²a. Hence a < p³ and c < p⁵.
Middle-block recovery gives e < 2p²⁰ for corner pairs {0,1}
and {0,3}. The bound is for fixed p.

## Common divisors and unbounded numerical parameters

For any retained triple and conjugation choices, the largest
primitive common divisor uses the minimum oriented exponent of
each block across that triple. The exponent replay enumerates
all 15 resulting vectors and includes the two-term comparisons
when a block drops out of a projection term. Each corner pair
admits a strictly feasible positive growth direction for these
norm inequalities, including the middle-block norm bound.

To realize arbitrarily large pairwise coprime norms for these
numerical tests, fix three split primes for the binary blocks.
Let p range over larger split primes and round down each binary
norm to the relevant power of its fixed prime. The errors in
logarithms stay bounded and the strict inequalities have margins
growing with log p. This construction addresses the norm
inequalities. The exact Gaussian divisibilities and simultaneous
grid equations are still required.

The unconditional physical exclusion
`no_rank_three_binary_rank_three` remains open.

