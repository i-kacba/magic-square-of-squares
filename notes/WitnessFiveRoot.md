
# Möbius transforms of five roots with free magic edges

This experiment targets MagicSquares.exists_magic_square_squares
using only five signed roots of an input. The image of one root
is the centre and the other four images supply the two corner
pairs. The four edges come from the magic-line equations and
may be squares outside the transformed source. The workshop's
earlier Möbius experiment fixed the images of all nine cells.
[Workshop index](README.md) · [Nine-root experiment](WitnessMobius.md)

## Coverage and reduction

The two inputs are the nine positive square roots in Elliptic
and RankThree. For each input choose the centre in nine ways,
four of the other eight entries, one of three pairings, and the
sixteen independent signs of the corners. The common negation
of all five signed roots is absorbed by negating the Möbius
parameters and the outputs. The centre sign is therefore fixed
positive. Swapping the two pairs or the ends of either pair
is dihedral symmetry, so one ordering per pairing suffices.
[Elliptic input](WitnessElliptic.md) · [RankThree input](WitnessRankThree.md)

After a common nonzero root scaling, a non-affine rational
Möbius map is F(s)=u+1/(s−c). Set t to the centre input,
h=c−t, and a=s−t for each corner. Then

    h F(t) = hu−1 = w,
    h F(s) = w + a/(a−h).

The forbidden poles have h=0 or h equal to one of the four
corner offsets. Let gₐ=a/(a−h). For a pair (a,b), the
opposite-square condition is

    (w+gₐ)²+(w+gᵦ)²=2w²
    ⇔ 2w(gₐ+gᵦ)+gₐ²+gᵦ²=0.

A zero linear coefficient would force both g values zero
by positivity of sums of squares, impossible for the distinct
inputs. The common shift is determined by the first pair and
is nonzero. Squaring the roots after division by w therefore
normalizes the centre to 1. In the affine chart F(s)=s+u the
same equations hold with gₐ=a and w=t+u.

For each pair put s=a+b, p=ab. Clearing denominators gives
2wD+E=0 with

    E = 2p² − 2ps h + (s²−2p)h²
    D = 2p² − 3ps h + (s²+2p)h² − s h³.

Eliminate w by the cross product E₁D₂−E₂D₁. Its constant term
vanishes, so divide by h, the forbidden centre pole. The
remaining polynomial has degree at most four. The cross
product is nonzero. The quotient E₁/D₁ has actual poles at
both first-pair offsets, while E₂/D₂ can have at most one
pole there since those two offsets differ from both of the
second-pair offsets and its remaining denominator factor is
nonzero and linear or constant.

The search tests modular obstructions at the primes from 3
through 47 on the primitive polynomial, with the point at
infinity included in the homogeneous test. This is sound
because a reduced rational root gives a primitive integral
projective pair, nonzero modulo each prime. When this does
not exclude a polynomial, SymPy extracts all rational roots
over Q. The code checks each rational root against the
original equations and tests the affine case independently.

## Free edges

For centre M and top corners X,Y the two opposite corner
values are 2M−X, 2M−Y. The magic square on those values is

    X         3M−X−Y    Y
    M−X+Y     M         M+X−Y
    2M−Y      X+Y−M     2M−X

The four derived edges are tested individually for rational
squarehood. The code checks positivity, pairwise distinctness
and all eight sums and verifies a primitive integer matrix if
it reaches nine square values. Lean checks the edge formulas
in both directions.

## Exact range

All 60,480 configurations were checked in six slices of
10,080, three centre indices per slice in row-major order.

| Input | Configurations | Excluded by a projective modular test | Factored exactly over Q | Rational residual roots | Affine solutions |
| --- | ---: | ---: | ---: | ---: | ---: |
| Elliptic | 30,240 | 22,945 | 7,295 | 0 | 0 |
| RankThree | 30,240 | 27,628 | 2,612 | 0 | 0 |

All residual polynomials had degree four. No selected
configuration reached both diagonal conditions, so the two
source families produce no corner candidate and no full
witness. This exclusion has no bound on the rational pole
or shift and applies to exactly the two stated inputs.

[Search](../evidence/WitnessFiveRoot.py)
· [Elliptic 0–2](../evidence/WitnessFiveRootElliptic00.log)
· [Elliptic 3–5](../evidence/WitnessFiveRootElliptic01.log)
· [Elliptic 6–8](../evidence/WitnessFiveRootElliptic02.log)
· [RankThree 0–2](../evidence/WitnessFiveRootRankThree00.log)
· [RankThree 3–5](../evidence/WitnessFiveRootRankThree01.log)
· [RankThree 6–8](../evidence/WitnessFiveRootRankThree02.log)

## Noncollision control

For a separate constructed input take the centre 181698839,
the first opposing pair (221397745,157762465) and the second
pair (209401801,162705929). The map F(s)=1/s gives normalized
roots 1, 119/145, 167/145, 223/257, 287/257, in this order.
The replay recovers this allowed pole for the control. Clearing denominators gives the following grid,
whose common sum is 4166040675.

    30583²        2185168561    32335²
    1498912561    37265²        1278447889
    41615²        592191889     42919²

These are nine positive distinct values. The four edge
values are nonsquares, giving exactly five square cells.
This control comes from inverting two rational rotations
of (1,1) and belongs to a separate input set.
[Control log](../evidence/WitnessFiveRootControl.log)

## Kernel certificate

Lean checks the translated transform, the shift equation
and its zero-coefficient case, the two-pair elimination
with a nonzero pivot, and the polynomial coefficients
including the discarded centre pole. It checks the edge
formulas, the exact control parameters, the distinct and
positive control fields and the four nonsquare edges.
[Lean](../lean/MagicSquareResearch/WitnessFiveRoot.lean) · [Axiom audit](../evidence/WitnessFiveRootLean.log)
