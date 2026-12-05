
# A common quadratic on five signed roots

This experiment for MagicSquares.exists_magic_square_squares
applies T(s)=s²+us+v to the five signed source roots that become
the centre and two opposite corner pairs. A general quadratic
with nonzero leading term reduces to this monic form by scaling
the output roots. The corresponding cell scaling is a square.
The earlier quadratic interpolation experiment used two seed
boards and two root functions affine in a shared interpolation
parameter. Their squares parametrized a conic in the offset
plane. The present input of T is the source root.
[Earlier interpolation](WitnessQuadraticInterpolation.md)
· [Five-root placements](WitnessFiveRoot.md)

## Elimination

For centre input t and corner input t+a, set k=u+2t,
w=T(t), and gₐ=a(a+k). Then T(t+a)=w+gₐ.
For each opposing pair define D=gₐ+gᵦ and E=gₐ²+gᵦ².
The condition that the two squared images sum to 2w² is

    2wD+E=0.

The four offsets are nonzero and distinct. In any pair,
gₐ and gᵦ cannot vanish simultaneously, since that would
require k=−a=−b. Thus E>0, a zero pivot D is impossible
in any solution, and a valid w is nonzero. The two-pair
eliminant is E₁D₂−E₂D₁, of degree at most three in k.
At each rational root with both pivots nonzero the shift is
w=−E₁/(2D₁), and u=k−2t and v=w−t²−ut recover the map.

There are no identically zero eliminants for four distinct
nonzero offsets. If a pair has a+b=0, its quotient E/D is
a²+k². Such a quotient has no finite pole. Two symmetric
pairs can have identical quotients only if their offset
sets agree. Otherwise put s=a+b and q=(a²+b²)/s. The quotient is

    E/D = qk − s² + 3qs − q² + (s−q)²(2q−s)/(2(k+q)).

The pole is genuine because E>0 at k=−q. Identical quotients
have equal q, equal constant parts and equal residues.
The constant parts force either the same s or sums s and
3q−s. In the latter case the residue difference factors
as (s−q)(2q−s)(2s−3q)/2. The first two factors cannot
vanish because ab≠0 and a≠b, respectively. Thus the sums
coincide, and so do the products ab=s(s−q)/2. The two
unordered pairs would then agree, contrary to distinctness.

The search reuses the projective modular exclusion and
exact rational factorization from the five-root experiment.
It includes the point at infinity in every modular test,
using the actual degree of the primitive eliminant. A
rational root gives a coprime pair in every prime reduction,
so an empty modular locus excludes all rational roots.
For a surviving polynomial all rational roots are extracted
by exact factorization over Q.

## Source choices and completed boards

The source lists are the nine roots of Elliptic, RankThree
and Sallows and the seven known square roots of Bremner.
For a source of length n the range is

    n · binomial(n−1,4) · 3 · 16.

It chooses any centre, any four remaining roots, the three
opposite-pair partitions and all sixteen signs. The common
input negation is absorbed by u→−u. Pair swaps and individual
end swaps give the eight dihedral choices already removed.

The five squared images are normalized by w². The other
four cells are the free edge formulas from the preceding
experiment, and each is tested for rational squarehood.
The replay verifies all eight equal sums, rejects zeros,
negative cells and every repeated value, and identifies valid
boards by the two sorted absolute corner offsets from 1.
That key handles both dihedral symmetry and common positive
scale. A result with nine square cells is independently
checked after clearing root denominators and making the
integer roots primitive.

[Elliptic input](WitnessElliptic.md)
· [RankThree input](WitnessRankThree.md)
· [Sallows input](../lean/MagicSquareResearch/WitnessEllipticLift.lean)
· [Bremner input](WitnessBremnerPencil.md)

## Range and results

All 95,760 source configurations were tested in four
source-sized slices. The projective sieve excluded 80,778
polynomials and exact factorization handled 14,982.
There were 16 quadratic eliminants for Bremner and all
others were cubic. No eliminant vanished identically.

| Source | Configurations | Factored over Q | Rational roots with multiplicity across configurations | Both diagonals | Positive distinct boards up to symmetry |
| --- | ---: | ---: | ---: | ---: | ---: |
| Elliptic | 30,240 | 9,056 | 0 | 0 | 0 |
| RankThree | 30,240 | 3,725 | 0 | 0 | 0 |
| Sallows | 30,240 | 1,885 | 125 | 125 | 0 |
| Bremner | 5,040 | 316 | 32 | 16 | 4 |

The zero-pivot test removes 16 Bremner roots. Sallows has
79 nonpositive and 46 repeated grids. Bremner has 12
nonpositive grids and four positive distinct grids, each
with exactly five squares. This is the attained maximum
among the four sources for all rational u and v.

One Bremner control uses the centre 425 and the pairs
(−289,527) and (−565,205), with

    T(s) = s² + (28/13)s + 7102175.

The normalized top left and top right squares are
38506605361/39571155625 and 474744426289/457442559025.
Together with centre 1 they determine all nine entries by
the edge formulas. The exact matrix and the other three
boards are in the Bremner log.

[Search](../evidence/WitnessQuadraticMap.py)
· [Elliptic](../evidence/WitnessQuadraticMapElliptic.log)
· [RankThree](../evidence/WitnessQuadraticMapRankThree.log)
· [Sallows](../evidence/WitnessQuadraticMapSallows.log)
· [Bremner](../evidence/WitnessQuadraticMapBremner.log)

## Constructed input

An independent construction chooses one symmetric pair
(a,−a), a positive integer k and two distinct nonzero
integer offsets d,e. Since the first quotient is a²+k²,
the second pair determines a²=E₂/D₂−k². When this is a
positive rational square and all four offsets are distinct,
translate to positive inputs and clear their denominators
before evaluating the common monic map.

The finite range takes 1≤k≤32 and unordered pairs d,e
of distinct nonzero integers in [−64,64]. Of 260,096
trials, 44 have a zero second coefficient. A positive
square a² occurs 7,837 times, with 5,751 repeated source
offsets. The remaining 2,086 diagonal solutions yield
1,333 nonpositive grids, 691 repeated grids and 62
positive distinct boards in 11 dihedral and scale
orbits. All 11 have exactly five square cells.

For centre input 32 and opposing pairs (33,31) and
(2,4), use T(s)=s²−46s+571/2. Multiplying the output
roots by 2 produces the integer control

    82369     78481     156025
    179281    105625    31969
    55225     132769    128881

with eight sums of 316875. The centre and corner roots
have absolute values 325, 287, 395, 235 and 359 in
centre, top-left, top-right, bottom-left and bottom-right
order. The four edges are nonsquares.

[Constructed inputs](../evidence/WitnessQuadraticMapConstructed.log)

## Kernel certificate

Lean checks the translated quadratic, the exact D and E
coefficients, the nonzero pivot obstruction and the
equivalence of the two-pair conditions with the cubic
cross product at a nonzero pivot. It checks the quotient
decomposition and uniqueness of the pair invariants,
as well as the symmetric-pair identity used in the
constructive experiment. Both stated controls are checked
exactly, including nine positive distinct values, all eight
sums and the four nonsquare edges.

[Lean](../lean/MagicSquareResearch/WitnessQuadraticMap.lean) · [Axiom audit](../evidence/WitnessQuadraticMapLean.log)
