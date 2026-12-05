
# Common Möbius transforms of signed square roots

This experiment targets MagicSquares.exists_magic_square_squares
using the Elliptic and RankThree seven-line seed boards. Each has
nine positive, distinct square values. Every cell undergoes the
same rational fractional-linear transform on its signed root
before squaring. The earlier square-grid work used reciprocal
slopes, elliptic quotients and common orthogonal rotation of roots.
The workshop index contains no earlier common fractional-linear
transform of all nine roots.
[Elliptic seed](WitnessElliptic.md) · [RankThree seed](WitnessRankThree.md)
· [Workshop index](README.md)

## Coverage of signs and transformations

A rational Möbius map (as+b)/(ds+e) has ae−bd≠0. If d≠0,
division by the nonzero factor (bd−ae)/d² gives

    f(s) = z + 1/(s−c),   c=−e/d.

Every pair (c,z) is allowed in this form when c differs from
each signed input. For d=0 the global scale gives f(s)=s+z.
Scaling the roots multiplies every field and line sum by the
same rational square.

A global negation of the inputs is absorbed by negating (c,z)
in the finite chart, or z in the affine chart, and negating
the outputs. Hence the centre root is fixed positive and the
other eight signs are independent. The masks 0 through 255
encode these signs in row order. Dihedral images are covered
by keeping one orientation of each seed. Distinct absolute
roots give a trivial dihedral stabilizer of the source values,
so all 256 masks remain for that orientation.

Both charts test the eight lines together and every one of
the eight choices of seven lines. In the affine chart any
such choice retains an intersecting row and column, both among
the seven originally equal lines. The shared cell cancels in
their contrast. A nonzero affine shift would force the other
two roots of each line to have the same sum and sum of squares.
These fix the unordered pair, contradicting distinctness.
Thus only the original seven-line boards up to square scaling
can be reached in the affine chart.

## Finite pole elimination

Fix an anchor line in the selected set. For every other line,
take the contrast D(c) between its root reciprocal sum and
the anchor's. With three entries on each line, the constant
square z² cancels. Differentiating 1/(s−c) in c gives
1/(s−c)², so each equality becomes D′+2zD=0.

Let P=∏ₖ(c−sₖ) and N=P·D. At c with P(c)≠0 the equality
is equivalent to P·N′+(2zP−P′)N=0. Taking pairwise determinants
eliminates z by imposing every Nᵢ′Nⱼ−Nⱼ′Nᵢ=0. Each contrast
has degree at most seven because its signed weights sum to
zero. Each Wronskian has degree at most twelve since the
leading terms cancel when both numerators have degree seven.
Two contrasts with the same anchor and distinct second
lines cannot be proportional: evaluations at the signed input
poles recover proportional incidence differences, which would
require equal second lines or the sum of their indicators to
be twice the anchor indicator. The latter forces both to be
the anchor. In characteristic zero, a zero Wronskian of two
nonzero polynomials would make their ratio constant. Thus a
selected set cannot have an identically zero system.

The search first tests gcds of primitive integer Wronskians
modulo 1009, 1013 and 1019, skipping a prime when signed roots
coincide there. A constant modular gcd is accepted only
after observing an input whose degree is preserved. By Gauss's
lemma a primitive common rational factor divides each integer
Wronskian, and that input's preserved leading coefficient makes
the common factor retain its degree too. Therefore it must be
constant. If the modular test does not certify this, the code
takes the exact gcd over Q and enumerates its rational roots.

At each candidate c the search first rejects poles. It
then picks a nonzero Nᵢ(c), sets z=(P′/P−Nᵢ′/Nᵢ)/2 and
tests the other contrasts. When all Nᵢ(c)=0, at least
one Nᵢ′(c) must be nonzero. Otherwise two intersecting
lines would have both the same sum and the same sum of squares
on the distinct reciprocals, violating the unordered-pair
argument. The zero vector of contrasts therefore supplies
no free-shift family. Each surviving grid is checked for
positive distinct fields and all eight new line sums. Novelty
among seven-line boards is checked against the seeds up to
dihedral symmetry and common positive scale. The full witness
path clears denominators and verifies the eight integer sums.

## Exact range and result

All 256 masks per seed were tested. The half-open ranges
were [0,32) and [32,256) for Elliptic, and [0,128) and
[128,256) for RankThree.

| Input | Finite eight-line systems | Finite seven-line systems | Affine outcomes with at least seven lines |
| --- | ---: | ---: | --- |
| Elliptic | 256 unit gcds modulo 1009 | 2048 unit gcds modulo 1009 | 256 scale copies of the input |
| RankThree | 256 unit gcds modulo 1009 | 2048 unit gcds modulo 1009 | 256 scale copies of the input |

All 4608 finite systems were eliminated by the degree-preserving
unit-gcd check at 1009. Thus the rational-pole exclusions are
unbounded in height. The affine outcomes have exactly seven
equal lines. Elliptic has common sum 32464095042318 and other
diagonal 19965500451363. RankThree has common sum 1194369909550
and other diagonal 1187130579075. There is no new seven-line
orbit or full witness in either Möbius family.

[Elliptic 0–31](../evidence/WitnessMobiusElliptic00.log)
· [Elliptic 32–255](../evidence/WitnessMobiusElliptic01.log)
· [RankThree 0–127](../evidence/WitnessMobiusRankThree00.log)
· [RankThree 128–255](../evidence/WitnessMobiusRankThree01.log)

[Search](../evidence/WitnessMobius.py)

## Lean certificate

The certificate checks the finite normal form, the exact
shift and denominator-cleared contrast identities, and the
Wronskian equivalence at a nonzero pivot. The two-moment
lemma proves the affine rigidity used for all sign masks.
The modular gcd lemma proves that a common primitive divisor
over Q has degree zero when the reduced gcd is a unit and
some input has preserved degree.

[Lean](../lean/MagicSquareResearch/WitnessMobius.lean) · [Axiom audit](../evidence/WitnessMobiusLean.log)
