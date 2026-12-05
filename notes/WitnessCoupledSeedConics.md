# Two seed conics with simultaneous residual roots

The source is Bremner's seven-square board and the two
workshop catalogues of 46 and 52 six-square boards. Each
board is normalized at a square center, and the second
seed is tried in every signed swap of its two corner
offsets. The pair must have two complete opposite pairs
in common. On the other two directions, choose one face
which is a square at the first seed and a face of the other
direction which is a square at the second seed.

The catalogue gives 702 alignments with two common complete
pairs, and 382 choices of the two residual faces with
opposed anchors. Take eight choices involving Bremner and
eight without him. Prefer both residual faces missing at
the opposite seed, then the smaller maximum and sum of the
two endpoint heights, then lexicographic order. Height is
the largest absolute numerator or positive denominator of a
reduced corner coordinate. The exact normalized endpoints
and selected directions are in the plan log. Recipe 0 joins
Bremner to the pencil board of center root \(419256764800525\).
Its common directions are \(b,a-b\), with residual faces
\(1-a\) and \(1+a+b\) anchored at opposite ends.
[Prior seed catalogues](WitnessDoubleSeed.md) · [Plan](../evidence/witness/coupled_seed_conics_plan.log)

## Common opposite pairs

For a complete pair \(1\pm d=r_\pm^2\), with positive roots,
let \(x=(r_++r_-)/2,\ y=(r_+-r_-)/2\). The root conic has
\(x^2+y^2=1\), and its secant parameter \(s=y/(1+x)\) gives
\[
d=\frac{4s(1-s^2)}{(1+s^2)^2},\qquad
r_\pm=\frac{1-s^2\pm2s}{1+s^2}.
\]
Interpolate the two rational parameters independently and
linearly between the seed parameters at \(t=0,1\). The two
offset directions determine \(a(t),b(t)\) by a nonsingular
linear system. This forces the four noncentral squares in
addition to the center. The second chart changes the two
parameters at the second seed from \(s\) to \((1-s)/(1+s)\).
That substitution exchanges \(x,y\) while preserving \(d\).
For recipes 0 and 1, two additional charts exchange the
parameter of just one of the pairs at the second seed.

Write the resulting projective coordinates as \([M:A:B]\),
where \(M\) is a square polynomial, using squared common
denominators and a squared linear determinant. The entries
are degree at most eight in \(t\). The computation checks
the rank of \(M^2,MA,MB,A^2,AB,B^2\) as polynomials.
Rank six excludes both lines and conics as the images of
these charts. The prior straight secants and quadratic
offset interpolation live on those lower degree images.
At infinity at least one of the common offsets is zero,
because at least one secant parameter varies. This would
repeat a pair of cells.
[Straight secants](WitnessDoubleSeed.md) · [Quadratic interpolation](WitnessQuadraticInterpolation.md) · [Genus-two covers](WitnessGenusTwoInterpolation.md)

## Simultaneous residual tests

Let \(F,G\) be the integer numerators of the two selected
residual faces, each divided by its nonzero square value
at its own anchor. Thus \(F(0)=G(1)=1\). For contact order
\(r=1,2\), let \(U,V\) be the positive square-root jets of
degree \(r-1\) at 0 and 1. Prescribe
\[
X=U+A_c\lambda,\qquad Y=V+B_c\lambda,\qquad
A_c=t^r,\quad B_c=c(t-1)^r,
\]
for \(c\in\{\pm1,\pm2,\pm1/2\}\). The two squares share
one correction \(\lambda\). Put \(R=B_c U-A_c V\).
Eliminating the two signed roots gives
\[
\big(R^2+B_c^2F-A_c^2G\big)^2=4R^2B_c^2F.
\]
For \(A_cB_cR\ne0\), \(X\) is the middle expression
divided by \(2RB_c\), and \(Y=(B_cX-R)/A_c\).
The identity then guarantees the two individual equations
and their common correction. If \(R=0\), test \(F\) square
and \(B_c^2F=A_c^2G\) separately. Factor the nonzero
eliminant over \(\mathbb Q\) after removing all copies of
the endpoint factors. Its remaining rational roots give
the complete finite range for the prescribed corrections.
An integer eliminant with no projective root modulo one of
the tested primes has no rational root. Otherwise the replay
uses exact rational factorization.

The independent bounded search uses all primitive \((n,d)\)
with \(1\le d\le192,\ |n|\le192\), excluding \(n/d=0,1\).
For a raw integer numerator \(f\), the quantity
\(d^8 f(n/d)\) is a square exactly when the corresponding
face is a rational square. Use its square residues at the
primes \(5,7,11,13,17,19,23,29,31,37,41,43,47\) as necessary
conditions, then exact square
roots. This also records one-face results and reconstructs
their nine fields for comparison. The check of a joint
lift includes both opposite missing faces, positivity,
pairwise distinctness and all eight sums.

The separate local check considers primitive projective
residues at \(32,27,25\) and the listed primes other than 5.
Factors of \(p^2\) common to all coefficients of a form
are removed before testing. The gcd of the surviving
denominators with the modulus bounds the denominator
divisibility for the two faces and for all four faces.
[Replay](../evidence/witness/coupled_seed_conics.py)

## Results

All 32 main charts and all four additional charts have plane
rank six. After removing the endpoint factors, each of the
432 eliminants has degree 16. The exact modular test excludes
rational roots for 268 of them. The other 164 are checked by
rational factorization. No eliminant gives a rational
parameter outside the two anchors.

The bounded run counts 1,617,012 primitive parameter
occurrences across the 36 charts, with 36,282 occurrences
passing the residue sieve for at least one of the two faces.
The exact square tests give six one-face hits and zero
joint hits. All six hits are in recipe 3, have seven square
entries and satisfy \(a=b\). Two have all entries positive.
The repeated inspection records those six exact abscissae
and offsets and is excluded from the preceding counts.

In the 32 main charts the separate local check retained
denominator gcd 1 at each tested modulus, for both the
two-face and four-face conditions. There were no further
denominator restrictions from this check.
[Batch 0–4](../evidence/witness/coupled_seed_conics_0.log) ·
[Batch 4–8](../evidence/witness/coupled_seed_conics_4.log) ·
[Batch 8–12](../evidence/witness/coupled_seed_conics_8.log) ·
[Batch 12–16](../evidence/witness/coupled_seed_conics_12.log) ·
[Additional charts](../evidence/witness/coupled_seed_conics_mixed.log) ·
[Collision inspection](../evidence/witness/coupled_seed_conics_inspect.log) ·
[Local test](../evidence/witness/coupled_seed_conics_local.log)

## Kernel controls

The kernel checks the two opposite-square identities, the
parameter exchange, the inverse of the elimination identity,
the shared correction, and the zero-\(R\) branch.

For recipe 4 in the unexchanged chart with \(r=c=1\), the
primitive eliminant reduces to a degree-sixteen polynomial
modulo 31. The replay records its coefficient vector. Lean
checks the nonzero leading coefficient and all 31 affine
values of this residue polynomial. The absence of a
rational root follows from the integer projective reduction
for this computed eliminant.

In recipe 3 the bounded inspection has a point with \(t=1/2\),
\(a=b\), seven square entries and nine positive entries.
The coincident corner offsets force repetitions, including
the entire middle row. Lean checks the exact normalized
board from the log, all eight line sums, the square count
and failure of injectivity.
[Lean certificate](../lean/MagicSquareResearch/WitnessCoupledSeedConics.lean) · [Axiom audit](../evidence/witness/coupled_seed_conics_lean.log)
