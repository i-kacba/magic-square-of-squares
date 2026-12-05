# The two adjacent markers on a Bremner fibre

The experiment fixes $q=1955/15293$ for
`MagicSquares.exists_magic_square_squares`. It uses the arithmetic
rearrangement $H_{ij}=m+(i-1)a+(j-1)b$. The labeled marker is
$q=h_{00}h_{11}/(h_{01}h_{10})$.

## Catalogue and the stronger denominator sieve

The exact catalogue contains 98 positive distinct six-square grids and
Bremner's seven-square grid, all with eight equal sums. It contains no
eight-square grid. For the orientation $(m,a,b)=(180625,41496,138600)$
the arithmetic root rows with all entries square are $(23,373,527)$
and $(205,425,565)$. The next row has the square $289^2$ followed by
two nonsquares. All nine values are positive and distinct, and the
eight sums are $541875$. The northwest marker is
$23\cdot425/(373\cdot205)=1955/15293$.
[Source catalogue](WitnessSeedComplement.md) · [Bremner control](WitnessBremnerPencil.md)

Among the eight signed permutations of the control axes, four
orientations have the four required square roots. The interchange
of the axes fixes the marker, giving two distinct reduced values.

| Marker | Numerator factors | Denominator factors |
|---|---|---|
| $1955/15293$ | $5,17,23$ | $41,373$ |
| $44795/42149$ | $5,17^2,31$ | $113,373$ |

Both markers pass the previous sieves excluding $3\bmod4$ primes
from the denominator and $3\bmod8$ primes from the numerator. Both
denominators have $373\equiv5\bmod8$, so neither passes the stronger
denominator sieve. Within the audited catalogue there is no replacement
with at least seven square entries that passes it.
[Exact catalogue and orientations](../evidence/WitnessCoreCrossRatioBremner.Search.log)

The stronger condition follows from the positions of $c_{01}$ and
$c_{10}$ in the canonical core. A prime dividing either entry divides
the middle root of one primitive progression of squares and an end
root of another. Divide the corresponding lines by their respective
root gcds to obtain those progressions. In the first progression, the
two remaining squares are nonzero and opposite modulo the prime, so
$-1$ is a square. In the second, the middle root is nonzero and the
remaining end square is twice its square, so $2$ is a square. The
prime is odd and must be $1\bmod8$. Since the reduced denominator
divides $c_{01}c_{10}$, its primes have that class.

## Common parameter and two adjacent markers

For $R=q^2$ set $x=a/m,y=b/m$. The section satisfies
$R(1-x)(1-y)=1-x-y$. For a full lift, the two squares $1\pm y$
give the rational circle parameter

$$
y=\frac{4t(1-t^2)}{(1+t^2)^2},\qquad
x=\frac{(R-1)(1-y)}{R(1-y)-1}.
$$

The circle point at infinity gives $y=0$ and is outside the positive
chamber for this ratio. The control itself occurs at $t=2/9$.
The two adjacent squared markers obey

$$
R_{+-}=\frac{2-R(1-x)}{1+x},\qquad
R_{-+}=\frac{2-R(1-y)}{1+y}.
$$

The numerators are $H_{20}/H_{10}$ and $H_{02}/H_{01}$, respectively.
They are rational squares on any full lift. Both pass in the control.
The additional factor $1+x$ is a nonsquare there. Both companion
tests use the same $t$. The solver still checks all nine rational
entries, positivity, distinctness and the eight sums.

Among 319,407 reduced finite parameters of height at most $512$,
159,702 gave positive distinct grids. Precisely four parameters
passed both companion tests and each gave the same seven-square
control point. All other retained parameters yielded three squares.
The two signs of each of the two known roots account for the four
parameters. This finite replay did not use an arithmetic-progression
catalogue.
[Search log](../evidence/WitnessCoreCrossRatioBremner.Search.log)

## Independent exclusion modulo 47

The paired companion obstruction works at any height whenever
$47\nmid v$ and $u^2=3v^2\bmod47$, for $q=u/v$. The Bremner marker
satisfies these hypotheses. On a primitive full board the centre root
$e$ is a unit at 47, by the centre-prime theorem for nonsplit primes.
The normalized arithmetic grid and its square roots can therefore be
reduced modulo 47.

The finite residue table for the nine square entries and the fixed
cross equation leaves precisely $(x,y)=(0,1)$ and $(1,0)$. Each
survives one companion test. If $x=0$, the first companion has
residue $2-3=-1$, and if $y=0$ the second has that residue.
The two companions need to pass together.

The raw quotients $H_{20}/H_{10},H_{02}/H_{01}$ can have vanishing
denominators in the residue field. To justify the reduction, multiply
the identities by $(ve)^2$ before reducing. The resulting integer
forms
$2v^2m-u^2(m-a)$ and $2v^2m-u^2(m-b)$ are rational squares by the
quotient identities. Therefore they are integer squares. Their
residues can be divided by the unit square $(ve)^2$.
Lean checks this integral lift, the finite table, and the resulting
exclusion of the entire fibre. A direct residue replay at 43 already
excludes the native square and ratio tests and provides a separate
program check.
[Lean proof](../lean/MagicSquareResearch/WitnessCoreCrossRatioBremner.lean) · [Kernel output](../evidence/WitnessCoreCrossRatioBremner.Lean.log)

## Reproduction

From the experiment directory
with the existing shared control and compute slot active, run each slice
separately.

```sh
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessCoreCrossRatioBremner.py catalogue
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessCoreCrossRatioBremner.py control
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessCoreCrossRatioBremner.py scan 512
lake build +MagicSquareResearch.WitnessCoreCrossRatioBremner
```
