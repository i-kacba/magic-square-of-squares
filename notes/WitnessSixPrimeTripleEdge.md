# Six simple primes with a tripled physical edge

This experiment searches for a witness to
`MagicSquares.exists_magic_square_squares` with centre root $pqrstu$.
The Gaussian generators $P,Q,R,S,T,U$ have those distinct odd prime norms.
Use physical displacements $a,b,c=a+b,d=a-b$.

| Block | $a$ | $b$ | $c$ | $d$ |
|---|---:|---:|---:|---:|
| $P$ | 1 | 1 | 0 | 1 |
| $Q$ | 1 | 1 | 0 | -1 |
| $R$ | 1 | -1 | 0 | 1 |
| $S$ | 0 | 1 | 1 | -1 |
| $T$ | 1 | 0 | 1 | 1 |
| $U$ | 1 | -1 | 1 | 0 |

All projection signs are positive. A zero is the middle exponent. The
$P,Q,R,S$ minor has determinant $4$, and the six rows are distinct up to
conjugation. Log weights $(2,3,2,2,2,3)$ pass 27 necessary norm tests with
minimum margin $1$.

Board symmetries permute $\{a,b\}$ and $\{c,d\}$ separately, allowing signs
on the displacements. Interchanging $a,b$ by a vertical reflection
preserves the $c$ direction. Reflection across a main diagonal exchanges
$c,d$ up to signs, so the two locations of a tripled edge are equivalent
under $D_4$. The stabilizer of the unoriented $c$ direction consists of
the identity, the horizontal and vertical reflections, and the half-turn.
Conjugating a Gaussian generator negates its whole row and preserves the
middle position. Gaussian units preserve the squared words. Consequently
a tripled physical edge and a tripled corner lie in distinct orbits.
The scan uses the displayed signed layout.

## Joint inversion at two of the three edge primes

At $p,q,r$, the middle displacement satisfies $c=0$ in the split component
modulo the prime square. The two physical equations give $b=-a,d=2a$.
For the $p,r$ rows, the two nonmiddle signs in $a,d$ agree. Cancelling the
common unit leaves
$f(H)^2=2 f(\bar H)^2$ for the same $H=Q^2 S U$. Here $f$ is the split
evaluation vanishing on the square of the corresponding generator.
The $T$ terms cancel because they have equal signs in $a,d$.
With $G=H^2-2\bar H^2$ the two evaluations give

$$
(pr)^2\mid N(G),\qquad
N(G)=x^2+9y^2\quad\text{for }H^2=x+iy.
$$

At each of $p,r$, reduction modulo the prime makes $2$ the square of
a quotient of units. The same split evaluation gives a square root of
$-1$. These two residues imply $p,r\equiv1\bmod8$. Lean proves the
divisibilities and the residue classes for the selected layout.

For fixed $Q,S,U$, the program factors $N(G)$, takes distinct fresh primes
from its square divisors, and tries both conjugate orientations up to
Gaussian units. It then tests the two oriented evaluations $f(G)=0$
modulo the respective prime squares. This imposes no cutoff on $P$ or $R$.

## Exact last-block reconstruction

For fixed $P,Q,R,S,U$, the squared words are $AT^4,Bt^2,CT^4,DT^4$.
Adding the physical equations gives the condition

$$
\Im((C+D-2A)T^4)=0.
$$

For a nonzero coefficient, its conjugate, divided by its coordinate gcd,
gives the primitive projective direction. Both signs are checked for a
Gaussian fourth power. If the coefficient is zero, the equality of the
norms of $A,C,D$ and $C+D=2A$ force $C=A$, whence $b=0$ on an aligned board.
Lean checks the necessary condition and the zero-coefficient identity.
The program reconstructs the nine fields from the actual four displacements,
checks their exact square roots, positivity and distinctness, and evaluates
all eight magic sums. This recovers every eligible $T$ at any height for
each fixed tuple.

## Exhausted range and kernel exclusion

The finite program scan uses ordered distinct $q,u$ in
$\{17,41,73,89,97,113,137,193\}$ and $s$ in
$\{5,13,17,29,37,41,53,61\}$, excluding collisions with $q,u$. It takes both
orientations of each generator up to units. None of the 3,360 oriented
$(Q,S,U)$ triples yields two fresh square divisors of $N(G)$.
This range exclusion is from program enumeration. The inversion followed
by exact reconstruction covers unrestricted heights of $P,R,T$.

Lean separately excludes the eight normalized orientations
$Q=4\pm i,\ S=2\pm i,\ U=5\pm4i$ with arbitrary $P,R,T$ of fresh odd prime
norms. The four possible residual norms are
$3880325353,11375559913,30798187753,29534812393$. Each is positive and
less than $425^4$. At least one of $p,r$ must therefore be below $425$.
For each orientation the kernel checks $2\le j<425$ and finds no
$j^2$ dividing the corresponding residual norm. This proof uses neither
primality certificates for the four norms nor the scan.

## Controls

Fix $P,Q,R=(4+i,5+4i,8+3i)$ and use squared ratio $1$ for $U$ in each of
the three edge components. Solving both phase comparisons at each prime,
then lifting and taking a prime vector from each CRT lattice, yields

$$
 (S,T,U)=(172289+67170i,\;83327-27968i,\;2588876161-4i).
$$

The six norms are pairwise distinct primes. The two physical residuals
are nonzero multiples of $(17\cdot41\cdot73)^2$, as checked by Lean.
The program also checks both oriented projections used in the inversion.
The nine fields are distinct positive squares, with four of the eight
sums differing from the required value.

The exact control uses signed exponents $(3,-2,1,1,-4,2)$ on $3+2i$, where
negative means a power of its conjugate. The program recovers
$T^4=-815616479-13651680i$ from the nonzero projective direction. It finds
nine positive square entries, three distinct values and all eight sums
equal to $275199990579805849975198848027$. Lean checks the exact roots and
line sums. A separate control with exponents $(3,-2,1,2,-3,2)$ exercises
the zero coefficient and gives $b=0$, three distinct values and the
same line sum.

## Reproduction

From the experiment directory
with the existing shared control and compute slot active, run each slice
separately.

```sh
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessSixPrimeTripleEdge.py profile
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessSixPrimeTripleEdge.py fibre
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessSixPrimeTripleEdge.py control
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessSixPrimeTripleEdge.py scan
lake build +MagicSquareResearch.WitnessSixPrimeTripleEdge
```

`WitnessSixPrimeTripleEdgeSearch.log` records the controls and scan.
`WitnessSixPrimeTripleEdgeLean.log` records the kernel check and axiom audits.
