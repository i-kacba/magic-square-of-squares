# Six simple primes with a tripled corner

The target is `MagicSquares.exists_magic_square_squares`. The centre root
is $pqrstu$ and the six Gaussian generators $P,Q,R,S,T,U$ have those
pairwise distinct odd prime norms. The four physical displacements
are $a,b,c=a+b,d=a-b$.

| Block | $a$ | $b$ | $c$ | $d$ |
|---|---:|---:|---:|---:|
| $P$ | 0 | 1 | 1 | 1 |
| $Q$ | 0 | 1 | 1 | -1 |
| $R$ | 0 | 1 | -1 | 1 |
| $S$ | 1 | 0 | 1 | -1 |
| $T$ | 1 | 1 | 0 | 1 |
| $U$ | 1 | -1 | -1 | 0 |

All projection signs are positive. Zero denotes the middle exponent.
The multiplicity three at one corner is invariant under row conjugation
and board symmetry and distinguishes this family from the previous
six-prime profiles. The $P,Q,R,S$ minor has determinant $4$ and all
six row types are distinct up to conjugation. The program finds margin
at least $1$ in the 32 necessary norm tests at log weights
$(2,2,2,2,3,3)$. These tests include the three shared corner comparisons.

## Three shared moduli

At each of $p,q,r$ the balanced displacement is $a=0$ in its split
component. The remaining relations are $c=b$ and $d=-b$. Write
$(X,Y,Z,V,W,L)$ for the squared Gaussian ratios of the six blocks in
the component being used. The shared comparisons are

| Components | Physical comparison | Phase equation |
|---|---|---|
| $p,q$ | $c=b$ | $Z^2V^{-1}W=1$ |
| $p,r$ | $d=-b$ | $Y^2VL^{-1}=-1$ |
| $q,r$ | $d=-c$ | $X^2WL^{-1}=1$ |

The last comparison uses both physical equalities. It implies
$q^2,r^2\mid\Im(H^2)$ for $H=P^2 T\bar U$. For fresh odd prime norms,
$H$ is primitive, so each prime square lies wholly on one coordinate of
$H$. The primes may lie on different coordinates. Both coordinates are
nonzero because the norm $p^2tu$ is nonsquare. Factoring these two
coordinates inverts the shared comparison, with no bound on $Q,R$.

## Exact last-block reconstruction

For fixed $P,Q,R,T,U$, write the four squared Gaussian words as
$A S^4,B s^2,C S^4,D\overline{S^4}$. Adding the physical equations
gives $c+d=2a$, so

$$
\Im\bigl((C-2A-\bar D)S^4\bigr)=0.
$$

The nonzero coefficient fixes one projective direction for $S^4$.
Divide the conjugate of the coefficient by its coordinate gcd and test
both signs. Any fourth power of a generator of an odd split prime
is primitive, so this recovers every eligible $S^4$. If the coefficient
vanishes, $C-\bar D=2A$ and the words have equal modulus. Equality in the
triangle inequality forces $C=A$ and then $b=0$, a repeated board entry.
The program verifies every recovered board using its four measured
displacements, nine exact square roots and eight line sums. It requires
positive, pairwise distinct entries before accepting a witness.

## Exhausted range

The program tests all $p$ in $\{5,13,17,29,37,41,53,61,73,89,97,101,109,113\}$
and ordered, distinct $t,u$ in
$\{17,41,73,89,97,113,137,193,233,241,257,281\}$. It excludes collisions
with $p$ and uses both conjugate orientations up to Gaussian units.
The 13,728 oriented triples yield 16 ordered norm pairs and 64 oriented
$(Q,R)$ completions, 32 each for $p=61,89$. The primitive direction of
the candidate $S^4$ has norm other than a fourth power in all 64 cases.
There is no height cutoff on $Q,R,S$. This broader exclusion is from
program enumeration.

## Lean exclusion and controls

For $(p,t,u)=(5,17,41)$, Lean rules out every orientation and all heights
of $Q,R,S$ in the selected profile. The split norms $q,r$ are distinct
and are $1\bmod4$, and they exclude $5,17$. Hence $qr\ge13\cdot29$.
The shared comparison and the nonsquare norm of $H$ give

$$
142{,}129\le(qr)^2\le |\Im(H^2)|\le N(H)=17{,}425,
$$

a contradiction. This proof uses neither the factorization enumeration
nor a bound on the missing primes.

The CRT control fixes $P,Q,R=(2+i,3+2i,4+i)$ and sets $L=1$ in the
three corner components. The two equations prescribe $(V,W)$ as
$(-Y^{-2},-(YZ)^{-2})$ at $p$, $(Z^2 X^{-2},X^{-2})$ at $q$, and
$(-Y^{-2},X^{-2})$ at $r$. Hensel lifting and CRT lattice recovery give
$(S,T,U)=(5899+2144i,31507+23112i,12675-2312i)$ with fresh prime
norms $39394937,1526855593,166000969$. The two edge norms are $1\bmod8$.
Both physical residuals are nonzero multiples of $(5\cdot13\cdot17)^2$,
as Lean checks. The measured displacements give nine distinct
positive squares, with four of the eight line sums differing from
the required sum.

An exact reconstruction control uses signed exponents $(3,-1,3,2,-4,2)$
on $3+2i$, where negative means a power of its conjugate. The program
recovers $S^4=-239-28560i$. The nine entries are positive squares,
with three distinct values and all eight sums equal to
$7859986930949834881141654298499147$. Lean checks the explicit roots
and the entire magic layout.

## Reproduction

From the experiment directory
with the existing shared control and compute slot active, run each slice
separately.

```sh
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessSixPrimeTripleCorner.py profile
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessSixPrimeTripleCorner.py control
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessSixPrimeTripleCorner.py scan
lake build +MagicSquareResearch.WitnessSixPrimeTripleCorner
```

`WitnessSixPrimeTripleCornerSearch.log` records the controls and scan.
`WitnessSixPrimeTripleCornerLean.log` records the kernel check and axiom audits.
