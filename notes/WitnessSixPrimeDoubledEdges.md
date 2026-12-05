# Six simple primes with doubled edges

This experiment searches for a witness to
`MagicSquares.exists_magic_square_squares` with centre root $pq rstu$,
where $P,Q,R,S,T,U$ are Gaussian integers with those six distinct odd
prime norms. Let $c=a+b$ and $d=a-b$ be the physical edge displacements.

| Block | $a$ | $b$ | $c$ | $d$ |
|---|---:|---:|---:|---:|
| $P$ | 0 | 1 | -1 | -1 |
| $Q$ | 1 | 0 | -1 | 1 |
| $R$ | 1 | 1 | 0 | 1 |
| $S$ | 1 | 1 | 0 | -1 |
| $T$ | 1 | -1 | 1 | 0 |
| $U$ | 1 | -1 | -1 | 0 |

All projection signs are positive. Each row has one middle exponent and
the two doubled directions are the physical edges. The row types are
distinct up to conjugation and the $P,Q,R,S$ minor has determinant $4$.
Equal logarithmic weights $(2,2,2,2,2,2)$ satisfy all 30 norm inequality
tests from individual comparisons, their eliminations, and relations
shared by either pair of edge components. The minimum margin is $2$.

## Inverting the two missing edge blocks

In the two split components where $c$ vanishes, the physical equations
give $b=-a$ and $d=2a$. In the two where $d$ vanishes, they give $b=a$ and
$c=2a$. The comparisons of $b$ with $a$ yield

$$
r^2,s^2\mid\Re((\bar P Q T^2 U^2)^2),
\qquad
t^2,u^2\mid\Re((P Q R^2 S^2)^2).
$$

For $H=P Q R^2 S^2$ of primitive odd norm, the $t^2$ and $u^2$ each
divide one of $\Re H+\Im H$ and $\Re H-\Im H$. The factors are nonzero
because $H$ has odd norm. Distinct prime norms imply primitiveness.
The coefficient-two comparisons force all four edge primes to be
$1\bmod 8$. Reducing a split component modulo its prime expresses $2$
or $-2$ as the square of a quotient of nonzero Gaussian evaluations.
The same component contains a square root of $-1$, so quadratic
reciprocity gives the stated class.

The program factors the two integer diagonals of $H$ to recover
every possible pair $t,u$ for a fixed $P,Q,R,S$. Any resulting
completion is tested for both equations at each of $t,u$ and then
at each of $r,s$. The board audit uses the four measured offsets
and evaluates nine exact square roots, positivity, distinctness
and all eight ordinary line sums.

## Complete finite enumeration over the fixed blocks

The program tested all ordered distinct $(p,q)$ from
$\{5,13,17,29,37,41,53,61,73,89\}$ and all ordered distinct $(r,s)$ from
$\{17,41,73,89,97,113\}$. It excluded collisions between the four norms
and used both conjugate orientations of each Gaussian prime, up to units.
The result was 32,064 oriented quadruples. None yielded two fresh inverted
prime norms. There is no height cutoff on $T,U$ in this scan. The result
over these sets is from the Python enumeration.

## Lean exclusion with four fixed norms

For $(p,q,r,s)=(5,13,17,41)$ the same profile is excluded for all
orientations and arbitrary $T,U$ of fresh odd prime norms. The first
two distinct primes congruent to $1\bmod 8$ other than $17,41$ are
$73,89$, so $tu\ge 6497$. Coprimality combines the two inverted
divisibilities, and $\Re(H^2)$ is nonzero by oddness of the norm. This
gives the contradiction

$$
42{,}211{,}009
\le (tu)^2
\le |\Re(H^2)|
\le N(H)
=5\cdot13\cdot17^2\cdot41^2
=31{,}577{,}585.
$$

`localized_fibre` proves this without the enumeration.

## Joint CRT and board controls

Fix $(R,S,T,U)=(4+i,5+4i,8+3i,8+5i)$. In each edge component,
the two comparison equations are monomial equations in the squared
ratios of $P,Q$. Their $2\times2$ exponent determinant is $\pm1$,
so inverting them gives both ratios. Hensel lifting and CRT lattice
recovery produce

$$
P=7950829+126650i,\qquad Q=10230641-6645944i.
$$

The six norms are $63231722009741,148834586922017,17,41,73,89$.
Both residuals are nonzero multiples of $(17\cdot41\cdot73\cdot89)^2$,
as Lean checks. The program recovers nine distinct positive squares
and finds that four line sums differ from $3(pqrstu)^2$.

For an exact reconstruction control take signed powers
$(1,2,-1,-1,1,-1)$ of $3+2i$, using conjugate powers for negative
exponents. There are nine positive square entries, three distinct
values and eight equal sums of $11812129157097867$. Lean checks
the explicit roots and the entire magic layout.

## Reproduction

From the experiment directory
with the existing shared control and compute slot active, run each slice
separately.

```sh
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessSixPrimeDoubledEdges.py control
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessSixPrimeDoubledEdges.py scan
lake build +MagicSquareResearch.WitnessSixPrimeDoubledEdges
```

`WitnessSixPrimeDoubledEdgesSearch.log` records the controls and scan.
`WitnessSixPrimeDoubledEdgesLean.log` records the kernel check and axiom audits.
