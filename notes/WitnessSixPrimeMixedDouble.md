# Six simple primes with a doubled corner and edge

This experiment searches for a witness to
`MagicSquares.exists_magic_square_squares` when the centre root is
`e = p q r s t u` and the six Gaussian blocks $P,Q,R,S,T,U$ have these
distinct odd prime norms. The four physical directions are $(a,b,c,d)$,
where $c=a+b$ and $d=a-b$. The row types and projection signs are

| Block | $a$ | $b$ | $c$ | $d$ |
|---|---:|---:|---:|---:|
| $P$ | 0 | 1 | -1 | 1 |
| $Q$ | 0 | 1 | 1 | -1 |
| $R$ | 1 | 0 | 1 | 1 |
| $S$ | 1 | 1 | 0 | 1 |
| $T$ | 1 | 1 | 0 | -1 |
| $U$ | 1 | 1 | -1 | 0 |
| Sign | + | + | + | − |

A zero denotes the middle exponent. The doubled directions are the corner
$a$ and the edge $c$. The six rows are distinct up to conjugation, and the
minor on $P,Q,S,T$ is $-4$, as checked by Lean. The program finds compatible
logarithmic weights $(170,175,185,68,132,132)$ for 32 necessary norm inequalities
from the row comparisons, their eliminations, and the relations shared by
two rows. The comparison for a relation shared within a doubled direction
uses the square of the combined modulus base.

## Mixed-modulus inversion

Write $(X,Y,Z,W,V,F)$ for the squared ratios $(A/\bar A)^2$ evaluated in a
split component, with $A$ running through the ordered blocks. At $s$ and $t$,
the physical equations give $b=-a$ and $d=2a$ in their respective components.
With $\alpha=XY$, both force $Z=-\alpha$. The second equations then give
$Y^2 V^2 F=-2\alpha$ at $s$ and $X^2 Z^2 W^2 F=2\alpha$ at $t$.
At $p$ the comparisons give $Y^2 Z W V=-1$ and $Y^2 V^2 F=Z$.
At $q$ they give $X^2 W V F^2=Z$ and $X^2 Z W^2 F=-1$.

The two equations at $q$ imply $V=X^2 Z^3 W^3$. Thus $q^2$ divides
one of the two integer coordinates of $P^2 R^3 S^3\bar T$. Factoring the
coordinates recovers the admissible $q$ without an upper bound on $Q$.
For each oriented $Q$, the search tests both equations at each of $s,t$
against the same $U$ phase before attempting reconstruction using the
two mixed moduli $(pq)^2$ and $(st)^2$.

The program exhausts the normalized range with $P$ norms
$53,73,89,97,109$, $S,T$ norms $17,41$ in that order, both conjugate
orientations of each, and $R=x+iy$ where $2\le x\le16$, $0<|y|<x$
and the norm is a fresh prime. Gaussian units do not change the fourth-power
projections. There are 2,320 oriented $(P,R,S,T)$ tuples, 296 inverted $q$
occurrences, and 592 oriented $Q$ occurrences. Every occurrence fails the
joint doubled-edge test. These counts and the exclusion of this broader
range come from program enumeration.

For a positive CRT control, take
$(P,Q,R,S,T,U)=(2+i,5+2i,387031-264010i,4+i,5+4i,299352+9845i)$.
All six norms are prime and pairwise distinct. The combined
$(\text{modulus},\sqrt{-1},F)$ triples are $(21025,18543,12121)$ at the
corner and $(485809,178564,199939)$ at the edge. Lean checks that both
physical residuals are nonzero and divisible by $(5\cdot29\cdot17\cdot41)^2$.
The program reconstructs the nine distinct positive squares, checks the
eight line sums, and finds four differing from $3e^2$. The norm of $R$
exceeds the necessary bound below. A second control passes $p,s,t$ and is
rejected at $q$.

## Exhaustive Lean exclusion with four fixed norms

`localized_fibre` excludes $(p,q,s,t)=(73,89,17,41)$ for every Gaussian
orientation and arbitrary $R,U$ of fresh odd prime norms with the given
row types and signs. The proof uses the projections at $r,u$ to obtain
$r^4\le mn u^2$ and $u^4\le mr$, with $m=pq$ and $n=st$. Consequently
$r^7\le m^3 n^2$, which here gives $r\le280$.

For $G=P Q\bar R$, the projections at $s,t$ give $s^2,t^2\mid\Re(G^2)$.
Primitiveness puts each prime square wholly on one of the two factors
$L_\pm=\Re G\pm\Im G$. Both are nonzero by oddness of the norm, and
$L_+^2+L_-^2=2mr$ bounds their absolute values below $2000$. Thus the
one divisible by $1681$ is $\pm1681$, and the other is $289k$ with
$-6\le k\le6$. Lean checks all 13 residues and rules out divisibility of
$1681^2+(289k)^2$ by $6497$. This proof covers the full localized range
without invoking the Python scan.

## Exact recovery of both missing blocks

For fixed $P,Q,S,T$ and normalized phases $z,w$ of $R,U$, the four
projection words have the form $Azw,Bw,Cz\bar w,Dz$. Set
$F_0=-\bar C\bar z-Az-B$. The sum equation gives
$\Im(wF_0)=0$. The difference equation gives
$\Im(w(Az-B))=\Im(Dz)$. On the unit circle these imply

$$
\Im(\overline{F_0}(Az-B))^2-\|F_0\|\Im(Dz)^2=0 ,
$$

where $\|F_0\|=F_0\overline{F_0}$. Lean proves the corresponding integer
identity in `section_needed`. The program factors the homogeneous section
after parametrizing the circle and tests $z=-1$ separately. For rational
directions it recovers the fourth powers of both blocks and evaluates the
two original equations. The board check takes exact square roots of all
nine entries, checks positivity and distinctness, and evaluates all eight
sums from the measured offsets.

| $(P,Q)$ with $S=4+i,T=5+4i$ | Positive noncolliding real branches | Rational directions |
|---|---:|---:|
| $(8+3i,8+5i)$ | 6 | 0 |
| $(8+3i,8-5i)$ | 4 | 0 |
| $(7+2i,8+5i)$ | 6 | 0 |

The three irreducible degree-eight factorizations and real root isolations
are program results. A reconstruction control uses signed exponents
$(-3,-1,-2,1,-1,2)$ on $3+2i$, where negative means a power of its conjugate.
The program recovers $R^4=-239+28560i$ and $U^4=-239-28560i$. The control has
nine positive square entries, three distinct values, and all eight sums
equal to $57014891324642398316403$. Lean checks the board and its square roots.

## Reproduction

From the experiment directory with the
existing control and shared compute slot active, run each slice separately.

```sh
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessSixPrimeMixedDouble.py section
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessSixPrimeMixedDouble.py inverse 16
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessSixPrimeMixedDouble.py local
lake build +MagicSquareResearch.WitnessSixPrimeMixedDouble
```

`WitnessSixPrimeMixedDoubleSearch.log` contains the program output.
`WitnessSixPrimeMixedDoubleLean.log` records the Lean check and axiom audits.
