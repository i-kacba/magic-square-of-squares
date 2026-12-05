# Global exclusions for the edge 24/25

The classes `[2,13,37,962]` and `[539682,1887,143,2]` cannot occur on the
open six-square lift. The argument uses one square class at three places.
It has no rational height bound and uses no Mordell–Weil generators,
rank computation, or database input.

## Equations

Write the split abscissa in lowest terms as $t=m/n$, with $n>0$ and
$49n<m<5049n$. The conditions on the four factors are
$$
(F_0,F_1,F_2,F_3)=(5049n-m,\ m+2499n,\ m+99n,\ m-49n),
\qquad F_i=c_i k_i^2.
$$
Use the ordinate $Y$ with $Y^2=nm(m+51n)(m+4851n)$.
The existing sieve tests `testA`, `testB`, and `testC` at $Y$.
For these two choices of $c$, the product $P=F_0F_1F_2F_3$ is a
nonzero square. Multiplying each test at $Y$ by the same test at
$-Y$ gives $Y^2P$, $4Y^2P$, and $4Y^2P$, respectively.
Since $Y\ne 0$, the three tests at $-Y$ are necessary as well.

The point $(m/n,Y/n^2)$ on $y^2=x(x+51)(x+4851)$ yields a positive
squarefree class $d$ with $m/n=dq^2$ by the integral Kummer
descent in [Descent195Classes.lean](../lean/MagicSquareResearch/Descent195Classes.lean). It gives
$d\mid247401$ and a primitive solution to
$$
W^2=dR^4+4902R^2S^2+(247401/d)S^4.
$$
In particular, $d\mid3927=3\cdot7\cdot11\cdot17$.
Modulo 81 either $R$ or $S$ is a unit. The certificate checks both
normalized charts for every positive divisor of 3927 and rules out
every class whose square characters at 19 and 29 differ.

The same $d$ makes the following integers squares
$$
d mn=(dnq)^2,\qquad
d(m+51n)(m+4851n)=\left(\frac{Y}{nq}\right)^2.
$$
The checks at 19 and 29 use these squares along with the cubic,
the four squares $c_i F_i$, and the tests at both $Y$ and $-Y$.
Both checks allow either $m$ or $n$ to vanish modulo the prime,
and both exclude the pair $(0,0)$ by coprimality.

| Factor classes | Character at 19 | Character at 29 |
| --- | --- | --- |
| `[2,13,37,962]` | Square | Nonsquare |
| `[539682,1887,143,2]` | Nonsquare | Square |

Neither prime divides $d$. In either row the required characters
contradict the primitive quartic.

## Formal scope

- [EdgeFourGlobalLocal.lean](../lean/MagicSquareResearch/EdgeFourGlobalLocal.lean) checks the finite
  tables in the kernel and transfers the constraints from integral data.
- [EdgeFourGlobal.lean](../lean/MagicSquareResearch/EdgeFourGlobal.lean) gives `no_open_cover` and
  `open_cover_has_one_of_two_classes`. The open interval supplies
  $P\ne0$, which is needed when transferring the tests to $-Y$.
- [EdgeFourGlobalLift.lean](../lean/MagicSquareResearch/EdgeFourGlobalLift.lean) gives the bridge from
  `SixSquares` to the two classes, retaining the strict inequalities
  throughout denominator clearing and the existing sieve. It also
  retains the equation recovering the input lift coordinate $v^2$.
  The proof uses the shared `lifted_ordinates` and
  `tuple_from_factorization` lemmas from the existing sieve.
- The two remaining classes are `[15,42,2,35]` and `[935,238,22,35]`.
  The existing repeated-cell controls have $t=189$ and $t=1309$,
  respectively, and both recover $v^2=576$. Whether either cover has
  another point satisfying all the lift conditions remains open.

Kernel logs are in [local](../evidence/logs/EdgeFourGlobalLocal.lean.log),
[global](../evidence/logs/EdgeFourGlobal.lean.log), and [lift](../evidence/logs/EdgeFourGlobalLift.lean.log).
