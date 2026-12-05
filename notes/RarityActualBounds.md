# Unconditional bounds for actual four-slot boards

Let $X_e$ count primitive magic squares of nine distinct positive integer
squares at center $e^2$, up to the eight board symmetries. Primitivity means
that the nine roots have gcd one. Take the positive absolute corner steps
$a,b$ in the arithmetic normal form. Each $d$ in
$\{a,b,a+b,|a-b|\}$ gives an opposite pair $e^2\pm d$ of squares.
Write $\operatorname{sf}(d)$ for the positive squarefree part of $d$.

For completed boards up to center root $E$, write $N_k(E)$ for the count with at least $k$ primitive lines among the eight progressions of the additive array. Section 8 proves $N_k(E)\ll E^{3/\sqrt{64\cdot2^{k-1}}}(\log(2E))^{12}$ for $1\le k\le8$. The unramified cover away from the nodes has degree $2^{k-1}$, and the height of a lifted board is $O(E)$. The proof also covers fixed relative square classes of the line contents. At $k=8$ the exponent is $3/(64\sqrt2)$. The arithmetic estimates below also count incomplete configurations. [Proof and dependencies](../paper/Manuscript.tex) · [Note 9 and its sources](Literature.md)

For $E\ge2$ the following estimates hold.

1. $\displaystyle \sum_{E\le e<2E} X_e\ll E(\log E)^3$.
2. For $1\le N_1,N_2\le 4E^2$, the number of such boards in the same range
   whose corner steps can be labeled with
   $\operatorname{sf}(a)\le N_1$, $\operatorname{sf}(b)\le N_2$ is
   $\displaystyle \ll_\epsilon E^{1/2+\epsilon}(N_1N_2)^{1/4}$ for every
   $\epsilon>0$.
3. If both triples of points on the two congruent-number curves span
   rank two modulo torsion, the count is $\displaystyle
   \ll_\epsilon E^{9/14+\epsilon}$ for every $\epsilon>0$.

These arithmetic estimates count pairs of corner offsets before imposing the two remaining square-pair conditions. For completed boards, the determinant argument in §8 gives the stronger uniform bound $O(E^{3/8}(\log(2E))^{12})$, independently of the axis ranks. The geometric normal form,
the Gaussian offset count and the two rank thresholds are inputs. The
multiplicative majorant with primitivity and the count with simultaneous
squarefree constraints are the new arguments here. [RarityModel](RarityModel.md)
· [Manuscript, §§3 and 8](../paper/Manuscript.tex) · [CubeTransfer](CubeTransfer.md)
· [Literature](Literature.md)

Counting completed boards over one squarefree step class gives a sharper result on the rank-two stratum. For class $n$, at most $C^{1+3r_n}$ primitive boards occur at any height, where $r_n=\operatorname{rank}E_n(\mathbb Q)$. Each contributing class has $r_n\ge2$. Smith's exponential moment bound together with his estimate on the number of such twists gives
\[
 \#\{\text{primitive boards with some step class }\le Y\}
 \ll Y\exp(-c\sqrt{\log\log\log Y})
\]
for all sufficiently large $Y$ and some absolute $c>0$. Thus $o(E^{2/7})$ boards with $e\le E$ have at least one rank-two axis. If that axis has exactly $j\ge1$ odd primes in the class, the count is $O_j((E^{1/14}/\log(2E))^j)$, since each prime is $O(E^{1/14})$ and $r_n\le2j$. For $j=1$ the axis automatically has rank two on a board. [Proof, §8](../paper/Manuscript.pdf)

## A multiplicative majorant for the actual count

For a positive offset $d$ let $v>u>0$ be the roots of $e^2+d$ and
$e^2-d$. The integer legs $U=(v+u)/2$, $V=(v-u)/2$ obey
$U^2+V^2=e^2$ and $d=2UV$. In a primitive board $e$ has only prime
divisors $p\equiv1\bmod4$, as established in the center-support argument.
Write $p=\pi_p\bar\pi_p$ in $\mathbb Z[i]$. At $p^k\parallel e$ a
Gaussian factorization of $U+iV$, up to a unit, has exponents $k+j_p$
and $k-j_p$ on $\pi_p,\bar\pi_p$, with $-k\le j_p\le k$.
Each absolute offset corresponds to the two vectors $j,-j$. Indeed its
positive endpoint roots determine $U,V$, and signed permutations of
$U,V$ amount to units and conjugation. The excluded zero offset
corresponds to the zero vector.

For $p\mid e$, the condition $p^2\mid d$ is equivalent to
$p\mid U,V$. If $p^2\mid d$ then one leg vanishes modulo $p$ and
$U^2+V^2=e^2$ forces the other to vanish. The converse follows from
$d=2UV$. Divisibility by $p$ of the Gaussian integer means
$|j_p|<k$. For the two corner steps, at least one of the two indices must
therefore be extreme at every $p\mid e$. Otherwise $p^2$ divides both
steps and $p$ divides all nine roots. The number of ordered exponent
pairs allowed at $p^k$ is $(2k+1)^2-(2k-1)^2=8k$.

Define $F(1)=1$ and let $F$ be multiplicative, with $F(p^k)=8k$ for
split primes and $F(p^k)=0$ otherwise, for $k\ge1$. Each physical board
has two distinct nonzero corner offsets and gives eight distinct ordered
exponent pairs, by the two conjugations and the swap. Conversely the
pair determines the two absolute corner steps, hence at most one board
orbit by the normal form. Thus $X_e\le F(e)/8$.

Let $\chi=\chi_{-4}$ and put $x=p^{-s}$ in each local Euler factor.
For $\Re s>1$,
\[
 \sum_{n\ge1}F(n)n^{-s}=\zeta(s)^4 L(s,\chi)^4 H(s).
\]
The local factors of $H$ are
\[
 (1+6x+x^2)(1-x)^6 \quad(p\equiv1\bmod4),\qquad
 (1-x^2)^4\quad(p\equiv3\bmod4),\qquad
 (1-x)^4\quad(p=2).
\]
The split factor follows from $1+8\sum_{k\ge1}kx^k=(1+6x+x^2)/(1-x)^2$.
All the odd-prime factors have zero linear coefficient, so the Dirichlet
coefficients of $H$ are absolutely summable with weight $n^{-\sigma}$
for every $\sigma>1/2$, and $H(1)>0$.

An elementary convolution yields the main term of this majorant.
Put $A(n)=\sum_{d\mid n}\chi(d)$ and $c=\pi/4$. Jacobi's two-square
formula and the unit-square count in a disk give
$\sum_{n\le x}A(n)=cx+O(\sqrt x)$. Partial summation gives, for fixed
$j\ge0$,
\[
 \sum_{n\le x}\frac{A(n)}n\bigl(\log(x/n)\bigr)^j
 =\frac{c}{j+1}(\log x)^{j+1}+O((1+\log x)^j).
\]
The summatory function of $A*A$ is $c^2x\log x+O(x)$ by this formula
with $j=0$ and $\sum_{n\le x}A(n)n^{-1/2}=O(\sqrt x)$.
Convolving twice more and applying the displayed partial summation to
the main term and error gives
$\sum_{n\le x}A^{*4}(n)=c^4x(\log x)^3/6+O(x(1+\log x)^2)$.
Convolution with the coefficients of $H$ then gives
\[
 \sum_{n\le x}F(n)=\frac{c^4 H(1)}{6}\,x(\log x)^3
                      +O(x(1+\log x)^2).
\]
For this last step the absolute sums of the coefficients of $H$ with
weights $n^{-1}(1+\log n)^j$ are finite, and the tail of the sum with
weight $n^{-1}$ is $O(x^{-1/4})$ by absolute convergence at $3/4$.
Taking the difference across the dyadic interval bounds the board count
by $(c^4H(1)/48)E(\log E)^3+O(E(\log E)^2)$.

## Primitive triangle shapes with a squarefree constraint

Put $g=\gcd(u,e,v)=\gcd(U,V)$ for an opposite pair. The equality holds
because all these roots and $e$ are odd and the change between the
legs and endpoint roots has determinant two. Euclid's parametrization,
up to the order of the legs, gives
\[
 e=g h,\qquad h=r^2+s^2,\qquad d=4g^2rs(r-s)(r+s),
 \qquad r>s\ge1,\quad \gcd(r,s)=1,\quad r\not\equiv s\bmod2 .
\]
Call $(r,s)$ the primitive triangle shape. The four positive factors
$r,s,r-s,r+s$ are pairwise coprime. Their squarefree parts multiply
to $\operatorname{sf}(d)$. The product of the two smallest squarefree
parts is at most $\sqrt{\operatorname{sf}(d)}$.

Let $P_t(H,N)$ count such shapes with $h\le H$,
$\operatorname{sf}(rs(r-s)(r+s))\le N$, and $t\mid h$. We use odd $t$.
For any $\epsilon>0$,
\[
 P_1(H,N)\ll H^{1/2}N^{1/4}\log(2N),\qquad
 P_t(H,N)\ll_\epsilon t^\epsilon\log(2N)
     \left(N^{1/2}+\frac{H^{1/2}N^{1/4}}{t}\right).
\]
To prove both bounds, choose a pair of forms from the six possibilities
and write its values as $A x^2,B y^2$, where $A,B$ are squarefree and
$AB\le\sqrt N$. The two forms are independent and coprime, so each
$(x,y)$ maps to at most one shape and $\gcd(x,y)=1$. They give the
bounds $1\le x\le X\ll H^{1/4}/\sqrt A$ and
$1\le y\le Y\ll H^{1/4}/\sqrt B$. The box count $XY$ suffices for
$P_1$.

For $t\mid h$, each prime $p\mid t$ is odd and none of the four forms
vanishes modulo $p$. For $r,s$ this follows from coprimality. For
$r\pm s$ it follows by substituting $r=\mp s$ into $r^2+s^2$.
Thus $A,B,x,y$ are units modulo $t$. For each $p^k\parallel t$ the
ratio $z=r/s$ solves $z^2=-1\bmod p^k$, with at most two solutions.
If $L_1,L_2$ are the chosen forms, then for each such $z$ the slope
$\lambda=x/y$ obeys
\[
 \lambda^2=\frac{B}{A}\frac{L_1(z,1)}{L_2(z,1)}\pmod{p^k}.
\]
The right side is a unit. Each of the two square-root congruences has
at most two roots because $p$ is odd and all roots are simple modulo
$p$. The Chinese remainder theorem gives at most $4^{\omega(t)}$
slope classes modulo $t$.

Within one class $x\equiv\lambda y\bmod t$, distinct positive primitive
vectors have distinct slopes. Order them by slope. Triangles joining
the origin to each successive pair have disjoint interiors and area
at least $t/2$, since each nonzero determinant is a multiple of $t$.
They all lie in the same rectangle of area $XY$. Its count is therefore
at most $1+2XY/t$. Now
$\sum_{AB\le\sqrt N}1\ll N^{1/2}\log(2N)$ and
$\sum_{AB\le\sqrt N}(AB)^{-1/2}\ll N^{1/4}\log(2N)$ by summing
over the product and using the divisor bound in mean. Finally
$4^{\omega(t)}\ll_\epsilon t^\epsilon$. This proves both estimates.

## Combining both squarefree constraints

Label the two corners by the two bounds $N_1,N_2$, overcounting if both
labelings qualify. Let $g_i$ be their root gcds and $h_i=e/g_i$.
The square of $\gcd(g_1,g_2)$ divides both corner steps, and the gcd
itself divides $e$. Such a divisor divides every root of the board
by the normal form. Thus $\gcd(g_1,g_2)=1$, so
\[
 t=\gcd(h_1,h_2)=e/(g_1g_2),\qquad h_1h_2=e t,\qquad
 e=\operatorname{lcm}(h_1,h_2).
\]
The two shapes therefore determine the center and both offsets.
In particular $t$ is odd. Group the boards into dyadic boxes
$h_i\asymp H_i$, $t\asymp T$ with $H_1H_2\asymp ET$.
The number of boxes and any divisor bound for an integer $\ll E^2$
can be absorbed in $E^\epsilon$, with the individual exponents chosen
sufficiently small.

In a fixed box we can first choose shape $1$ in at most
$P_1(2H_1,N_1)$ ways. Then $t$ is one of the divisors of $h_1$ in
its dyadic range and the second shape has at most $P_t(2H_2,N_2)$
choices. We can also start with shape $2$. Taking the lesser of the
two estimates, and using the geometric mean on their $N_i^{1/2}$
terms, gives a bound $\ll_\epsilon E^\epsilon(U+V)$, where
\[
 U=E^{1/2}(N_1N_2)^{1/4}T^{-1/2},\qquad
 V=(ET)^{1/4}(N_1N_2)^{3/8}.
\]
Indeed the common term is proportional to
$(H_1H_2)^{1/2}(N_1N_2)^{1/4}/T$ and the other terms are proportional
to $H_i^{1/2}N_i^{1/4} N_{3-i}^{1/2}$.

Alternatively, on axis $i$ there are $\ll E/H_i$ choices of $g_i$.
With one shape and its $g_i$, the center and that offset are fixed.
The other offset has at most $|\mathcal D(e)|\ll_\epsilon E^\epsilon$
possibilities by the Gaussian factorization. Taking the geometric mean
of the two resulting bounds gives $\ll_\epsilon E^\epsilon W$ with
\[
 W=E^{3/4}(N_1N_2)^{1/8}T^{-1/4}.
\]
Now $\min(W,U+V)\le U+\sqrt{VW}$, while
$\sqrt{VW}=E^{1/2}(N_1N_2)^{1/4}$ and $T\ge1$. Summing the boxes
gives the claimed bound with simultaneous squarefree constraints.

## Application to two rank-two axes

The seventh-power height theorem holds on each axis for the squarefree
part $n$ of its parallel step, with
$K_n=\sqrt{(b_n+1)^2+b_n^2}$ and $b_n=4n(6/\gcd(6,n))^2$.
Since $K_n>4n$, a rank-two triple requires $n\ll E^{2/7}$ on
$E\le e<2E$. With both triples of rank two use $N_1,N_2\ll E^{2/7}$.
The count of corner pairs has exponent $1/2+(2/7+2/7)/4=9/14$.
Every odd prime factor of either $n_i$ also satisfies
$p^2+1<2(2e^2)^{1/14}$ by the second-minimum corollary. When both
squarefree parts have at most three odd prime factors each, one may
use $N_1,N_2\ll E^{3/14}$, giving exponent $17/28$ for the corner pairs.
[CubeTransfer, height thresholds](CubeTransfer.md) · [Manuscript, §§3 and 8](../paper/Manuscript.tex)

If $19$ divides
$\gcd(a,b)$, the shared-prime proposition supplies exponent $38/3$
in both height thresholds, giving $11/19$ for the count.
[CubeTransfer, shared-prime criterion](CubeTransfer.md)

The existing rank-two support theorem bounds $\gcd(a,b)$ by
$O((\log E)^4)$, since $\gcd(a,b)\mid S_D$ and $K_n\ge4$ in that
theorem. At primes of the center, primitivity gives the exact
condition $\gcd(e,a,b)=1$. The complementary divisor $t=\gcd(h_1,h_2)$
then combines the two sparse families. The power saving applies to
boards with two rank-two axes. The unrestricted estimate also covers
boards with a rank-three axis. A height cutoff would require a
dyadic bound that tends to zero.
[CubeTransfer, support theorem](CubeTransfer.md)
· [Literature, rank lower bounds and offset-density heuristic](Literature.md)
