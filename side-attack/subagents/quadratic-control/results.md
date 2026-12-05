# Magic squares of squares over number fields

## Quartic example [proved]

In the totally real field `K = Q(sqrt(17), sqrt(321))`, a root matrix is
```text
23     sqrt(17)     27
25   5 sqrt(17)     15
11   7 sqrt(17)     sqrt(321)
```
Its entrywise square is
```text
529   17  729
625  425  225
121  833  321
```
The three row sums, three column sums, and two diagonal sums are
`(1275, 1275, 1275, 1275, 1275, 1275, 1275, 1275)`. The entries
are distinct positive integers, so they are positive in every embedding.
The independent square classes of 17 and 321 give degree 4.

Precisely the rational square classes 1, 17, 321 and 5457 become squares
in K. In particular 3 remains nonsquare, and ordering and total
positivity still hold. Odd rational valuations can become even at
ramified primes. For example, 17 and 321 are both squarefree integers
with odd prime valuations in Q and are squares in K.

The ring of integers of K is also nonfactorial. In the subfield
`F = Q(sqrt(321))`, put `omega = (1 + sqrt(321))/2`.
The minimal polynomial of omega is `X^2 - X - 80`, so 2 splits into
two prime ideals of norm 2. The element `8 + omega` has norm -8 and is
divisible by exactly one of them, P, so `P^3 = (8 + omega)`.
Principality of P would give an element of norm ±2. Writing it as
`(a + b sqrt(321))/2`, the equation with norm +2 is impossible
modulo 3. For norm -2 use the unit `epsilon = 215 + 12 sqrt(321)` of
norm 1. Multiplication by a power of epsilon makes both real absolute
values at most `sqrt(2 epsilon) < 30`, by placing the first absolute
value in `[sqrt(2/epsilon), sqrt(2 epsilon))`. It follows that
`|b| < 60/sqrt(321) < 4`. For `|b| = 0,1,2,3`, the values
`321 b^2 - 8` are -8, 313, 1276, 2881, none square. Thus P has order
3. If its extension to K were principal, taking the relative ideal
norm would make `P^2` principal, which is impossible.

## Orthogonal quaternion curve [proved]

For quaternion coordinates `(w:x:y:z)`, put
`W=w^2, X=x^2, Y=y^2, Z=z^2`, `s=W+Y, t=X+Z, p=W-Y, q=X-Z`, and
`n=s+t`. The usual quaternion matrix numerator is
```text
p+q          2(xy-wz)     2(xz+wy)
2(xy+wz)     s-t          2(yz-wx)
2(xz-wy)     2(yz+wx)     p-q
```
The numerator times its transpose is `n^2 I`. Where `n != 0`,
dividing by n gives the rotation matrix. The two diagonal sums of
squares minus `n^2` are respectively
`2(p^2+q^2-2st)` and `2((s-t)^2-p^2-q^2)`.
Consequently the projective curve is given by
```text
p^2 + q^2 = 2st
s^2 - 4st + t^2 = 0.
```
Its geometric components are the inverse images under coordinate
squaring of the smooth conics
`s = k t, p^2 + q^2 = 2k t^2`, with `k = 2 ± sqrt(3)`.
Each conic meets the four coordinate hyperplanes twice transversely.
For example `W=0` forces `p=-s=-kt` and
`q^2=(2k-k^2)t^2`, while `X=0` forces `q=-t` and
`p^2=(2k-1)t^2`. The other two cases exchange the signs. The eight
points are distinct. Two zeros in the same pair force all coordinates
to vanish, and two in different pairs would give
`s^2+t^2=2st` in addition to `s^2+t^2=4st`, again impossible.
The three square classes `W/Z, X/Z, Y/Z` are independent by their
valuations at the distinct zeros of W, X, and Y. Each component is
therefore a connected degree-8 cover of its conic. The cover is
smooth, with four points of ramification index 2 above each of the
eight branch points. Riemann–Hurwitz gives `2g-2=-16+32`, so each
component has genus 9.

The components meet at the 16 points above
`s=t=0, p^2+q^2=0`. These are ordinary nodes. Coordinate squaring is
étale there and the two linear sections have distinct tangents on the
smooth surface `p^2+q^2=2st`. They all lie outside the rotation chart.

### Local obstruction over Q(sqrt(3)) [proved]

Any orthogonal root matrix M of a magic square with nonzero centre
satisfies `MM^T=N I` and `N=3 e^2` where e is its central entry.
The determinant makes `N=(det(M)/N)^2`, forcing sqrt(3) into the field.
Thus Q(sqrt(3)) is the only possible quadratic field.

Divide M by e and move the middle index to the end of both rows and
columns. The matrix has block form
```text
A     c
r^T   1
```
with column vectors `c=(x,y)`, `r=(u,v)) and
`x^2+y^2=u^2+v^2=2`. Let J act as `J(x,y)=(-y,x)).
Orthogonality gives `Ar=-c`, `A^Tc=-r), and `A Jr=lambda Jc`
with `lambda^2=3`. Therefore
`A=(-c r^T + lambda (Jc)(Jr)^T)/2`.
The main diagonal condition says `A11^2+A22^2=2`, which simplifies
to `2(x^2-1)(u^2-1)=lambda xyuv`.

In the completion at `pi=sqrt(3)` the residue field is F3. The four
roots x, y, u, v are integral, since a negative valuation in either
pair could cancel only if -1 were square in F3. Reducing the two
norm equations shows that all four roots are units with squares
congruent to 1 modulo pi. The last displayed equation then has left
valuation at least 2 and right valuation 1. There are no local
points with `n != 0`. At `n=0` the projective boundary already
requires `p^2+q^2=0` with `p,q` not both zero, which is also
impossible locally. This rules out quaternion points at every height.

### Totally real octic orthogonal example [proved]

Put `r=sqrt(3)`, `a=19+10r`, `b=33+16r`, and use the quaternion
`(sqrt(a), 1, 7+4r, sqrt(b))`. It is defined over the totally real
field `L=Q(r,sqrt(a),sqrt(b))`. Both a and b are totally positive.
Their norms are 61 and 321, so a, b and ab are nonsquares over Q(r)
and `[L:Q]=8`. Put
```text
A = 23632 + 13640r
B = 14224 + 8200r
C = 4816  + 2760r
T = 8(7+4r)sqrt(ab).
```
The nine squared quaternion-matrix entries are
```text
A      C-T    B+T
C+T    B      A-T
B-T    A+T    C
```
The three row sums, three column sums, and two diagonal sums are
`(3B, 3B, 3B, 3B, 3B, 3B, 3B, 3B)`, with
`3B=42672+24600r=(150+82r)^2`.
The constants A, B and C are nonzero and distinct in Q(r), and T is
outside Q(r), which also proves all nine entries nonzero and distinct.
They are totally positive as nonzero squares in L.

## Search methods [computed]

- `search.cpp` uses nonzero roots `u+v*omega` up to overall sign,
  with `|u|,|v|<=H` in the integral basis. It enumerates distinct
  endpoint squares with a mean inside the square set, then checks
  the offsets `a,b,a+b,b-a` for every square centre. The lexicographic
  sign normalization of offsets allows independent choices for the
  two corner directions. Distinctness requires four nonzero offset
  classes. The congruence filter is a necessary condition modulo 23.
- `rational_entries.cpp` uses all positive integer entries with
  centre at most 50,000, compares all relevant square classes, and
  gives the quartic example. Scaling clears denominators in rational
  boards, though this can take them beyond the centre bound.
- `signed_entries.cpp` uses signed integer squares with the centre
  normalized positive and its root at most 200,000. Positive endpoint
  pairs come from Pythagorean triples. A pair with one negative entry
  satisfies `x^2-y^2=2e^2`, so e is even and the pairs correspond
  to factorizations `uv=e^2/2` with `u<v`.
- `integer_cliques.cpp` enumerates primitive positive endpoint AP
  pairs from Pythagorean legs `p^2-q^2,2pq`, then their multiples.
  It stores each edge only at its smaller endpoint, in contiguous
  sorted adjacency lists, and intersects forward neighborhoods. At
  2,000,000 it reproduces 21,034 triangles. At 50,000,000 it gives
  100,566,046 edges, 532,019 triangles, 918 primitive triangles and
  zero four-cliques.
- `orthogonal_points.py` enumerates conic slopes over Q(sqrt(3)).
  It checks the span of the three coordinate square classes in the
  square-class group and applies an exact test of nine distinct
  nonzero entries. The omitted slope infinity has one of p, q zero
  and produces repeated squares.

`verify.py` checks the two examples and the quaternion equations
with exact SymPy arithmetic.
