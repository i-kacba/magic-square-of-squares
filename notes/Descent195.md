# An independent 2-isogeny descent for 195a5

The minimal model in `MagicSquareCorner.Cremona195` becomes
`E: y²=x(x−1)(x−625)` under `x=4X+209`, `y=8Y+4X`. Its
2-isogenous curve, after scaling by `(x',y')=(4z,8w)`, is
`E': w²=z(z+144)(z+169)`. The models are nonsingular because their three
cubic roots are distinct.

## Squareclasses and local certificates

For `y²=x³+a*x²+b*x` with integer coefficients, the Kummer map sends a
point with `x≠0` to `[x]` in `ℚ*/ℚ*²`, sends `(0,0)` to `[b]` and
sends the identity to `[1]`. A signed squarefree representative `d`
of an image class divides `b` and satisfies
```text
n² = d*r⁴ + a*r²*s² + (b/d)*s⁴,   r,s,n ∈ ℤ, gcd(r,s)=1.
```
For a point with nonzero abscissa, the reduced denominator of `x` is a
square because the denominator of the monic cubic at `x` is
`den(x)³=den(y)²`. Split the numerator into a signed squarefree part
and a square to write `x=d*(r/s)²` with `gcd(d*r,s)=1`. Substitution
gives the quartic with the rational ordinate `n=y*s³/(d*r)`.
Since `d*n²` is integral and `d` is squarefree, `n` is integral.
Now `d | b*s⁴`, hence `d | b`. The two exceptional Kummer values
are trivial for both models, since both constant coefficients `b`
are squares. [Silverman–Tate, Rational Points on Elliptic Curves, Chapter III](https://doi.org/10.1007/978-3-319-18588-0_3)

- On `E`, the cubic is negative for `x<0` and `b=625`, so only
  `d=1,5` are possible. For `d=5` the right side is
  `2*r⁴+r²*s²+2*s⁴` mod 3. It is 2 whenever one of `r,s` is a unit.
- On `E'`, `b=24336=156²` has prime support `{2,3,13}`. For
  `d=±3,±13`, the pair `(d,b/d)` is `(2,3)` or `(3,2)`
  modulo 5, and `a=3` modulo 5. If exactly one of `r,s` is a unit,
  the residue is 2 or 3. If both are units, their fourth powers are 1
  and `r²*s²=±1`, again giving 2 or 3.
- For even `d` on `E'`, `d=2 mod 4`, `b/d=8 mod 16`, and
  `a=9 mod 16`. For `r,s` odd the residue is 3 or 7 mod 8.
  For `r` odd and `s` even it is 2 mod 4. For `r` even and
  `s` odd it is 8 or 12 mod 16. These are nonsquares.

Exactly `{1}` survives on `E`, and exactly `{1,−1,39,−39}`
survives on `E'`. On `E'` these classes occur at infinity,
`(-144,0)`, `(156,3900)` and `(-156,156)` respectively.
The 2-isogeny rank formula gives
`2^rank = |α(E)|*|α(E')|/4 = 1`.
It follows from Mordell–Weil and the identification of the Kummer kernels
with the images of the dual isogenies. [Silverman–Tate, Chapter III](https://doi.org/10.1007/978-3-319-18588-0_3)

## Direct descent at 2

The same local certificate also gives an elementary proof that avoids the rank
formula and the torsion theorem. Write
`F(x)=x(x−1)(x−625)` and
`D(x)=(x²−625)²/(4 F(x))`. Only nonzero ordinates are under consideration,
so none of the three factors of `F` vanishes.

**Choose three square factors.** First `x=s²` by the certificate for
`E`. As `s≠0`, set `z=(x−313+y/s)/2`, `w=sz`. The two roots
of `Z²−(x−313)Z+24336` are `(x−313±y/s)/2`, so `z≠0`,
`(z,w)∈E'`, and
```text
x = z + 313 + 24336/z,
x−1 = (z+156)²/z,    x−625 = (z−156)²/z.
```
Thus both differences have the class `d=[z]∈{1,−1,39,−39}`.
For each class, the following choice of `u` makes `u,u−1,u−625`
nonzero squares.

| `d` | `u` | `u−1` | `u−625` |
| --- | --- | --- | --- |
| 1 | `x` | `x−1` | `x−625` |
| −1 | `625/x` | `−(x−625)/x` | `−625(x−1)/x` |
| −39 | `(x−625)/(x−1)` | `−624/(x−1)` | `−624x/(x−1)` |
| 39 | `625(x−1)/(x−625)` | `624x/(x−625)` | `625·624/(x−625)` |

Here `624=39·4²` and `625=25²`. Substitution in `D` shows
`D(u)=D(x)` for all four choices.

**Halve a point with three square factors.** Given an abscissa `x`
with all three factors nonzero squares, pick `y` with `y²=F(x)`
and form `z,w` as above. Now `z=t²` for
`t=(z+156)/sqrt(x−1)≠0`. Set `h=(4z+626+4w/t)/2`. It solves
`h²−(4z+626)h+625=0` since the discriminant is
`16(z+144)(z+169)=16(w/t)²`. In particular `h≠0`,
`F(h)=(2th)²≠0` and `z=(h−626+625/h)/4`.
The identity
```text
z + 313 + 24336/z = (h²−625)²/(4 F(h))
```
gives `D(h)=x`. Apply the preceding choice of representative to
`h` and use invariance of `D`. This produces an abscissa `u`
whose three factors are nonzero squares with `D(u)=x`.

**Strict decrease at 2.** For an abscissa `u` with three nonzero
square factors, put `k=v₂(u)`. If `k<0` the three factors have
valuation `k` and `v₂(u²−625)=2k`. Thus `v₂(D(u))=k−2`.
If `k≥0`, write `u=r²/s²` with coprime integers `r,s` and
odd `s`. Any square in the localisation at 2 reduces to 0 or 1
modulo 4. Since `u−1` is a square, `r` is odd. Hence
`u≡1 mod 8`, so both `u−1` and `u−625` have even valuation
at least 4. The identities `u−25=(u−1)−24` and
`u+25=(u−1)+26` give valuations 3 and 1, respectively. Therefore
`v₂(D(u))=8−2−v₂(u−1)−v₂(u−625)≤−2`.
In both cases `max(0,−v₂(D(u)))>max(0,−v₂(u))`. Halving strictly
decreases this nonnegative integer on the set of abscissae with three
nonzero square factors. Such a set must be empty. The choice of
representative then excludes every rational point of nonzero ordinate
on `E`, which proves the desired statement on the minimal model.

## Independent classical torsion check

The points over the good primes 7 and 11 give group orders 8 and 8.
The roots give three affine points at each prime. The abscissae with
nonzero square ordinates are 5, 6 over 7 and 6, 7 over 11, and there is
one point at infinity. Prime-to-residue-characteristic torsion injects
under good reduction, so the rational torsion order divides 8.
[Silverman, The Arithmetic of Elliptic Curves, VII.3, Proposition 3.1(b)](https://doi.org/10.1007/978-0-387-09494-6)

If a point has order four, evaluating the difference between the cubic
and the square of its tangent line at each cubic root shows that the
abscissa of its double minus each root is a rational square. At either
of the lower roots `0,1`, one of those differences is negative.
At the top root 625 the difference from 1 is 624. A rational square
root of an integer is integral, and `24²<624<25²`.
Thus the torsion is exactly the identity and the three points with
`y=0`. Rank zero therefore implies `MagicSquareCorner.Cremona195`.

## Lean verification

The theorem `MagicSquareDescent195.cremona195 : MagicSquareCorner.Cremona195`
formalizes the direct descent at 2. `quartic_of_point` extracts the
squarefree class, `original_class` and `dual_classes` certify the lists,
`split_representative` and `split_halves` give the coordinate
constructions, and `dup_valuation` gives the strict inequality used by
`Nat.find`. The final file also checks
`MagicSquareCorner.grid_corner_numerators cremona195`.
Lean 4.33.1 reports only `propext`, `Classical.choice`, and `Quot.sound`
for the final theorem. [Lean proof](../lean/MagicSquareResearch/Descent195Halving.lean) · [Kernel audit](../evidence/logs/Descent195Halving.lean.log)

