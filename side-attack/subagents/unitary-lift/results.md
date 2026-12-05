# Unitary (Jarlskog) lift of a 3x3 magic square of squares

Scratch: this directory. Tags: [proved] = exact symbolic identity or short
argument, [computed] = checked on data, [sketch], [speculative].

Notation: roots `x_ij`, entries `x_ij^2 = m + i a + j b` in the layout of the
brief, `m = e^2`, `S = 3e^2`. For a cell `c` let the complementary rectangle
have diagonal products `R1`, `R2`. `P1 = x11 x33`, `P2 = x13 x31`.
For a permutation `pi` let `D_pi = prod_i x_{i,pi(i)}`.

## 1. Verified statements

All in `verify_identities.py` (sympy, normal forms in the coordinate ring;
valid for any semi-magic square of squares with line sum `S`, no diagonals).

- [proved] The six Heron expressions (three row pairs, three column pairs) are
  one polynomial `J`; in magic coordinates
  `J = 3m^4 - 6(a^2+b^2)m^2 - (a^2-b^2)^2 = 4 P1^2 P2^2 - (m^2+a^2+b^2)^2`.
- [proved] Nine rectangle forms: `J = ((R1+R2)^2 - S x_c^2)(S x_c^2 - (R1-R2)^2)`.
  Centre cell: `J = ((P1+P2)^2 - 3e^4)(3e^4 - (P1-P2)^2)`, hence
  `J > 0  <=>  P1 + P2 > sqrt(3) e^2` (on the axes: `|a|/m < sqrt(2 sqrt3 - 3) = 0.681`).
- [proved] Six diagonal forms: `X_pi := S x_c^2 + R1^2 - R2^2` is independent of
  `c in pi` and `X_pi^2 + J = 4 S D_pi^2 = 12 e^2 D_pi^2`. The six `pi` are the
  six 3-term progressions on generalised diagonals, and
  `X_pi = 3m^2 -+ (a^2-b^2)` (two main diagonals),
  `3m^2 +- 6am + a^2 - b^2`, `3m^2 +- 6bm + b^2 - a^2` (four broken ones).
  The first one needs no square at all:
  `J = 12 m^2 (m^2 - a^2) - (3m^2 + b^2 - a^2)^2` is a polynomial identity.
- [proved] Lift. With `w^2 = -J`, `c = 1/(2 x11 x12 x13 x21 x31)`:
  `Y = A + w c (0, x31, -x21)^T (0, x13, -x12)`, `A` rational with first
  row/column equal to the roots and
  `A_ij = (x_1j'^2 x_ij'^2 - x11^2 x_i1^2 - x_1j^2 x_ij^2)/(2 x11 x_i1 x_1j)`.
  Then `Y Y* = Y* Y = S I`, `N(Y_ij) = x_ij^2`, `N(det Y) = S^3`. The imaginary
  part has rank one. `delta = det Y / S` has norm `S`,
  `Im delta = -+ (S - x11^2) c`, cofactors `M_c = +- delta conj(Y_c)`.
  No sign condition on `J` is used: for `J < 0` the same `Y` lives over the
  real quadratic field `Q(sqrt(-J))` with its Galois involution; the group is
  then a form of `GL_3` that is split at infinity (not a `U(2,1)`).
- [proved] `v_3(J) = 1` and `J' := J/3 = e^8 (mod 1152)`: brute force mod 9 and
  mod 64 gives `3 | a,b`, `8 | a,b`, `m` odd and prime to 3 for primitive squares
  (`small_checks.py`).
- [proved] Norm statements, strengthened. `J' = (2 e D_pi)^2 - 3 (X_pi/3)^2` for
  all six `pi`: six elements `Xi_pi = 2 e D_pi + (X_pi/3) sqrt3` of `Z[sqrt3]` of
  common norm `J'`. Hence every prime `p >= 5`, `p | J`, `p` not dividing `e`
  is `+-1 mod 12` whatever the parity of `v_p(J)`; `(3,-J)_p = 1` for all `p`.
  Also `-J = (R1^2 - R2^2)^2 (mod x_c^2)`: every prime dividing any of the nine
  roots splits or ramifies in `k = Q(sqrt(-J))`.
  All of this follows from `m^2 - a^2` being a square alone.

## 2. Structure

- [proved] Field-free form (`symplectic_check.py`). Replacing `a + b sqrt(-J)` by
  the block `[[a, -J b],[b, a]]` gives a rational 6x6 matrix in `GSp_6(Q)`
  (standard form, multiplier `S`) whose 2x2 block determinants are `x_ij^2`.
  Conversely the block determinants of any element of `GSp_6(Q)` have constant
  row and column sums. So the lift linearises the line sums, which were linear
  already, and says nothing about the nine entries being squares. It exists for
  every rational semi-magic matrix with `J != 0`.
- [proved] Character-variety form. With `g1 = diag(w3, 1, w3^-1)`,
  `g2 = Y g1 Y^-1`: `tr(g1 g2) = -i sqrt3 a/m`, `tr(g1 g2^-1) = -i sqrt3 b/m`,
  `tr[g1,g2] = -(3/2)(1 - (a^2+b^2)/m^2) -+ (3/2) i sqrt(J)/m^2`.
  A bistochastic matrix is magic iff `Re tr(g1 g2^{+-1}) = 0`. So `(a/m, b/m)`
  are trace coordinates of a representation of `Z/3 * Z/3` (index 2 in
  `PSL_2(Z)`), `sqrt(-J)` is the commutator trace, and `Out(Z/3 * Z/3) = D4` is
  the symmetry group of the square. `Out` is finite: no Markov-type dynamics.
- (a) [proved] `J' = square` is not a curve on the surface. On the `(m:a:b)`
  plane it is the image of the rational points of the double plane
  `W: 3w^2 = J`, a del Pezzo surface of degree 2 with two nodes `(0:1:+-1)`
  and a conic bundle
  `6 lam m^2 = (3lam^2+6lam+4)(a^2+b^2) + (3lam^2-4) ab`; `W(Q)` is infinite
  (52 small points listed by `experiments.py G`). [sketch] On the surface of
  squares it is the image of a double cover ramified along 16 curves (the
  orthogonal locus and its sign translates), so the fields `k` are not confined
  to a finite set.
  [computed] No point with `J'` square among 721 degenerate squares.
- (b) [proved] `Y = F V` with `V = F* Y / 3`, `V V* = e^2`, but only over
  `k(sqrt(-3)) = Q(sqrt(-3), sqrt(J'))`; over `k` itself the factorisation is
  `Y = z e U`, `N(z) = 3`, `z = delta / e`. For the trivial square `V = e I`.
- (c) [computed] At a split prime `p | e` (`p` prime to the offsets) the
  elementary divisors of `Y` at the two primes above `p` are `(0,0,2v)` and
  `(0,2v,2v)`, `v = v_p(e)` (p-adic test, `experiments.py D`). The lattice is
  determined by the isotropic point `(x11:x21:x31) mod p^{2v}` of
  `x^2+y^2+z^2`: at the prime where `Y22` is a unit,
  `x11 Y = (first column)(first row) mod p^{2v}` (`last_checks.py`). So it only
  sees the three-squares structure of one column.
  [sketch] For varying `k` the genus of `O_k^3` has mass of order `disc^3`, about
  `e^24`, so Hecke counts and Ramanujan bounds give nothing. For
  `k = Q(sqrt(-3))` the mass formula value
  `2^-3 |L(0,chi) zeta(-1) L(-2,chi)| = 1/1296 = 1/|Aut Z[w]^3|` indicates class
  number one, so counts are exact but blind to thin subsets.
- (d) [proved] Cofactors on the rational row/column:
  `x21 Y33 - x31 Y23 = -delta x12`, `x21 Y32 - x31 Y22 = delta x13`, and transposes;
  `det(Re Y)^2 = 9e^4 (3e^2 - J (x12^2+x13^2)^2 c^2)` (`last_checks.py`).
- (e) [proved] Every condition found is an identity on the surface, hence holds
  at every local point; none is beyond local solubility.
- [computed] 16-class factor table. For sign classes `sigma` in `F_2^4` (signs
  modulo row/column changes) put `J_sigma = gcd` of the six off-diagonal Gram
  entries of `sigma o X`. Away from primes dividing `2 S prod x`, each prime of
  `J` lies in exactly one class, `J = prod J_sigma`, each of the 24 Heron factors
  is the product over an affine plane, and
  `X_pi = 2 sgn(pi) sigma(pi) eta sqrt(S) D_pi (mod p)` fixes which prime of
  `Q(sqrt S)` above `p` divides each of the six words. Checked on all 420
  non-orthogonal semi-magic squares of squares with `S <= 30000`
  (`semimagic.py`), e.g. roots `[[11,23,71],[43,59,19],[61,41,17]]`,
  `J = 3 5 7 11^2 13 17^2 29 31 37`.

## 3. Controls

- [computed] `K = Q(sqrt17, sqrt321)`: `J = -3^2 5^4 17^2 71 179 < 0`; exact
  `Y Y^sigma = 1275 I` over `K(sqrt 12709)`, `N(det Y) = 1275^3`. What changes:
  `v_3(J) = 2`, `24` does not divide `a, b`, `J'` is not `1 mod 3`. The norm
  statements survive because `m^2 - b^2 = 297^2` is still a rational square.
- [computed] Bremner: `J < 0`, `v_3(J) = 1`,
  `J = -3 11 17^4 97 229 263 5171 14533`; only `17 | e` is not `+-1 mod 12`.
- [computed] Degenerate circulant squares: `J > 0` for 366 of 721; all primes
  outside `e` are `+-1 mod 12`; minimum `omega(J') = 4` in the first 400.

## 4. Verdict

The lift is correct and exists in general, but it is equivalent to adjoining
`sqrt(-J)`. It gives no height bound, rank bound, descent or contradiction.
The reason is structural: a unitary or symplectic similitude encodes constant
line sums of its entry norms, not squareness of those norms (section 2, first
item), and the field `k` moves with the point.

Next step with the best odds: treat `J'` as a second multiplicative structure.
The six words `Xi_pi` in `Z[sqrt3]` and the 16-class table live on primes
`+-1 mod 12`, generically disjoint from the support of `e` used by the Gaussian
words. The additive links are exact (`X_(123) + X_(132) = 2 X_id`, and
`f_{++} = f_{+-} + f_{-+} + f_{--}` for each of the six partitions into
planes). Feeding these into the existing phase-rank machinery is concrete, but
it is again a torus argument, so expect finiteness for fixed support of `J'`
rather than a height bound.

## 5. Files

- `verify_identities.py` symbolic identities (all pass)
- `small_checks.py` congruences mod 9 and 64, nodes of `J = 0`, conic bundle, commutator trace
- `semimagic.py`, `semimagic_show.py`, `semimagic_30000.log` semi-magic search and the 16-class table
- `experiments.py` sections A to G (controls, degenerate family, p-adic position, traces, sign matrix, double plane)
- `symplectic_check.py` field-free `GSp_6(Q)` form
- `last_checks.py` determinant of the real part, rank-one congruence at `p | e`
