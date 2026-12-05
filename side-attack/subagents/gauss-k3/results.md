# Gaussian (six-line K3) reading of a 3x3 magic square of squares

Working note, 2 December 2026. Tags: [proved] short argument or exact computation, [literature] checked
against the source, [computed] tested on data, [sketch] standard steps not written out, [false].
Nothing is formalised. Scripts and logs are in this directory.

Notation. Entries `m + i a + j b`, `m = e^2`, roots `x_c`, `S = 3m`,
`J = 3m^4 - 6(a^2+b^2)m^2 - (a^2-b^2)^2`, `D = -J` (Igusa quartic), `k = Q(sqrt(-J))`.
Six points `e1,e2,e3,v1,v2,v3` (labels 1..6), brackets `[ijk]`; trope of a split = `[ijk][lmn]`;
cell `(l,k)` is the split `S` with `e_l` and `v_k` exchanged. The six lines are the duals of the points and
`X_P` is the K3 double plane branched along them.

## 1. What is true

**Dictionary** [proved, `strata.py`]. `D(lucas(m,a,b)) = -J` identically; in hexahedral coordinates
`y = (-m-a, -m, -m+a, m+b, m, m-b)` the ten triple sums are `-S` and minus the nine entries. The lift
`V o Cof(V) = lambda A` exists over `k`, its Galois conjugate is the other lift, and the other lift is the
association (Gale dual) `[I | V^{-T}]` (exact check on the K-control and on a rational semi-magic square).

**Sources** [literature, `papers/1001.4865.txt`]. Matsumoto-Terasoma, Prop. 6, Prop. 7, Thm. 2:
`P^4` is the Satake compactification of `D / U_22^tp(1+i)`; the monodromy group of ordered six lines is
`U_22^M(1+i)`, and over the quotient by association it is `U_22^tp(1+i)`; association acts on periods by the
transposition `tp` and on the six period coordinates by exchanging two of them (a reflection);
`Theta_T^2 = (1/4 pi^4) [ijk][lmn] omega_34^2`.

**Reduction criterion** [proved up to standard vanishing-cycle theory]. Let `p >= 5`, `P` a prime of `k`
above `p`.

1. If the reduction of the trope point is not on one of the 15 singular lines of the quartic, the
   configuration has a model over `O_P` that is GIT-stable modulo `P` (distinct lines, no four concurrent),
   unique up to isomorphism. The special double sextic has only A1 points and one D4 point at each triple
   point. In that model the ten bracket products are the tropes up to a common unit.
2. At a triple point the germ is `w^2 = u x y (x + y - t)` with `t = unit * [ijk]`. The Milnor lattice D4
   contains the three persisting A1 classes; the complement is spanned by one root `delta`
   (`delta^2 = -2`), and the monodromy is the covering involution, i.e. the reflection in `delta`. Inertia
   acts on `H^2(X_P)` by the product of the reflections `s_delta^{v_P([ijk])}` over the triple points
   (Picard-Lefschetz, SGA 7 XV 3.4, after blowing up the three node sections).
3. Hence `H^2_et(X_P)` is unramified at `P` iff every vanishing bracket has even valuation at `P`.
   The valuation of a trope is the sum over its two brackets.
4. If `p` does not divide `J`: exactly one bracket of each vanishing trope vanishes (both vanishing puts
   the six points on two lines, so `D = 0 mod p`), so `v_P([ijk]) = v_p(trope)`.
   If `p | J` and `p | x_c`: both brackets of that trope vanish, with valuations `(alpha, beta)`,
   `alpha + beta = 2 v_p(x_c)`. With `q_c = R1^2 - R2^2` (complementary rectangle), `n = v_p(x_c)`:
   `(alpha, beta) = (2n - v_p(q_c), v_p(q_c))` if `v_p(q_c) < n`, and `(n, n)` if `v_p(q_c) > n`.
   So `p || x_c`, `p | J` is a bad prime although the trope is a square and `v_p(J)` may be even.

[computed, `reduction.py`, `reduction_30000.log`] On the 420 rational semi-magic squares of squares with
`J != 0`, `S <= 30000`, at all split primes `5 <= p <= 3000` dividing a root or `S`: 2172 single-root cases,
300 `p | S` cases, 84 multi-trope cases, all with exactly one bracket per vanishing trope, valuation equal
to the trope valuation, complementary triples at the two primes; 396 tangency cases `p | gcd(x_c, J)`, all
matching the `(alpha, beta)` rule, e.g. roots `[[11,23,71],[43,59,19],[61,41,17]]` at `p = 11, 17`:
`(1,1)` at both primes; 48 cases with no stable model (`p` divides four or five roots, boundary). No mismatch.

[computed, `frob.py T23`, `frob_T23.log`] For random general configurations over `F_p`
(60 at `p=5`, 120 at `p=7`, 60 at `p=11`): the sign of the functional equation of the degree-6 Frobenius
polynomial equals the Legendre symbol of the product of the 20 brackets in all 240 cases (at `p=5` all signs
are `+`). So `det rho = chi_cyc^-6 * (quadratic character of prod of the ten tropes)` and the monodromy
around every `[ijk] = 0` has determinant `-1`. For a magic square of squares the product is `3 * square`:
`det rho|G_k` is the character of `Q(sqrt 3)`.

[computed, same run] Association: traces of `F, F^2, F^3` on `X_P` and `X_P'` agree in all 240 cases.
Consistent with `X_P` and `X_P'` being isomorphic over the algebraic closure (Torelli: `tp` is an isometry
of the transcendental lattice, and `O(NS) -> O(q)` is onto for this 2-elementary lattice) [sketch].

## 2. Position of the magic plane [proved, `strata.py`, all `5 <= p <= 43` by enumeration and in general by hand]

- It meets the 15 singular lines (Baily-Borel boundary) in exactly two points, `(m:a:b) = (0:1:1)` and
  `(0:1:-1)`, the two nodes of `J = 0`. It never meets the 15 special points.
- `(0:0:1)` and `(0:1:0)` are not boundary points: four tropes vanish, `D != 0`, and the configuration is
  the complete quadrangle (four D4 points and three A1, the rigid K3 with Picard number 20).
- Local pictures [computed, `reduction.py` part B, `p = 5..37`]:
  `p | e` only: brackets `[123], [246]` (two triple points on one line), valuations `v_p(S), v_p(m)`;
  `p | gcd(e,a)` or `gcd(e,b)`: four brackets `[124],[135],[236],[456]`, valuations equal to those of the four tropes;
  `p | gcd(e, a-b)` or `gcd(e, a+b)`: no stable model (cusp);
  `p |` one entry: one bracket of valuation `2 v_p(x_c)`.
- A primitive magic square of squares can reduce to `(0:1:+-1)` as far as local conditions go: it needs
  `p^2 | m`, `p^2 | a -+ b`, and `-1, 2` squares mod `p`, i.e. `p = 1 mod 8`.

## 3. Verdict on the derivation

(1) [proved] for the six lines and `X_P` over `k`, conjugate = associated. The Weil fourfold is only known
    over a finite extension; it is not needed.
(2) [false as stated] True when `p` does not divide `J` (including `p | e`, two D4 points, and
    `p | gcd(e,a)`, `gcd(e,b)`). False when `p | gcd(x_c, J)`: the two brackets of the trope each carry
    half of the valuation. The orthogonal squares (`J = 0`, `S` a square) show the failure in the extreme:
    all ten tropes are squares and every prime `p || x_c` is bad.
(3) [proved] no trope vanishes, the configuration stays in general position.
(4) [proved] over `k`: general position modulo `P`. [sketch] over `Q`: the monodromy around the quartic is
    `tp`, a reflection or its negative on the rank-6 lattice, both of determinant `-1`; both descents of
    `rho` are ramified where `v_p(J)` is odd, with determinant character `Q(sqrt(-J/3))` when `J/3` is not a square.
(5) [false] The bad set is `{2,3}`, the primes with `v_p(J)` odd, the primes `p | gcd(x_c, J)` with an odd
    bracket valuation, and the cusp primes `p | gcd(e, a^2 - b^2)`. All of them divide `6J`. The 15 special
    points never occur; the cusp points `(0:1:+-1)` cannot be excluded locally.

## 4. Finiteness

**Theorem** [sketch; ingredients: section 1, Takamatsu, Sterk]. Let `T` be a finite set of primes. There
are only finitely many primitive 3x3 magic squares of nonzero squares with `J != 0` such that every prime
`p` outside `T`, `p >= 5`, dividing `J` divides it to even order and divides none of the nine roots.
In particular: finitely many with `J` a `T`-unit; finitely many with `J/3` a square prime to the roots.

Proof outline. (a) `k = Q(sqrt(-J))` is unramified outside `T + {2,3}`: finitely many fields. (b) By
section 1, for the remaining primes either nothing degenerates, or `p` does not divide `J` and every
vanishing bracket has valuation `2 v_p(root)` or `2 v_p(e)`; so a suitable quadratic twist of `X_P` has
`H^2` unramified outside a finite set depending only on `T` (the twist costs the 2-part of the class group
of `k`). (c) Takamatsu, Thm. 1.0.1 (`papers/1810.12279.txt`): finitely many K3 surfaces over `k` with
`H^2_et` unramified outside a fixed finite set. (d) A K3 surface has finitely many `Aut`-orbits of nef
classes of degree 2 (Sterk), each gives the six lines up to `PGL_3` and order, hence a trope point, hence
the primitive square.

The same proof gives the statement for semi-magic squares of squares when `S` is a `T`-unit times a square.
The hypothesis on the roots cannot be dropped by this method (section 1, item 4).

(ii) [proved, `extra.py`] Primitive magic squares of squares have `m` odd, `24 | a, b`, `J/3 = 1 mod 16`,
`J/3 = 1 mod 3`. So among `J/3 = d w^2`, `d` in `{+-1, +-2}`, only `d = 1` occurs, `k = Q(sqrt(-3))`,
and `X_P` has good reduction outside `{2,3}` only if also `gcd(w, roots) = 1`. Finite by the theorem;
no classification is available (Fontaine/Abrashkin-type bounds need good reduction at 2 and 3 as well).

(iii) [false] From the series, `Theta_ab(t tau) = Theta_{ia,ib}(tau) = Theta_ab(tau)`: association fixes
the ten theta constants themselves. They cut out the `(Z/2)^9` Kummer cover of `P^4` branched along the
tropes; its group contains `tp` and the ten products of two reflections of one trope, so it is not neat,
and on the Siegel locus it is Igusa's `Gamma_2(2,4)` (`Theta_T = +-theta_m^2` there, Remark 1 of the source), so it
does not contain level 2. The inertia elements that occur are exactly these involutions: `tp` at odd `v_p(J)`, the double
reflection at `p | gcd(x_c, J)`.
Witnesses [computed, `controls_iii.py`]: K-control, `J = -3^2 5^4 17^2 71 179`; rational semi-magic
`[[2,93,246],[141,218,42],[222,114,83]]`, `S = 263^2`, `J = -2^11 3^7 5 7^2 11 13 19^2 23 71`
(five odd primes, and `7, 19` divide a root); 28 such classes for `s <= 700`. No semi-magic square of
squares with `S = 3 s^2`, `J != 0`, nine distinct roots for `s <= 700`.

(iv) [computed, `frob.py T4`, `extra.py`] Not special. The involution `s_c -> (2/3)S - s_{-c}` does not
permute the tropes, so it is not in `S_6`. At magic-plane points mod 19 (`(15,7,9)`) and mod 23
(`(6,4,5)`) the Frobenius polynomial on the transcendental part is irreducible of degree 6, has no root
`p * (root of unity)`, is not even, and has factorisation types with a 4-cycle and a 6-cycle: generic
Picard number 16, no extra endomorphisms, generic Mumford-Tate group `SO(2,4)`.

(v) [proved/sketch] `J = -(a^2-b^2)^2 mod m^2`; `J/3` is a norm from `Z[sqrt 3]` (earlier notes). New:
the product of the ten tropes is `3 * square`, so `det rho` is the character of `Q(sqrt 3)` over `k` and of
`Q(sqrt(-J/3))` for a descent to `Q`; the squarefree part of `J/3` is the set of primes where inertia is
the association reflection. No further relation to the offsets was found.

## 5. Reproduction

```sh
cd gauss-k3 && g++ -O2 -march=native -o k3count k3count.cpp
./venv/bin/python strata.py            # dictionary, controls, strata of the magic plane
./venv/bin/python reduction.py 30000   # p-adic stable models, bracket valuations (95 s)
./venv/bin/python frob.py T23          # determinant character, association (10 min)
./venv/bin/python frob.py T4           # Frobenius polynomials on the magic plane (30 s)
./venv/bin/python extra.py             # Galois types, congruences for J/3
./venv/bin/python controls_iii.py 700  # semi-magic squares with square magic sum
```

Not done: inert primes (configuration over `F_{p^2}`), the exact principal level contained in the theta
group, a written proof of the vanishing-cycle step, any check at `p = 2, 3`.
