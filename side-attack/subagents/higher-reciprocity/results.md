# Higher reciprocity on partial squares

**Computed.** No constant nontrivial product survives for the tested families. The full census has 100,113 positive, distinct primitive pairs through `e = 400,000`. Two proved prime-support conditions reduce it to nine rows. Their apparent constant `−1` products all fail when those same conditions are applied through `e = 5,000,000`, leaving 197 rows. This excludes the tested products as universal identities on the corresponding populations.

## Population

**Proved.** For a nonzero centered progression, take the three positive roots in increasing order and divide by their gcd `k`. Half the sum and half the difference of the outer roots give the two legs of a primitive Pythagorean triple with middle root as hypotenuse. The odd leg is uniquely `p²−q²`, the even leg `2pq`, with `p>q>0`, opposite parity and `gcd(p,q)=1`. This gives the enumeration in `population.py`. A pair is globally primitive exactly when the two line contents are coprime. We allow either line content to exceed one. For a global primitive pair, every prime of `e` is `1 mod 4`: an inert prime for `Q(i)` could only divide a line's middle root via its content, so would divide both contents. In particular `e` is odd and prime to 3. Congruences in the two centered progressions then give roots prime to 6 and offsets divisible by 24.

**Computed.** Through 400,000 there are 733,932 nonzero progressions at 284,056 centers and 1,993,243 unordered pairs before testing primitivity. The exact archive contains the 436,953 globally primitive pairs, including 336,840 with a nonpositive target. There are zero collisions. The 100,113 eligible rows occur at 13,028 centers and include 10,021 with both lines individually primitive. Of the eligible rows, 99,905 have exactly five squares and 208 have exactly six. There are no eligible centered triangles with a third offset `x+y` or `y−x` and no completed outer line. The 200,000 cutoff alone gives 43,544 eligible rows, including 152 six-square rows. A separate direct enumeration of the low outer root reproduced every progression up to `e=1,200`.

**Computed.** Each archive row records `e`, each known line as `[offset, low root, high root, k, p, q]`, the four targets and their square roots when known, and any extra completed line. The ordering is `s+` = `m+x+y`, `s−` = `m−x−y`, `d+` = `m−x+y`, `d−` = `m+x−y`. `eligible` means nine distinct positive cell values. In the follow-up, all 1,918,021 eligible pairs through five million are screened for the corner condition, 6,780 pass it, and 197 also pass the edge condition. None of the 197 has a sixth square. The two enumerators produced identical corner-admissible records at the shared cutoff of 400,000. The follow-up archive records the 6,780 corner-admissible rows and the JSON results record the 197 survivors.

## Necessary characters and their proofs

Write `L ∈ {x,y}` for either known line and `h_L=p_L²+q_L²`. Put `π_L=p_L+q_L i`, using its primary associate in quartic reciprocity, and put

\[
 A_{L,\sigma}=p_L+\sigma q_L+q_L\sqrt2,\qquad
 R_{L,\sigma}=N(A_{L,\sigma})=p_L^2-q_L^2+2\sigma p_Lq_L.
\]

`L+` and `L−` refer to the high and low endpoint positions, whose positive roots are `k_L |R_{L,σ}|`. For target `t`, `π_L°` omits all prime powers of `π_L` above rational primes dividing `t`. Quartic symbols are Euler symbols multiplied over prime ideals with multiplicities. For the octic symbol, for each Gaussian factor over `ℓ≡1 mod 8` use the prime of `Q(ζ₈)` obtained by taking the least positive root of 2 in `F_ℓ`. For `ℓ≡5 mod 8` there is one prime above the Gaussian factor and the residue field is `F_ℓ²`. In both cases use `ζ₈=(1+i)/√2`, where `i` reduces according to the given Gaussian prime. The lifted denominator keeps the multiplicities of `π_L°`.

**Proved.** All 60 following columns must equal 1 on a completed primitive board. The phases are written multiplicatively, with `ζ=ζ₈`.

| Columns | Exact definition | Reason |
|---|---|---|
| 8 | `ζ^(Σ_{ℓ≡r mod 8} v_ℓ(t))` for each target and `r=3,5` | All primes of every edge root split in `Q(√2)`. |
| 4 | `ζ^(Σ_{ℓ≡3 mod 4} max(0,2v_ℓ(u)−v_ℓ(d)))` for each known corner root `u`, with `d` the other offset | Primes inert in `Q(i)` can divide an outer middle root only via its line content, and the step is divisible by the square of that content. |
| 4 | `(-1)^((t−1)/8)` for each target | An odd positive edge root supported on primes `1,7 mod 8` is itself `±1 mod 8`, so its square is `1 mod 16`. |
| 8 | `Q(t,L)² = [t/π_L°]_4²` | A square gives a quartic symbol in `μ₂`, whose square is 1. |
| 8 | `O(t,L)⁴ = [t/lift(π_L°)]_8⁴` | The octic symbol of a square is in `μ₄`, whose elements have fourth power 1. |
| 28 | The seven Rédei signs below for each target | Each third argument is a squareclass of a selected subproduct of the target. For a square target it is the trivial class. |

**Proved.** The edge condition follows directly modulo an odd prime `ℓ` with `(2/ℓ)=−1`. An edge is an endpoint in three progressions. If that entry vanishes at `ℓ`, each of the three middle squares times 2 must be a square modulo `ℓ`. This forces all three middle roots to vanish. They are the center and the two adjacent corners. Thus `ℓ` divides all roots of the two centered lines, contrary to global primitivity. The corner condition follows by dividing the outer progression by its content and writing the remaining middle root as a primitive sum of two squares. For each `ℓ≡3 mod 4` dividing the middle root `u`, the entire `ℓ`-part of `u` must lie in the content. The step `d` is therefore divisible by `ℓ^(2v_ℓ(u))`.

### Rédei signs

**Proved.** The norm radicands `B` are `1+√2`, the two `π_L`, and the four `A_{L,σ}`. For one of these, let `D=2` or `−1` be its base quadratic radicand, `N=N(B)`, and `b` the signed squarefree part of `N`. Let `c` be the positive squarefree part of the subproduct of `t` consisting of primes `ℓ≡1 mod 8` with `(ℓ/q)=1` for every rational prime `q` dividing `|N|`. The column is `(-1)^[D,b,c]` in the convention of Stevenhagen. This filter ensures `ℓ∤2N`, `D` and `b` are squares at every `ℓ|c`, `c` is a square at all odd primes dividing `b`, and `c≡1 mod 8`. The three pairs are thus Hilbert-compatible and the three discriminants have common gcd 1. The norm solution supplies the compatibility of `(D,b)` even when `b<0`.

**Proved.** For `b,c` nontrivial, compute the sign from the quadratic Frobenius of `B` in `Q(√D,√b,√B)` over the biquadratic field. The phases at primes dividing `c` are Legendre signs of `B` evaluated at a root of `D` in `F_ℓ`. The two choices give the same sign because the two radicand values multiply to `N`, a nonzero square there. To make the field minimally ramified, use the primary associate of `π_L`. For `D=−1` and `b≡1 mod 8` its imaginary coefficient is divisible by 4 and its residue mod 4 is a unit square. For `D=−1` and `b≡5 mod 8` it is in `1+2Z[i]`, the 2-minimal condition. For `D=2` with `b≡1 mod 8`, a sign puts `B` in the unit-square residues `1` and `3+2√2` modulo 4. With `D=2` and `b≡7 mod 8` the discriminants have residues `(0,4) mod 8`, and there is no dyadic condition in Definition 7.6. At odd primes, primitivity of the two coefficients of `B` implies the valuation of `B` is concentrated in one prime over any odd divisor of its norm. An odd valuation becomes even after adjoining `√b`. This gives minimal ramification at all the needed odd primes. Trivial arguments have sign 1 by definition. [Stevenhagen, *Rédei reciprocity, governing fields and negative Pell*, §7](https://arxiv.org/abs/1806.06250)

**Computed.** Swapping `b,c` and reconstructing a norm radicand of norm `c` by Euclidean gcd reproduced 2,307 nontrivial evaluations, including the infinite contribution when the swapped third argument is negative. The split between the fixed unit, Gaussian, positive real and signed real radicands was 715, 428, 559 and 605.

### Raw higher characters

**Proved.** Squarehood on its own does not force raw quartic or octic columns to 1. For example `49` is a square, but `[49/λ]_4=−1` at either Gaussian prime over 5, even though 5 is a known center in the progression `1,25,49`. The same example has raw octic value `−1` above either of those primes. The following 46 raw columns were scanned to allow products whose raw factors might cancel. A product involving raw columns would need its own genuine-board proof.

- 16 raw quartic columns `Q(t,L)` and `[π_L°/t]_4`, for each target and known line. The rational denominator `t` uses all Gaussian prime factors with multiplicities.
- 8 raw values `O(t,L)` with the lift above.
- 6 interline quartic columns. For `M∈{y, conjugate(y)}`, remove all common Gaussian primes entirely from each member of the pair `(π_x,π_M)`. With the resulting primary pair `(U,V)`, take `[U/V]_4`, `[V/U]_4` and `(-1)^(((N(U)−1)/4)((N(V)−1)/4))`.
- 8 octic columns made from those same coprime interline pairs, with both orientations and both choices of the prime above each Gaussian factor at `ℓ≡1 mod 8` (and the same unique prime for each choice at `ℓ≡5 mod 8`).
- 8 mixed octic columns `[A_{L,σ}/lift(π_M)]_8`, where `M` is the other known line, with both choices at split primes. Remove denominator powers over rational primes dividing `R_{L,σ}` before evaluating.

## Relations from norms and incidences

**Proved.** Removing shared primes as specified, quartic reciprocity gives `[U/V]_4 [V/U]_4^(−1) = (-1)^(((N(U)−1)/4)((N(V)−1)/4))`. The supplementary sign is 1 for the target pair `(π_L°, t)` because `N(t)=t²` and `(t²−1)/4` is even. When two lines individually have norm `e` and different offsets, their Gaussian primary forms have a common factor and a factor on which the choices are conjugate. Write them as `AB,A conjugate(B)` with `gcd(N(A),N(B))=1`. Both norms are greater than 1, since equality or total conjugacy of representations would give the same offset. Then the two reciprocity evaluations satisfy

\[
 [A/B]_4[A/\overline B]_4=[A/N(B)]_4=[N(B)/A]_4.
\]

Here choosing a primary unit on `N(B)` is unnecessary because its norm as a Gaussian integer comes from rational primes `1 mod 4` and `N(B)≡1 mod 4`. This identity already holds for two norm representations alone.

**Proved.** In `Z[i]/(π_L)` one has `p_L≡−iq_L`, so `R_{L,+}/R_{L,−}≡ i`. Both denominator and numerator are units modulo every prime of `π_L`. Hence

\[
 [R_{L,+}/\pi_L]_4\,[R_{L,-}/\pi_L]_4^{-1}
   = [i/\pi_L]_4 = i^{(h_L-1)/4}.
\]

The octic version uses `[i/lift(π_L)]_8`, whose exponent as a power of `i` is `Σ_{ℓ|h_L} v_ℓ(h_L)(ℓ^{f_ℓ}−1)/8`, with `f_ℓ=1` for `ℓ≡1 mod 8` and 2 otherwise. The product of these line ratios over four centered lines is 1 at either level when all four contents are 1, since all four right sides then coincide in `μ₄`. For arbitrary contents the displayed line-by-line formula still evaluates the product.

**Proved.** The real norm factors give a complementary identity. At a prime dividing `A_{L,σ}` above `ℓ|R_{L,σ}` we have `p_L/q_L≡−σ−√2`. As a result

\[
 R_{L,-\sigma}/h_L \equiv \sigma\sqrt2 \pmod{A_{L,\sigma}}
\]

at that prime, with the opposite sign at a prime dividing the conjugate factor. The congruence holds at the full prime power in the norm factor, because `q_L` and `h_L` are units there. At a shared corner prime where the outer middle and inner endpoint progressions are both locally primitive, `ℓ≡1 mod 8`. Choose a prime above both the outer Gaussian factor and the inner real factor. Multiplying the outer endpoint ratio by the inner other-endpoint/middle ratio gives `σ i√2`, whose square is `−2`. At an edge prime where the incident lines are locally primitive, each of the three other-endpoint/middle ratios has square 2. A product of two such ratios divided by 2 is therefore `±1`, with sign supplied by the two real norm orientations. The same norm also gives `[A/lift(π)]_8 [conjugate_real(A)/lift(π)]_8=[R/lift(π)]_8` on the coprime denominator. These evaluations agree without a contradictory phase.

**Proved.** For an opposite target pair `t,u`, they reduce to negatives of each other at every prime above `ℓ|e`, and their masks at each known Gaussian line coincide. Thus `Q(t,L)/Q(u,L)=[−1/π_L°]_4`, with the corresponding octic formula. For a fixed target, the projected signs `Q²` are also equal across the two known lines, and the same holds for `O⁴`. At a prime where both lines are locally primitive, their denominator exponents agree and the projected signs are independent of embedding. If one line is scaled at `ℓ`, its offset vanishes and the target reduces to the other offset up to sign. This is a square modulo `ℓ`, since `−1` is a square and that offset is represented by the known endpoints modulo `ℓ`. For `O⁴` the local sign is the Legendre sign at `ℓ≡1 mod 8` and is identically 1 on rational inputs at `ℓ≡5 mod 8`.

**Proved.** Equal Gaussian norms alone imply no linear principal-ideal relation among four general representations and their conjugates beyond the individual norm equations. In `e=5·13·17·29`, choose prime orientations at these four primes with sign rows `++++`, `++--`, `+-+-`, `+--+`. The difference valuations of `π_L/conjugate(π_L)` are those rows and have rank four over `Q`. This test considers the norm equations alone, before imposing `x+y` and `y−x` on the associated offsets.

## Linear algebra and counterexamples

**Computed.** Write each value as an exponent in `Z/8`, or `Z/4` for the raw quartic matrix alone. `modular.py` uses invertible row and column operations with least-valuation pivots. If the diagonal has an entry `d`, its coordinate contributes kernel order `d`. A missing pivot contributes the whole ambient cyclic group. The kernel of the row-difference matrix consists exactly of the products constant on the sample. Evaluating its generators on the first row tests whether any of those constants is nontrivial. Exhaustive coefficient checks on 140 small matrices verified the kernel implementation.

**Computed.** Each triple in a `μ₈` column below counts pivots `1,2,4`, so its sum is the number of nonzero Smith entries. Each pair in `μ₄` counts `1,2`. For all rows in the table except the nine-row provisional filter, the original and row-difference profiles agree and there is no constant other than 1. [Full bases, invariant factors and constant products](kernels.json) · [Follow-up bases and witnesses](followup.json)

| Population | Rows | 60 necessary (`μ₈`) | 106 combined (`μ₈`) | 22 raw quartic (`μ₄`) |
|---|---:|---:|---:|---:|
| Eligible through 200,000 | 43,544 | (8,4,33) | (22,10,39) | (4,7) |
| Eligible through 400,000 | 100,113 | (8,4,33) | (22,10,39) | (4,7) |
| Both known lines individually primitive | 10,021 | (8,4,29) | (16,11,30) | (4,4) |
| Exactly six squares through 400,000 | 208 | (4,8,33) | (18,14,39) | (4,7) |
| Edge norm condition through 400,000 | 3,860 | (4,0,33) | (18,6,38) | (4,6) |
| Both prime-support conditions through 400,000 | 9 | (0,0,9) | (8,1,0) | (4,4) |
| Both prime-support conditions through 5,000,000 | 197 | (0,0,33) | (14,6,38) | (4,6) |

**Computed.** On the full census, the groups of constant-1 coefficients are `C₈^15 × C₄^33 × C₂^4` for the necessary family, `C₈^35 × C₄^39 × C₂^10` for the combined family and `C₄^11 × C₂^7` for the raw quartic family. These are groups of coefficients, so they include exponent relations of individual low-order characters. The JSON files give explicit generators with their orders for each population.

**Proved using the computed rank.** For the full necessary family the kernel has a simple basis of universal identities. For each target, the parities of the two inert-prime counts agree because `(2/t)=1`, giving four order-two relations. All four dyadic signs coincide because `x,y` are multiples of 8. The projected `Q²` and `O⁴` signs in each family coincide across both lines and within each opposite pair, by the congruence above. This gives fifteen order-eight difference relations, three for the dyadic signs and six per projected-sign family. The 33 remaining sign representatives have order dividing 2, giving 33 independent order-four exponent relations. These universal relations generate a subgroup of exactly the computed size, so there are no further constant-1 products for these 60 columns on the unrestricted population. The assertion uses the computed rank as a finite witness and requires no extrapolation of frequencies.

**Computed.** For the nine-row filter the difference profiles are `(0,0,8)` for the necessary family and `(7,1,0)` for the combined family. The constant image in both is `{1,−1}`. For example a necessary product constant `−1` there was

\[
 Q(s+,x)^2\;\mathrm{Redei}_{1+\sqrt2}(s+)\;\mathrm{Redei}_{\pi_x}(s+)\;\mathrm{Redei}_{A_{x,+}}(s-).
\]

At `(e,x,y)=(411545,75858705000,77457844464)`, both prime-support conditions still hold, but the four signs are respectively `+1,−1,+1,−1`. The product is `+1`. The extended matrix rules out every constant nontrivial product on the original list, including any product of early kernel generators with the early candidates. The follow-up gives individual counterexamples for all 6 necessary and 39 combined generators with value `−1` in the original sample.

## Field control and limits

**Computed.** In the given field `K=Q(√17,√321)`, the nine square roots in the stated magic layout are

```text
23,   √17,    27
25,   5√17,   15
11,   7√17,   √321
```

All eight magic line sums are 1275. The targets in the ordering used here are `833,17,625,225`. The last has rational inert primes 3 and 5, each with valuation 2, and the `r=3` and `r=5` phase columns for it would both be `i` if evaluated as rational factorizations. The preceding target `625` has valuation 4 at 5 and has rational `r=5` phase `−1`.

**Proved.** The failure of the rational edge lemma over `K` is visible locally. At every prime of `K` above 3 or 5, the integral unit `√17` reduces to a square root of 2 because `17≡2` in both rational residue fields. The implication from `2u²` being a square to `u≡0` therefore fails there. The board does not belong to the rational partial population, and Gaussian and Rédei columns from the rational primitive parametrization have no direct evaluation on its nonrational known roots.

**Computed scope.** The negative result is for the explicit fixed column families. The Rédei search uses the stated split-prime filter and the fixed or known-line radicands. It does not cover ramified or non-split evaluations, triple symbols with several unknown-line radicands, higher relations among unit orientations across all eight lines, or general octic reciprocity identities with adaptive denominators. No separate population from a different five-cell or six-cell incidence pattern was generated. There were no eligible centered triangles or completed outer lines in the complete census, so there was no separate higher-character scan with three known progressions. No universal nonlinear obstruction or claim about the existence of the nine-square board follows from this search. The prior arbitrary Jacobi-product mining and class-two descent were not repeated.

## Reproduction

Run in this directory with Python 3, NumPy, SymPy, GNU `factor`, and a C++17 compiler. The run used the existing adjacent `gauss-k3/venv` for NumPy and SymPy.

```sh
python -B population.py > population.json
python -B mine.py
python -B verify.py
g++ -std=c++17 -O3 -Wall -Wextra -pedantic followup.cpp -o followup-scan
./followup-scan 5000000 > corner-followup.jsonl
python -B followup.py
```
