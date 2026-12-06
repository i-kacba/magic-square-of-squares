# A zoo of full boards over number fields

## 1. Verdict

1. **KILL** (size line). The zoo is infinite already in degree 4 (Q(√3)-coordinates, rank-2 curves); with rational entries it is tiny (2 positive boards, no growth).
2. No size quantity separates Q from it: every violated size conclusion already fails on rational six-square boards. The one Q-special input exposed is μ(Q(i)) = μ4, through hourglasses and phase rank 2 over Q(√3).
3. Confidence: high for data and identities in the stated ranges; the μ4 pointer is a proved mechanism, not a theorem about Q.

## 2. What was tested

**Boards.** A board is (m, S, D); its cells are m + iS + jD, i, j ∈ {−1, 0, 1}, with nine distinct
non-zero entries (signs allowed). For rational entries take gcd(m, S, D) = 1. Canonical form
under the dihedral symmetries and the global sign: m > 0, 0 < S < D.
It is a *full board over K* if some K-multiple has all nine cells squares in K. With rational
entries, squarefree parts s_k and most frequent class c, the minimal such K is
Q(√(c·s_k)) of degree 2^r (r = F2-rank). n_cls = number of distinct s_k, which is invariant under scaling.
n_cls ≤ 3 gives degree ≤ 4; n_cls = 4 gives degree ≤ 8 (degree 4 when the four classes form a
Klein coset). *Q(√d)-boards*: (m : S : D) ∈ P²(Q(√d)) not proportional to a rational triple.

**Statements** (from [`paper/Manuscript.tex`](../../paper/Manuscript.tex) and
[`effective-heights-lean/squares/THEOREM.md`](https://github.com/i-kacba/effective-heights-lean/blob/main/squares/THEOREM.md)). Each is read literally at
the real embedding where all nine cells are positive; e = √m, a, b = S, D, u = smallest root.

| id | rational conclusion | Q-specific input in its proof |
|---|---|---|
| Z0 | centre floor e ≥ 65 | four distinct integer Pythagorean offsets of e |
| Z1 | e⁷ < 11(ab)² | offset bound d² > 2e³ (integer legs X ≤ e − 1) and −F ≥ 1 (F ∈ Z) |
| Z2 | e < u⁴ (4e³ < 3u¹²) | norm of R ∈ Z[√2] is ≥ 1; integer legs |
| Z3 | ab < e⁴/4 | positivity only |
| Z4 | both steps ≥ T(e) = 2(e−1)√(2e−1) | integer legs |
| Z5 | −F ≥ 1, F = Σ w_i w_j z_ij, w = (1, −2, 1) | F is a non-zero rational integer |
| A1 | all roots prime to 6 | progressions of squares mod 3 and mod 4 |
| A2 | 24 \| a, b | same, mod 8 |
| A3 | e has ≥ 3 distinct prime factors, all ≡ 1 mod 4 | Gaussian factorization of e in Z[i] |
| A4 | ≥ 6 distinct primes divide the nine roots | prime-support argument over Z |
| P | the four Gaussian phases w²/m have multiplicative rank ≥ 3 | unique factorization in Z[i], O(Q(i))* = μ4 |
| M | marked ranks on E_D, E_S not both ≤ 2 ((2,2) theorem); each ≥ 2 (Heard) | heights over Q, dyadic parity of the marks |

**Analogues over K.** A3 and A4 are reported literally (rational primes) and in an ideal version:
for A3, prime ideals of K over p | m with −1 a square in O_K/P (p ≡ 1 mod 4 or f(P) even); for A4,
prime ideals of K over the odd primes of ∏ cells. P uses w = (z₊ + z₋)/2 + i(z₊ − z₋)/2 ∈ K(i),
and its rank modulo torsion comes from exact valuations plus archimedean logs on the integral
kernel. M: with rational entries a mark has x ∈ Q and y ∈ √t·Q (t = squarefree part of its line
product), so it lies on E_{tD}(Q). Since E(K)⊗Q splits over the characters of K, the marked rank
over K is exactly Σ_t (rank of the class-t marks on E_{tD}(Q)). Ranks come from height Gram
matrices, and every dependence is verified exactly modulo 2-torsion. Q(√d)-boards use the same
split over F = Q(√d), with PARI heights over F.

## 3. Data, code, validation

All code is in [`code/`](code/) and the compact data in [`data/`](data/).

* `zoo.c`, exhaustive for n_cls ≤ 4. Some class holds ≥ 3 cells. *tri*: that class contains a
  non-collinear triple T (13 orbits); parametrise T = (x², y², z²), 1 ≤ x, y, z ≤ X, sieve the
  other six cells (Legendre symbols mod 3…37, 2-adic signature, clique-cover test on 7 nodes),
  then compute exact squarefree parts. *line*: every 3-cell class is an AP line λ(x², y², z²) with
  x² + z² = 2y²; loop the transverse parameter with the same sieve. Run on one workstation, 16
  processes each: tri X = 8192 and line N = 8 388 608. Result: 4 013 boards, 1 376 of them in the
  fully exhaustive range. **Exhaustive:** every board with ≤ 4 classes and max |entry| ≤ 8.39·10⁶.
  Up to 6.71·10⁷ (the census range) every such board except those whose 3-cell classes are all
  collinear; line mode contributed 5 of the 308 boards up to 2·10⁵.
* `qzoo.c`: Q(√d)-boards with ≥ 7 (≥ 8) cells in one F-class, roots in Z[√d] with coefficients
  ≤ 12 (≤ 20; d = 3 also ≤ 24), d ∈ {−7, −3, −2, −1, 2, 3, 5, 6, 7, 10, 11, 13}.
* `tzoo.c`: Galois-twisted boards (m, s√d, t√d). The eight outer cells are F-squares iff every
  offset u ∈ {s, t, s+t, |s−t|} is 2pq with p² + dq² = m. Exhaustive for m ≤ 10¹⁰ (d ≤ 3) and
  m ≤ 10⁹ (squarefree d ≤ 200).
* Analysis (Sage 10.10 / PARI): `analyze.py`, `analyzeF.py`, `phaseF.sage.py`. Tables: `tables.py`,
  `crosscheck.py`, `qstruct.py`, `qtwist.py`, `tsummary.py`. The six-square catalogue of
  [`side-attack/subagents/integral-patterns/`](../../side-attack/subagents/integral-patterns/)
  (`grids.tsv`, 9 916 boards of mixed coverage) was analysed as degree-8
  members beyond the box (9 841 with centre ≤ 10³⁰; these rows are `data/sixcat30.tsv.gz`).

**Validation.** (i) Direct enumeration (`zoo brute`) equals tri ∪ line at max |entry| ≤ 400
(13 boards) and ≤ 1500 (27 boards, control included). (ii) Census: positive members with
≥ 8 cells in {1, d} and max entry ≤ 6.71·10⁷ are exactly the control and Bremner, as in the
mixed-twist census of [`notes/README.md`](../../notes/README.md) (m ≤ 3·10⁷). (iii) All 585 catalogue boards with max entry ≤ 6.71·10⁷ are in the zoo.
(iv) The line run on one machine (clang) contains all 308 boards of an independent line run to 2·10⁵ on a second machine (gcc).
(v) Phase rank: four rational pairs around e = 65 give 2 and around e = 1105 give 3. Two bugs
were fixed before use: numerical rank without tolerance, and an empty valuation matrix.
(vi) `qzoo` and `tzoo` recover Bremner's Q(√3) square; this caught a first `qzoo` that ignored
the determinant's class. (vii) Every quoted Q(√3) board was re-verified in Sage. (viii) Outputs
of jobs I killed were discarded, since a truncated last line parsed as a bogus board. The final
runs are line-buffered and ran to completion.

## 4. Evidence

Machine-readable zoo: `data/zoo_exhaustive.jsonl.gz` (rational entries, exhaustive runs, all quantities),
`data/zoo_heavy.jsonl` (phase ranks), `data/zoo_quadratic.jsonl` (Q(√3) members), `data/quad/*.canon`,
`data/twisted/`. The per-board analysis of the catalogue (`sixcat30.jsonl`) is not stored; `analyze.py`
regenerates it from `data/sixcat30.tsv.gz`.

Full generated tables: [`data/tables.md`](data/tables.md).

### 4.1 All degree-≤ 4 boards with rational entries (complete to 8.39·10⁶, non-collinear-complete to 6.71·10⁷)

| (m, S, D) | squarefree parts, cells (i, j) = (−1,−1) … (1,1) | K | positive | squares | phase rank |
|---|---|---|---|---|---|
| (425, 104, 304) — control | 17, 321, 1, 1, 17, 1, 1, 1, 17 | Q(√17, √321) | yes | 5 | 3 |
| (49, 480, 627) | −2, −431, 1, −2, 1, 1, −2, 1, 1 | Q(√−2, √−431) | no | 5 | 3 |
| (289, 240, 627) | −2, 1, 1, −2, 1, 229, −2, 1, 1 | Q(√−2, √229) | no | 5 | 4 |
| (625, 336, 975) | −14, 1, 79, −14, 1, 1, −14, 1, 1 | Q(√−14, √79) | no | 5 | 4 |
| (697, 672, 1419) | −1394, 1, 1, −2, 697, 1, −2, 1, 697 | Q(√−2, √697) | no | 4 | 4 |
| (1681, 1683, 3360) | −2, −2, 3358, −1679, 1, 1, 1, 1, 1 | Q(√−2, √3358) | no | 5 | 4 |
| (4225, 2016, 10659) | −2, 1, 3217, −6434, 1, 1, −2, 1, 1 | Q(√−2, √3217) | no | 5 | 4 |
| (180625, 41496, 138600) — Bremner | 1, 1, 1, 1, 1, 1, 1, 222121, 360721 | Q(√222121, √360721) | yes | 7 | 4 |
| (8958049, 8539440, 35413587) | −2, 1, 1, −2, 1, 11092909, −2, 1, 1 | Q(√−2, √11092909) | no | 5 | 4 |
| (17497489, 17078880, 35413587) | −2, 1, 1, −2, 1, 1, −2, 34576369, 1 | Q(√−2, √34576369) | no | 5 | 4 |

All have marked ranks (3, 3). The non-positive ones mostly carry a whole axis line in class −2
(−2 times a progression of squares) and come in pairs with the same D and the same m + S.
That looks like a family over imaginary fields, which I did not pursue.

### 4.2 Growth (rational entries; members with max |entry| ≤ N)

| N | 10³ | 10⁴ | 10⁵ | 10⁶ | 8.39·10⁶ | 10⁷ | 6.71·10⁷ |
|---|---|---|---|---|---|---|---|
| degree ≤ 4 (positive) | 1 (1) | 6 (1) | 7 (1) | 8 (2) | 8 (2) | 8 (2) | 9 (2) |
| degree 8 (positive) | 18 (9) | 85 (33) | 254 (101) | 603 (232) | 1368 (480) | 1469 (511) | 3096 (894) |
| positive, ≥ 6 squares | 2 | 12 | 45 | 119 | 293 | 313 | 584 |

The degree-≤ 4 count stops growing at 10⁶. The 10th board has max entry above 6.71·10⁷: it comes
from the X = 8192 triple run, outside the census range. Degree 8 grows like N^0.45 over
10³–8·10⁶, faster than the log growth a naive count predicts for six-square boards, which points to families.

### 4.3 Rational conclusions on positive members (holds / fails)

| conclusion | zoo, ≤ 5 squares (349) | zoo, ≥ 6 squares (751) | six-square catalogue (9 841) |
|---|---|---|---|
| Z0 e ≥ 65 | 331 / 18 | 741 / 10 | 9831 / 10 |
| Z1 e⁷ < 11(ab)² | 326 / 23 | 744 / 7 | 9825 / 16 |
| Z2 e < u⁴ | 341 / 8 | 740 / 11 | 9828 / 13 |
| Z3 ab < e⁴/4 | 349 / 0 | 751 / 0 | 9841 / 0 |
| Z4 steps ≥ T(e) | 243 / 106 | 632 / 119 | 9628 / 213 |
| Z5 −F ≥ 1 | 336 / 13 | 745 / 6 | 9830 / 11 |
| A1 cells prime to 6 | 114 / 235 | 578 / 173 | 6406 / 3435 |
| A2 24 divides a, b | 102 / 247 | 573 / 178 | 6190 / 3651 |
| A3 rational (≥ 3 primes, all ≡ 1 mod 4) | 147 / 202 | 290 / 461 | 5273 / 4568 |
| A3 ideal (≥ 3 primes of K over m split in K(i)) | 348 / 1 | 751 / 0 | 9841 / 0 |
| A4 rational (≥ 6 primes in the roots) | 348 / 1 | 751 / 0 | 9841 / 0 |
| M not both axes ≤ 2 | 349 / 0 | 751 / 0 | 9841 / 0 |
| M each axis ≥ 2 | 349 / 0 | 751 / 0 | 9841 / 0 |

The single A3-ideal and A4 failure is (26, 1, 23), with cells 2…50 and degree 8.
**Phase rank**, rational entries: 4 members of rank 2, 15 of rank 3 and 223 of rank 4 (all
degree-≤ 4 members and all positive members with max entry ≤ 10⁶). In the catalogue all
1 500 randomly sampled boards have rank 4. Every rank-2 member has √2, √3 ∈ K and three phases in one
torsion class, e.g. (26, 1, 23) and (98, 23, 71). Rank 3 includes the control, which has no
torsion relation. **Marked ranks:** (3, 3) for 4 009 zoo and 9 832 catalogue members, (2, 3) for
4 + 9, never (2, 2).

### 4.4 Tight cases (positive, rational entries)

| quantity (rational bound) | value | (m, S, D) | squares |
|---|---|---|---|
| log(e⁷/(11a²b²)) (< 0) | 5.75 | (273325, 204, 273000) | 4 |
| same | 5.08 | (3183780625, 3183461400, 319176), catalogue | 6 |
| log(e/u⁴) (< 0) | 9.14 | (86702641, 32959080, 53743560), cell 1 | 6 |
| −F (≥ 1) | 0.036 | (199874, 1727, 120913) | 3 |
| min-step exponent log\|step\|/log e (≥ 1.5) | 0.00 | (26, 1, 23) | 3 |
| same, among ≥ 6 squares | 1.158 | (3183780625, 3183461400, 319176) | 6 |
| centre e (≥ 65) | √26 ≈ 5.1 | (26, 1, 23) | 3 |

### 4.5 Boards with coordinates in Q(√d)

Classes up to symmetry and Galois conjugation. "≥ 7" means ≥ 7 cells in one F-class, with
root height ≤ 12; "≥ 8" means root height ≤ 20 (d = 3 also ≤ 24).

| d | ≥ 7 | ≥ 8 | structure |
|---|---|---|---|
| −1 | 0 | 0 | — |
| −2 | 45 | 0 | centre + two full pairs + two singles (Bremner's rational shape); no torsion relation; one tiny board has phase rank 1 (all phases units) |
| −3 | 0 | 0 | — |
| −7 | 2 | 0 | reflection-twisted |
| 2, 5, 10, 11, 13 | 0 | 0 | — |
| 3 | 77 | 3 | all 77 are hourglasses (three full pairs at x, y, x+y); the 32 with centre in the class are ζ12-orbits; ≥ 8: general-A, general-B (D4 quartic fields), Bremner's twisted square |
| 6 | 7 | 0 | mixed shapes, no torsion relation |
| 7 | 2 | 0 | reflection-twisted |

Galois-twisted boards (m, s√d, t√d), exhaustive in m: d = 1 (the rational problem with all eight
outer cells squares, centre arbitrary) has **none** with m ≤ 10¹⁰, and d = 2 none with
m ≤ 10¹⁰. d = 3 has exactly **two** classes with m ≤ 10¹⁰: Bremner's
(532, 130√3, 176√3), and the new (11 881 588, 457 470√3, 6 156 304√3) with
m = 4·37·43·1867. Both have eight Q(√3)-square cells, are totally positive and give boards over
Q(√3, √133) and Q(√3, √2970397). Every other squarefree d ≤ 200 has none with m ≤ 10⁹.

The ζ12 family over Q(√3) (§6): eight-square boards correspond to Q(√3)-points of
y² = c·q(t), whose Jacobian has j = 16000/3, torsion of order 4 and rank 2 over Q(√3), in three
variants. Group-law points on one variant give 8 distinct non-degenerate boards with e from
2.2·10² to 2.9·10¹⁷. On all of them Z1, Z2, Z3, Z5 hold, Z4 holds except at the smallest,
the marked ranks are (3, 3) over Q(√3), and the phase rank is 2.

## 5. Behaviour on the controls

| member | field, degree | squares | Z1 Z2 Z3 Z4 Z5 | A2, A3 (rational / ideal), A4 | phase rank | marked ranks |
|---|---|---|---|---|---|---|
| control (425, 104, 304) | Q(√17, √321), 4 | 5 | ✓ ✓ ✓ ✗ ✓ (F = −2.39) | ✗; ✗ (2 primes) / ✓ (4); ✓ (7) | 3 | (3, 3) |
| Bremner (180625, 41496, 138600) | Q(√222121, √360721), 4 | 7 | ✓ ✓ ✓ ✓ ✓ (F = −89.0) | ✓; ✗ (2 primes) / ✓ (8); ✓ (11) | 4 | (3, 3) |
| Bremner twisted (532, −130√3, −176√3) | Q(√3, √133), 4 | 8 (Q(√3)) | ✓ ✗ ✓ ✗ ✓ (F = −5.81) | — | **2** | (3, 3) over F |
| twisted, new (11881588, 457470√3, 6156304√3) | Q(√3, √2970397), 4 | 8 (Q(√3)) | ✓ ✓ ✓ ✓ ✓ (F = −130.7) | — | **2** | (3, 3) over F |
| ζ12 family, 3-4-5 member (25, 12 − (7/2)√3, 12 + (7/2)√3) | degree 8 | 7 (Q(√3)) | ✓ ✗ ✓ ✗ ✗ (F = −0.57) | — | **2** | (3, 3) over F |

The control fails only Z4 among the size statements (min offset / T(e) = 0.42), fails A2, A3 and
Z0 (e ≈ 20.6), and has phase rank 3 with no torsion relation. Since Q(√17, √321)(i) contains only
μ4, the mechanism of §6 does not explain it.

## 6. Why KILL, and the pointer

**Size line: killed.** Each size conclusion of §2 rests on the integrality of one nine-root
quantity: F ∈ Z∖{0} (Z1, Z5), integer Pythagorean legs X ≤ e − 1 (Z0, Z1, Z4), or
N(R) ∈ Z≥1 in Q(√2) (Z2). On the zoo exactly these quantities stop being rational integers and
the conclusions fail (§4.4). But they fail equally on rational six-square boards (§4.3):
Z1 fails for 16 catalogue and 7 zoo members, Z2 for 13 and 11, Z4 for 213 and 119, Z5 for 11
and 6. So none of them is "bounded on rational partial boards and violated by the zoo". Each is
a nine-root integrality statement, which is what its proof already says. Conversely, the infinite
ζ12 family below satisfies Z1, Z2, Z3 and Z5 at every member computed, up to e ≈ 3·10¹⁷, and Z4
at all but the smallest. These inequalities are therefore compatible with infinitely many full
boards of unbounded height over quartic fields. A nonexistence proof cannot come from
inequalities of this kind; it has to use Z-integrality itself or the unit structure below.
The marked ranks give no lever either. Over K the three marks split into twist classes (§2),
and marks in different classes are automatically independent; that is why (3, 3) dominates.
Every rank-2 axis (4 zoo and 9 catalogue members, overlapping; never (2, 2)) comes from a
relation Q = −2P between two marks. Where it is exact, P has an even abscissa, which is
precisely the dyadic parity hypothesis of the (2,2) proof failing. In (26, 1, 23) the relation
holds only modulo 2-torsion, on a twist.

**Pointer: units of Q(i).** If √3 ∈ K, then ζ12 = (√3 + i)/2 has norm 1 in K(i)/K. For every
w = X + iY with X² + Y² = e², the rotations wζ12^k keep coordinates in K. Their offsets
v_k = Im(w²ζ6^k) satisfy v1 = v0 + v2, since sin θ + sin(θ + 120°) = sin(θ + 60°). So every
Pythagorean pair around a square centre extends to a full **hourglass**: three full pairs at
x, y, x + y, a seven-square board. Every rational Pythagorean triple (X, Y, e) gives such a board
(e², v1, −v2) over Q(√3); for 3-4-5 it is (25, 12 − (7/2)√3, 12 + (7/2)√3), totally positive with
distinct entries (verified). Requiring one cell of the fourth pair to be a square gives
y² = c·q(t), a quartic in the Pythagorean parameter t (three variants, Jacobian j = 16000/3).
These curves have Q(√3)-points and **rank exactly 2** over Q(√3) (Sage `rank_bounds`; the lower
bound comes from explicit points). Hence **there are infinitely many eight-square boards over
Q(√3)**, i.e. infinitely many full boards over quartic fields Q(√3, √δ), generically with D4
closure. The group law produced 8 of them, with e from 2·10² to 3·10¹⁷
([`data/quad/zeta12_family_boards.jsonl`](data/quad/zeta12_family_boards.jsonl)). Both cells of the fourth pair square would give a
genus-5 curve; no point of it was found.
On all these boards the three hourglass phases differ by roots of unity, so **the proved rational
bound "phase rank ≥ 3" fails: the rank is 2**. Computed: all 32 square-centre Q(√3) members, both
twisted squares, and the four rational-entry members with √2, √3 ∈ K (μ24 ⊂ K(i)). For the 8
group-law boards it holds by construction. One tiny Q(√−2) board has rank 1 (all phases units of
K(i)). Over Q, O(Q(i))* = μ4 is finite and only changes signs of offsets; that is the
Q-special input the zoo isolates.

**What survives as a target.** The zoo points at the hourglass conjecture, sharpened: *for any
number field K, a square-centre hourglass (e² ± x, e² ± y, e² ± (x + y) non-zero squares in K,
offsets distinct) has two phases differing by a root of unity of K(i).* Over Q this is the open
hourglass conjecture, which implies (S), the existence question for a 3×3 magic square of nine distinct integer squares.
Evidence: all 32 square-centre hourglasses over Q(√3) obey it. None was found over Q (the
exhaustive zoo has 27 hourglasses, all with the centre outside the class; the literature reaches
e ≤ 10¹⁵), nor over Q(i), Q(√−3), Q(√±2), Q(√5), Q(√6) or Q(√−7) at the searched heights.
The surface H is a (Z/2)⁶-cover of P² branched in the seven lines E, E ± x, E ± y, E ± (x + y).
Away from the three triple points of that arrangement, K_H is the pull-back of h/2, so H should
be of general type (I did not resolve the triple points), and the statement is Lang-type.
**First obstacle:** classify the genus-0 and genus-1 curves on H through the distinct locus, a
computation of the kind done for the magic-square surface V in
[`magic-square-curves-lean`](https://github.com/i-kacba/magic-square-curves-lean), on a smaller surface than V. The ζ12 curves over Q(√3) must appear, and the
target is plausible only if nothing else appears over fields without μ12. This is a pointer, not
a target with a proof strategy: I rate it moderately likely to be true and unlikely to be
provable with present methods.

## 7. What I did not check

* Rank-3 boards with 5–8 classes: the triple method cannot reach them, so "degree 8" here means
  n_cls = 4.
* Exhaustiveness beyond 8.39·10⁶ (all classes) and 6.71·10⁷ (non-collinear dominant class). The
  targeted 10⁹–10¹⁰ is out of reach for a method whose cost grows like N^1.5.
* Q(√d): only the 12 listed d at the stated heights. Twisted boards only for d ≤ 200. The
  Q(√−2) seven-square boards (Bremner's rational shape, no torsion) and the d = 6 boards have no
  explained mechanism.
* Phase ranks: degree ≤ 4, positive members ≤ 10⁶, the Q(√3) members and 1 500 random catalogue
  boards only. The ideal versions of A3 and A4 omit p = 2. No arithmetic statements for Q(√d)-boards.
* Rank 2 of the genus-1 curves: the lower bound comes from points, the upper bound from 2-descent.
  The genus-5 curve was not searched.
* No literature check whether the ζ12 family or the rank-2 curves are already known; Bremner's
  "methods over number fields" may contain them.
