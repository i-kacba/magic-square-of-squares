# Auxiliary forms on the cover: jet ranks and what they give

Corrected report. It incorporates the repairs of the independent referee report
([REFEREE.md](REFEREE.md)). The version the referee read is [REPORT.v1.md](REPORT.v1.md), and the
referee's section numbers refer to it.

## 1. Verdict and status

**Question.** Note 9 ([../note9.md](../note9.md), item 5) proposed a search-free lower bound for the
centre root e of a board with eight primitive progressions.
- Such a board has 1680 | a, b, so it is ℓ-adically close to a lift p of the trivial square for
  ℓ = 2, 3, 5, 7.
- A form F of degree D vanishing to order t at p then has ℓ^t | F(P).
- Since also |F(P)| ≤ ‖F‖₁(C e)^D, either F(P) = 0 or e is large.
- The idea was that the 128-fold cover X (L² = 8192) allows a much larger ratio t/D than the surface V
  (L² = 64).

**What is proved** (exact over Q, or written proofs):
- **Exact jet profiles** (V at D = 1, 2, 3 and X at D = 1, all orders).
  - These are exact jet computations in the referee report.
  - X at D = 2 has ν = 64 with top kernel dimension 6, by an exact certificate. The adjacent kernel
    dimensions at D = 2 are modular.
- **Integrality.** All Taylor coefficients of the coordinates in (a/8m, b/8m) are integers, to all
  orders (proof in the referee report). Hence 7^t | F(P) for an integer form F of order t at p.
- **Exact two-prime orders at D = 1.** The orders at D = 1 for every two- to five-point system listed
  in §7.3 are exact (integer kernels).
- **Exact forms.** The LLL forms in §6 and §7.3 are explicit integer forms with exact orders.
  - Example: the order-12 form of degree 1 on X has ‖F‖₁ = 4932.
  - So e > 7^12/(4932·4√2) = 10^5.697 for every eight-primitive type-0 board **off its zero locus**.
- **Eight admissible twists.** Boards with eight primitive progressions lie, after signing at 7, on one
  of **eight** twists of X.
  - These are the cuts of the complete graph on the four corners (§7.1).
  - The derivation is a proof from the residue facts of [../auxform/RESULT.md](../auxform/RESULT.md).

**What is measured** (rank computations at two primes near 2^26; not a characteristic-zero
certificate):
- The jet profiles of X at D = 3, 4, 5: ν/D = 48, 58.5, 65.2.
- The intermediate cover Y, V at D ≥ 4, the radical models, and the multi-point profiles at D = 2.

**What is estimated.** Every threshold for e at degree ≥ 2 that is not an explicit LLL form, for
example the Cauchy and Bombieri–Vaaler figures of §6 and §7.5. Each is an upper bound for the height
of *some* short form produced by one coefficient estimate. **It is not a limit of the method**: the
actual shortest vectors, or another construction, may do better.

**Every threshold applies only off the zero locus of the form.** A short form may vanish at a board,
and two short independent forms may share a curve.

**Calibration against searches.** An exhaustive search has covered e ≤ 10^15: one production search,
validated by AI agents. Two sources cover e ≤ 10^14. The record is in the companion repository
`magic-square-curves-lean`, file `literature/EXHAUSTED.md`. Any search-free bound must clear 10^15
on all admissible cases to add anything.

**Verdicts.**

(i) **T7 (one prime ℓ = 7, explicit forms, type-0 twist, degree 3–4) is not a theorem. KILL.**
- The two short explicit forms and the exclusion of their admissible common zeros are both missing.
- Even if completed, its estimated reach (about 10^15 by the Cauchy estimate, 1 of 8 twists) adds no
  height range beyond the search.

(ii) **A several-prime explicit theorem at D ≤ 3: KILL.**
- Explicit forms are feasible only at D = 1–2.
  - At D = 1, with primes 7 and 5, the measured thresholds are 10^10.0 to 10^11.8 off the zero locus.
  - At D = 2 the estimate is about 10^7–10^12.5.
- D = 3 needs one lattice of dimension about 10^4 per case. There are up to 1024 cases per twist at
  {7, 5} and up to 2^25 at four primes.

(iii) **A several-prime existence theorem at D = 4–5: PARK.**
- Using 7, 5, 3, 2 case by case, the Cauchy estimate for the worst case is **10^26.97 (D = 4) and
  10^30.46 (D = 5)** for type-0, and **10^24.38 / 10^27.58** over all eight twists.
- With 7 and 5 alone: 10^19.98 / 10^22.65 for type-0, and 10^16.96 / 10^19.30 over all twists.
- These are off the zero locus of an unknown short form, so they are not yet bounds.

**The open problem is nonvanishing.** A Bombieri–Vaaler form exists in every case, but nothing shows
F(P) ≠ 0 at an admissible board. What is missing is one of two things:
- a uniform control of the common zeros of all sufficiently short sections in a case, or
- an index (Dyson/Roth-type) lemma on X bounding ord_P F for forms of small height that vanish to
  high order at the case points.

Neither is known on X (§8). Nothing here decides the existence question.

## 2. Setting

*Board.* Nine distinct squares z_ij² = m + i·a + j·b (i, j ∈ {−1, 0, 1}), centre m = e². Eight
primitive progressions give 1680 | a, b and gcd(e, 210) = 1 ([../auxform/RESULT.md](../auxform/RESULT.md)).
Chart m = 1, local parameters u = a/m, v = b/m.

*Models.* All coordinates are sections of L, the pulled-back hyperplane class of V.
- **V** ⊂ P^8: the 9 roots; a complete intersection of 6 quadrics, L² = 64.
- **Y**, degree 16 over V, L² = 1024: adjoin √(g_L g_M) for the five lines {3 rows, 2 diagonals}.
  Here g_L = 2w+x+y, h_L = 2w−x−y, b_L = x−y and g_L h_L = b_L².
- **X**, degree 128 over V, L² = 8192: all eight lines; the simply connected cover
  ([../detcover/RESULT.md](../detcover/RESULT.md)).
- Two embeddings of each cover.
  - *Radical*: roots + z_k = √(g_k g_0), L_0 = middle row; a complete intersection with 13 (Y) or
    16 (X) coordinates.
  - *Normal*: the second Veronese of the weighted model, roots + u_L u_M, u_L v_M, v_L u_M, v_L v_M
    for L < M selected, with u_L² = g_L, v_L² = h_L, u_L v_L = b_L; 49 (Y) or 121 (X) coordinates.
- **p**: roots 1, u_L = 2, v_L = 0, on the type-0 twist. Every g_L = 4, so every model is étale over P²
  at p and (u, v) are local parameters.

*Quantity.*
- V_D is the span of the products of D coordinates, i.e. degree-D forms modulo the ideal.
- **ν(D)** is the largest order at p of a nonzero element of V_D.
- The *jet profile* is dim(V_D ∩ m_p^t) for every t.
- The *dimension count* for k points is the largest t with k·t(t+1)/2 < dim V_D.
- Riemann–Roch on the normal model (K = 3L, q = 0, A₁ points) gives χ(O_V) = 112, χ(O_Y) = 1472,
  χ(O_X) = 10240, h⁰(DL) = χ + L²·D(D−3)/2 for D ≥ 4, and p_g = χ − 1.

*Size constant.* At a type-0 board, after signing, every root is at most √2·e and every pair
coordinate at most 4√2·e. The tables use C = 4√2. The referee tightens the real size to 4√(3/2)·e;
this raises every threshold by log₁₀√(4/3) ≈ 0.06.

## 3. Method, validation, exactness

**Modular profiles** (`code/jets.c`, driver `code/run.py`).
- Random elements of V_D (products of D random linear forms from a pool) are projected onto the four
  Klein classes (u, v) ↦ (±u, ±v). The Klein group acts on every model and fixes p.
- The order-t jet of a class is encoded by its values on ⌊t/2⌋+1 lines through p, an exact
  Vandermonde transform.
- Forward elimination modulo a prime, with columns by degree, gives pivots per degree, i.e. the
  profile.
- Primes: 67108859 and 67108837, and for the multi-point code 67108777 and 67108753 (≡ 1 mod 8).
- Two-point and multi-point profiles without the symmetry split: `code/jets2p.c` and `code/jetsq.c`
  (drivers `run2p.py`, `runq.py`).

**Checks.**
- The block ranks add up to h⁰(DL) wherever it is known: V for all D; Y for D ≥ 3; X for D = 4, 5.
- No run hit full row rank or a hidden high-order element.
- Every profile repeated at the second prime agreed pivot by pivot: V for D ≤ 6; Y for D ≤ 5; X for
  D ≤ 5; all multi-point runs at D = 1, 2.
- Y for D = 6–8 and the radical models were run at one prime only.

**Validation.**
- V at D = 1, 2, 3 reproduces auxform §4 (dimensions 9, 39, 111; orders 4, 10, 18).
- The referee's independent exact code reproduces V at D ≤ 3 and X at D ≤ 2.

**Exactness levels.** A rank drop at two primes does not by itself certify the existence or the
dimension of a kernel over Q.

| Level | What |
|---|---|
| Exact over Q (referee) | V at D = 1, 2, 3 and X at D = 1: whole profiles. X at D = 2: ν = 64 and top kernel dimension 6 (exact certificate, not shipped: `referee/jets.py` regenerates it, see [README.md](README.md)) |
| Exact (integer kernels, `code/calib*.sage`) | the orders of the D = 1 one- and multi-point systems; every LLL form and its threshold |
| Modular, two primes | all other entries of §4 and §7.3, including the adjacent kernel dimensions at X D = 2 |

## 4. One-point jet profile

The last column is dim(V_D ∩ m^t) at t = ν, ν−1, ν−2.

| model | D | dim V_D | h⁰(DL) | ν | ν/D | dim-count | √L² | kernel at ν, ν−1, ν−2 |
|---|---|---|---|---|---|---|---|---|
| V | 1, 2, 3 | 9, 39, 111 | = | 4, 10, 18 | 4, 5, 6 | 3, 8, 14 | 8 | 1,3,6 / 3,5,9 / 1,1,8 |
| V | 4, 5, 6 | 240, 432, 688 | = | 26, 34, 42 | 6.5, 6.8, 7.0 | 21, 28, 36 | 8 | 2,2,9 / 4,4,17 / 8,14,33 |
| V | 8, 10 | 1392, 2352 | = | 60, 78 | 7.5, 7.8 | 52, 68 | 8 | 9,9,32 / 9,9,35 |
| Y normal | 1, 2, 3, 4 | 49, 399, 1471, 3520 | –, –, =, = | 11, 31, 59, 92 | 11, 15.5, 19.7, 23.0 | 9, 27, 53, 83 | 32 | 1,7,13 / 2,13,31 / 7,36,77 / 7,21,68 |
| Y normal | 5, 6, 7, 8 | 6592, 10688, 15808, 21952 | = | 125, 160, 194, 228 | 25.0, 26.7, 27.7, 28.5 | 114, 145, 177, 209 | 32 | 10,63,149 / 6,31,106 / 25,77,186 / 61,180,337 |
| X normal | 1 | 121 | – | 16 | 16 | 15 | 90.5 | 1, 7, 20 |
| X normal | 2 | 1943 | – | 64 | 32 | 61 | 90.5 | 6, 16, 58 |
| X normal | 3 | 10139 | 10239 | 144 | 48 | 141 | 90.5 | 67, 191, 328 |
| X normal | 4 | 26624 | = | 234 | 58.5 | 230 | 90.5 | 87, 273, 496 |
| X normal | 5 | 51200 | = | 326 | 65.2 | 319 | 90.5 | 13, 79, 300 |
| Y radical | 1..6 | 13 … 4339 | = | 6, 14, 28, 48, 72, 102 | 6 … 17 | 4 … 92 | 32 | — |
| X radical | 1..5 | 16 … 6144 | = | 6, 16, 36, 70, 116 | 6 … 23.2 | 5 … 110 | 90.5 | — |

Remarks:
- **V.** ν = 8D − 6 for 2 ≤ D ≤ 6, then +9 per degree. The ratio rises slightly above 8 because the
  conics a = 0 and b = 0 have negative self-intersection.
- **X.**
  - ν = 16D² for D ≤ 3.
  - From D = 4 on, ν follows the dimension count (+4 at D = 4, +7 at D = 5).
  - At D = 3, products of degree-1 sections span 10139 of the p_g = 10239 canonical forms.
- **Models.** The radical model, with 16 coordinates against 121, is far weaker at accessible
  degrees. The normal model is the one to use.

Full tables: `results/profiles.tsv`.

## 5. Base locus: the eight branches through p

Each run restricts V_D ∩ m^t to the eight branches through p over the lines a = 0, b = 0, a = ±b,
a = ±2b, 2a = ±b. The test covers t from ν − 60 to ν (from 0 where ν ≤ 60):
- V for D ≤ 10;
- Y for D ≤ 8;
- X for D ≤ 5;
- the radical models.

**The two axes.**
- Above a threshold, the restriction to the branches over a = 0 and b = 0 vanishes identically. The
  thresholds are tabulated below.
- The threshold is forced once t exceeds D times the curve's L-degree; in practice it comes earlier.
- The curves are the conics on V, and on X their genus-5 lifts of L-degree 16.
- On Y the curve over b = 0 stays a conic (L-degree 2): all five selected g_L coincide on it, so the
  cover is trivial over it.
- These curves carry no boards.

| model | a = 0 contained from t = | b = 0 contained from t = | L-degree, genus |
|---|---|---|---|
| V | 2D+1 | 2D+1 | 2, 0 |
| Y | 11, 29, 45, ≤61, ≤77 (D = 1..5) | 2D+1 | a=0: 16, genus 5; b=0: 2, genus 0 |
| X | 13, 29, ≤84, ≤174 (D = 1..4) | same as a = 0 | 16, genus 5 |

**The other six branches.**
- On X (D ≤ 5), Y (D ≤ 8) and V (D ≤ 8), throughout the tested range, the restriction of the system
  V_D ∩ m^t to each of these branches has the same order as the system at p. Some element achieves
  it; this is not a statement about every element.
- For X at D = 2 the referee proved this exactly, with one rational order-64 form.
- On **V at D = 10** the branches a = ±b are contained at the top two orders (t = 77, 78). Their
  L-degree is 8 and 8D = 80.

**Open.** It is open whether the axes are the only fixed components.
- Only the eight branches through p were tested.
- The Bezout inequality (with C_a² = −40, L·C_a = 16) allows the two axes but leaves other fixed
  curves possible, through p off these branches or away from p.
- Individual forms can have further components.

## 6. Divisibility, size, and one prime

**Divisibility (proof in the referee report, section "Divisibility and twists").**
- Put x = a/(8m), y = b/(8m) and f(T) = (√(1+4T) − 1)/2 ∈ Z[[T]].
- The all-plus roots are R_ij = 1 + 2f(2(ix+jy)) ∈ 1 + 4Z[[x, y]].
- For a line, G = (2R_w + R_left + R_right)/4 satisfies G − 1 ∈ 4Z[[x, y]].
- Hence U = 2√G and V = (R_left − R_right)/U lie in 2Z[[x, y]], so every coordinate is a power series
  with integer coefficients in (x, y).
- At the signed lifts used in §7, the branches come from (U, V) by signs, swaps and sums or
  differences. For example 2R_w + R_left − R_right = (U+V)²/2. They carry a factor λ_L, with λ_L² a
  unit or 2, so the coefficients are integral in the lift's field (same reference).
- I verified integrality exactly at p to order 66. I verified it to order 17 at five lift types: a
  deck translate of p, the corners-minus lift, a Q(i)-lift with its conjugate, and a Q(√−2)-lift.
- Since e is a unit at 2, 3, 5, 7 and v_ℓ(x), v_ℓ(y) ≥ 1 there (at 2 because v₂(1680) − 3 = 1), an
  integer form F of order t at the lift nearest to P gives ℓ^t | F(P).

**The threshold, and its condition.**
- |F(P)| ≤ ‖F‖₁(C e)^D, so **if F(P) ≠ 0** then e ≥ (ℓ^t/‖F‖₁)^(1/D)/C.
- Nothing in this section shows F(P) ≠ 0 at a board.
- A short form may vanish at a board, and two short independent forms may share a curve (§8).
- All figures below are thresholds off the zero locus of the form they come from.

**Coefficient cost.** Three columns, all log₁₀ of the threshold:
- *naive* ignores ‖F‖₁: (ν log₂ 7)/D − log₂ C, in bits.
- *estimate* is the referee's Bombieri–Vaaler bound with Cauchy row heights. In brackets is the raw
  3.5-bit row model fitted to the exact heights of the coordinate series (`code/heights.py`, mean row
  bit lengths). Both bound the height of *a* short form.
- *LLL* is an explicit integer form from an exact integer kernel. Blocks: Y D = 2 and X D = 2 in one
  Klein block, with eigen-coordinates costing 2 bits per degree.

| case | ν/D | naive | estimate, Cauchy (raw) | LLL form | its order t |
|---|---|---|---|---|---|
| V, D = 2 / 3 | 5 / 6 | 3.5 / 4.3 | — | 2.0 / 2.1 | 9 / 16 |
| Y, D = 1 / 2 | 11 / 15.5 | 8.5 / 12.3 | — | 4.9 / 5.6 | 10 / 22 |
| X, D = 1 | 16 | 12.8 | — | 5.70 (‖F‖₁ = 4932) | 12 |
| X, D = 2 | 32 | 26.3 | — | ≥ 9.7 (run stopped while still rising) | 36 |
| X, D = 3 / 4 / 5, type-0 | 48 / 58.5 / 65.2 | 39.8 / 48.7 / 54.3 | 11.64 / 14.96 / 17.03 (12.17 / 15.56 / 17.69) | not run | |
| X, D → ∞, type-0 | | | limit of the estimate 26.03 (26.90) | | |
| X, other twists (two conjugate points), D = 3 / 4 / 5 | | | 7.49 / 9.91 / 11.44, limit 18.12 | | |

**Reading.**
- Explicit forms beat the estimate by a wide margin at the sizes where they could be computed:
  - they recover 45–60% of the naive exponent;
  - they spend about 0.6–1.1 bit of ‖F‖₁ per order until the kernel thins below 40–50% of the block;
  - the second-shortest vector is as short as the first.
- The limits are limits of one coefficient estimate. They do not bound what the shortest vectors, or
  another construction, achieve. Note 9's proposed scale used one prime and no coefficient cost. It
  is not supported by any calculation here.
- One prime alone reaches about 10^15 only at D ≈ 4 by these estimates (Cauchy 14.96, raw 15.56). It
  is restricted to the type-0 twist, or loses a factor ≈ 0.7 in the order on the other twists (§7.3).

## 7. Several primes, case by case

### 7.1 Admissible twists

**The proof (referee's derivation).**
- In the common 2,3 orientation of auxform, the midpoint roots are positive and all signed roots are
  ≡ 1 mod 8. So every g_L > 0 with g_L ≡ 4 mod 8, i.e. square class 1.
- Signing at 7 makes the five midpoint roots positive. At 7, 2 is a square and −1 is not, and g_L
  has the sign of its midpoint.
- So the change from the 2,3 orientation to the 7 orientation flips only corner roots.
- Flipping one endpoint of a line doubles its class. The six non-middle lines are the edges of the
  complete graph on the four corners.
- So the 7-normalised twist vectors are exactly the **eight cuts** of that graph: type-0, four stars,
  three two-versus-two cuts. The two middle lines keep class 1.

**Independent local check** (`code/lifts.py`; output `results/lifts.txt`).
- Hensel at ℓ gives a necessary condition: the lift of the trivial point nearest to a board must be a
  Q_ℓ-point.
- Admissible twist vectors (up to complement): 32 at ℓ = 5, 64 at 3, 8 at 2, 16 at 5 and 3, 8 at all
  three.
- The eight are the same eight cuts.
- The 5- and 3-adic parts are square-class computations. The 2-adic part uses the integrality at all
  signed lifts.

### 7.2 Lifts, case counts, and the loss per point

**Lifts per twist.** Signs are relative to the 7-normalised roots, the centre is +, and each sign
pattern has 128 spin choices. For each line, type A/B/C is "both ends agree with the midpoint", "both
disagree", "ends differ".

| ℓ | condition | sign patterns (type-0) | field of the lift |
|---|---|---|---|
| 5 | the lines with differing ends form A or Aᶜ | 8 (corners equal, each axial pair equal) | 2 rational, 6 over Q(i) |
| 3 and 2 | common 2,3 orientation (auxform), admissible at 2 | 2 (all-plus or corners flipped) | rational |

**Case counts (agreed).**
- {7, 5}: at most 8·128 = 1024 cases per twist (8192 in all).
- Four primes: at most 2·8·128³ = 2^25 per twist (2^28 in all).
- These are upper counts before symmetry and before asking which tuples boards realise. The stabiliser
  of p is the dihedral group of order 8, so type-0 has at least 1024/8 = 128 orbits at 5.
- Correction to the earlier version: I had allowed 4 root patterns at 3, including two over
  Q(√−2), independent of the 2-adic pattern. The common 2,3 orientation excludes this. The 2-adic and
  3-adic lifts are rational, have the same root signs, and coincide when their spins agree.

**Points per case.** p (plus its conjugate on the seven non-trivial twists), the 5-adic lift (plus its
conjugate when it is over Q(i)), and the 3-adic and 2-adic lifts. Worst case r:
- {7, 5}: 3 (type-0) or 4 (all);
- {7, 5, 3}: 4 or 5;
- {7, 5, 3, 2}: 5 or 6.

### 7.3 Multi-point profiles on X (type-0, normal model)

D = 1 orders are exact. D = 2 orders are modular at two primes, which agree.

| system | points | D = 1: ν (dim-count) | D = 2: ν (dim-count) | D = 1 LLL form, log₁₀ threshold |
|---|---|---|---|---|
| p alone (prime 7) | 1 | 16 (15) | 64 (61) | 5.70 |
| p + deck translate δ(p), six sheets (7, 5) | 2 | 12–14 (10) | 46–50 (43) | 11.79 (δ = flip of d1) |
| p + corners-flipped lift, three sheets (7, 5) | 2 | 10 (10) | 44 (43) | 10.00 |
| p + Q(i)-lift + conjugate, three patterns (7, 5) | 3 | 8–10 (8) | 36 (35) | 10.15 |
| p + Q(i) pair + rational 3-adic lift (7, 5, 3) | 4 | 7 (7) | 31 (30) | 10.12 |
| the same + a second rational lift for 2 (7, 5, 3, 2) | 5 | 6 (6) | 27 (27) | 9.33 |
| twist pair {p, δ_A(p)}, A a star (7, other twists) | 2 | 10 (10) | 45 (43) | — |
| twist pair, A a two-versus-two cut | 2 | 12 (10) | 46 (43) | — |

**Loss per point.**
- Beyond two points ν sits on the dimension count, so the loss is ≈ 1/√k for k points.
- Deck translates of p do 3–7 orders better than the count.
- No lift tested costs more than the count, including lifts with g_L ≡ 0. On the normal model these
  are smooth and étale over P².

**Two-point loss on the seven non-trivial twists.**
- The ratio to one point is 0.625 (stars) to 0.75 (two-versus-two cuts) at D = 1, and 0.70–0.72 at
  D = 2.
- The referee measured the same values; my runs repeat them at two primes.
- The earlier range 0.70–0.88 included flip sets that are not admissible twists.

### 7.4 Base locus of the multi-point systems

The forced curves among the tested branches are:
- the lifts of a = 0 and b = 0 through the marked points;
- for the Q(i)-lift with both axial pairs negative, the curve over a = b through all three points.

All of them are degenerate, so none carries a board. Non-degenerate curves through two or more
marked points were not tested.

### 7.5 One translation table

Rows: primes used and twist coverage, with the worst-case number r of distinct geometric points.

Estimate: the referee's Bombieri–Vaaler bound with Cauchy row heights. It assumes:
- equal order s at every point;
- r·s(s+1)/2 independent rows;
- N = 1943 at D = 2, 10139 at D = 3, and Riemann–Roch dimensions at D = 4, 5;
- C = 4√2.

In brackets: the raw 3.5-bit row model. The values come from `referee/estimates.py`; the three-prime
rows come from the same functions (`code/agreed_table.py`). All entries are log₁₀ of a threshold off
the zero locus.

| primes | coverage | r | D = 2 | D = 3 | D = 4 | D = 5 | limit of the estimate |
|---|---|---|---|---|---|---|---|
| 7 | type-0 | 1 | 6.42 (6.82) | 11.64 (12.17) | 14.96 (15.56) | 17.03 (17.69) | 26.03 (26.90) |
| 7 | all 8 twists | 2 | 3.70 (4.03) | 7.49 (7.92) | 9.91 (10.40) | 11.44 (11.96) | 18.12 (18.80) |
| 7, 5 | type-0, rational distinct marks | 2 | 11.66 (12.25) | 19.85 (20.64) | 25.03 (25.93) | 28.26 (29.23) | 42.13 (43.39) |
| 7, 5 | type-0, worst | 3 | 8.94 (9.47) | 15.69 (16.39) | 19.98 (20.77) | 22.65 (23.50) | 34.19 (35.29) |
| 7, 5 | all, worst | 4 | 7.31 (7.81) | 13.21 (13.85) | 16.96 (17.69) | 19.30 (20.08) | 29.46 (30.46) |
| 7, 5, 3 | type-0, worst | 4 | 11.55 (12.22) | 19.86 (20.68) | 25.09 (26.03) | 28.36 (29.36) | 42.40 (43.69) |
| 7, 5, 3 | all, worst | 5 | 9.97 (10.60) | 17.44 (18.21) | 22.16 (23.03) | 25.10 (26.04) | 37.80 (39.00) |
| 7, 5, 3, 2 | type-0, worst | 5 | 12.51 (13.17) | 21.37 (22.25) | **26.97** (27.96) | **30.46** (31.52) | 45.46 (46.83) |
| 7, 5, 3, 2 | all, worst | 6 | 11.08 (11.77) | 19.24 (20.07) | **24.38** (25.32) | **27.58** (28.59) | 41.39 (42.68) |

**Reconciliation with the earlier version.** That version gave 24.9 (four primes, type-0, D = 4) and
20.4 ({7, 5}, type-0, D = 4). The differences have three causes:
- *Point count.* It assumed a 3-adic conjugate pair (r = 6 instead of 5), which the common 2,3
  orientation excludes.
- *Row heights.* Its raw model added 2D bits per row (the value of the coordinates at p), which lowers
  values by about 0.3. The raw model also sits 0.6–1.0 above Cauchy.
- *Limit.* It quoted D = 100 instead of the limit.

The 0.06 from the size constant is not included. With the same r and row model, the two codes agree
to within 0.3.

**Measured versus estimated.** The measured multi-point profiles at D = 2 are at or above the
dimension count assumed here (§7.3), so these estimates are not optimistic on that account.

## 8. Closing a theorem: nonvanishing

**What the existence version gives.**
- For each case, Bombieri–Vaaler gives a small F.
- Minkowski's second theorem gives about half of a reduced kernel basis within the square of that
  bound.
- Neither gives F(P) ≠ 0 at an admissible board.

**Three ways out.**
1. **Two short forms plus a statement on their common zeros.** The short forms span a subspace W of
   codimension up to about half the kernel. Such a W can contain every curve Γ with D·deg Γ ≲ k/2,
   i.e. degree up to ~10^3 at D = 4.
   - So one needs certificates for common components, and for the admissible points of the residual
     finite intersection.
   - Or, better, a uniform statement controlling the common zeros of all sufficiently short sections.
   - Finiteness of curves on X is proved only below degree 121 ([../detcover/RESULT.md](../detcover/RESULT.md)).
2. **A derivative plus an index bound.** Use a derivative of small order j with (∂^j F)(P) ≠ 0. This
   costs j orders at each point and keeps integrality.
   - It needs an upper bound for ord_P F for small-height F vanishing to order s at the case points:
     a Dyson/Roth-type lemma.
   - Such lemmas are known on products of curves (Esnault–Viehweg's Dyson lemma, Nakamaye, Faltings'
     product theorem). They are not known on a surface of general type such as X.
   - The negative curves (the axes, and the curves over a = b) would form its exceptional set.
3. **Explicit forms.** These make the common zeros computable, but they are feasible only at D ≤ 2.

The several-prime existence theorem is therefore parked on (1) or (2).

## 9. Controls

- **The board over Q(√17, √321)**, (m, a, b) = (425, 104, 304). Neither step is divisible by 7, so it
  never enters the 7-adic disc. The method says nothing, consistently.
- **Degenerate rational points.**
  - On V, and on Y for the curve over b = 0, the axis is a conic with infinitely many rational points
    ℓ-adically close to p.
  - Every valid bound must put it in the base locus once t/D > 2. The measurement shows exactly that:
    contained from t = 2D + 1.
  - On X the axes have genus 5 and enter at a ratio of about 13–16.
- No rational point with distinct entries and 1680 | a, b is known. So only the ingredients can be
  tested, not the bound.

## 10. Not checked

- Fixed components away from the eight tested branches (§5), and the residual intersections of §8.
- Exact jets beyond V at D ≤ 3 and X at D ≤ 2. The profiles of X at D ≥ 3, Y, the radical models and
  the multi-point systems at D = 2 are modular.
- Multi-point profiles at D ≥ 3 (the runs did not finish), and LLL beyond lattice dimension 500.
- Which case tuples are realised by boards, and how far arithmetic or symmetry reduces the counts.
- The search itself.

## Files

See [README.md](README.md) for the layout, the rerun commands and the omitted files.
