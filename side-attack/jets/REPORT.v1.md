# Jet rank of auxiliary forms on the cover (refereed version)

*This is the version the independent referee read ([REFEREE.md](REFEREE.md)); it is superseded by [REPORT.md](REPORT.md). Only form was edited for publication: file paths, machine descriptions and the name of an internal estimate.*

## 1. Verdict

**TARGET (narrow), with the large-scale claims KILLED.** The jet profile on the 128-fold cover X is
measured and certified to D = 5: ν/D = 16, 32, 48, 58.5, 65.2. That is 8× what V gives (V: 7.8 at
D = 10). The base locus, as far as tested, is only the two harmless lifts of the conics a = 0 and b = 0.
After paying for coefficient sizes with one prime (ℓ = 7), the profile supports a search-free bound of
about **e > 10^15 for type-0 boards at degree 3–4**. It does **not** support 10^27: with one prime, the
Siegel-lemma ceiling is about 10^26.5 even as D → ∞. Confidence: high (≈90%) in the measured profile
and in the 10^27 kill. Moderate (≈55%) that the narrow theorem in §6 can actually be closed: the
blocker is lattice reduction in dimension 2,000–7,000, plus the other 127 twist types.

## 2. Statement tested

*Board*: nine distinct squares z_ij² = m + i·a + j·b (i, j ∈ {−1, 0, 1}), centre m = e². Eight primitive
progressions give 1680 | a, b and 7 ∤ e (auxform). Chart m = 1, local parameters **u = a/m, v = b/m**.

*Models.* All coordinates are sections of L, the hyperplane class of V pulled back.
- **V** ⊂ P^8: the 9 roots, a complete intersection of 6 quadrics, L² = 64.
- **Y**, degree 16 over V, L² = 1024: adjoin √(g_L g_M) for the five lines S = {3 rows, 2 diagonals}.
  Here g_L = 2w+x+y, h_L = 2w−x−y, b_L = x−y and g_L h_L = b_L². S is a Klein-invariant choice.
- **X**, degree 128 over V, L² = 8192: all eight lines. This is the simply connected cover.
- Each cover has two embeddings.
  - *Radical* (detcover's ordinary model): roots + z_k = √(g_k g_0), with L_0 = middle row. A complete
    intersection with 13 (Y) or 16 (X) coordinates.
  - *Normal* (detcover's weighted model, second Veronese): roots + u_L u_M, u_L v_M, v_L u_M, v_L v_M
    for the selected pairs L < M, where u_L² = g_L, v_L² = h_L, u_L v_L = b_L. 49 (Y) or 121 (X)
    coordinates. At a type-0 board every coordinate is an integer of absolute value ≤ 4√2·e.
- **p** = the lift of the trivial square on the type-0 twist: roots 1, u_L = 2, v_L = 0. All g_L = 4,
  so every model is étale over P² at p. Hence p is a smooth rational point and (u, v) are local
  parameters there.

*Quantity.* V_D = span of the products of D coordinates = degree-D forms modulo the ideal.
**ν(D)** = the largest order at p of a nonzero element of V_D. The *jet profile* is dim(V_D ∩ m_p^t) for
every t. The dimension count is the largest t with t(t+1)/2 < dim V_D. Riemann–Roch on the normal
model (K = 3L, q = 0, A₁ points) gives χ(O_V) = 112, χ(O_Y) = 1472, χ(O_X) = 10240. Then
h⁰(DL) = χ + L²·D(D−3)/2 for D ≥ 4, and p_g = χ − 1 for D = 3.

## 3. Data, code, validation

Code in `code/`: `jets.c` (C, pthreads) with driver `run.py`; `jets2p.c`/`run2p.py` (two
points); `siegel.py`; `heights.py`; `calib*.sage` (exact integer
kernels + LLL). Tables in `results/`.

**Method.**
- Sample random elements of V_D: products of D random linear forms drawn from a pool.
- Project each element onto the four Klein classes (u, v) ↦ (±u, ±v). The Klein group acts on every
  model and fixes p, so ν(D) is the maximum over the classes.
- Encode the order-t jet of a class by its values on ⌊t/2⌋+1 lines (u, v) = (λ_r s, s). This is exact:
  within one degree it is a Vandermonde transform in λ_r².
- Run forward elimination mod p, with columns ordered by degree. The pivot count per degree is the
  profile.
- Extra columns restrict each element to the curves through p over the degenerate lines a = 0, b = 0,
  a = ±b, a = ±2b, 2a = ±b (the base-locus test).
- Primes: **p₁ = 67108859 and p₂ = 67108837**.

**Certification.**
- The sum of block ranks equals h⁰(DL) wherever h⁰ is known: V all D, Y D ≥ 3, X D = 4 and 5. So the
  sampling and the truncation were complete.
- The "full row rank" and "hidden high-order element" checks came back empty in every run.

**Validation.** On V at D = 1, 2, 3 the code reproduces auxform/RESULT.md §4 exactly: dimensions
9, 39, 111 and highest orders 4, 10, 18.

**Second prime.** Every pivot count is identical at p₁ and p₂ for:
- V, D ≤ 6 (p₂ alone at D = 8 and 10);
- Y, D ≤ 5;
- X, D ≤ 5.

Y at D = 6–8 and the radical models were run at p₁ only.

## 4. Evidence

### 4.1 Jet profile at p (one point, type-0 twist)

The last column is dim(V_D ∩ m^t) at t = ν, ν−1, ν−2.

| model | D | dim V_D | h⁰(DL) | ν | ν/D | dim-count | √L² | kernel at ν, ν−1, ν−2 |
|---|---|---|---|---|---|---|---|---|
| V | 1,2,3 | 9, 39, 111 | = | 4, 10, 18 | 4, 5, 6 | 3, 8, 14 | 8 | 1,3,6 / 3,5,9 / 1,1,8 |
| V | 4,5,6 | 240, 432, 688 | = | 26, 34, 42 | 6.5, 6.8, 7.0 | 21, 28, 36 | 8 | 2,2,9 / 4,4,17 / 8,14,33 |
| V | 8, 10 | 1392, 2352 | = | 60, 78 | 7.5, 7.8 | 52, 68 | 8 | 9,9,32 / 9,9,35 |
| Y normal | 1,2,3,4 | 49, 399, 1471, 3520 | –, –, =, = | 11, 31, 59, 92 | 11, 15.5, 19.7, 23.0 | 9, 27, 53, 83 | 32 | 1,7,13 / 2,13,31 / 7,36,77 / 7,21,68 |
| Y normal | 5,6,7,8 | 6592, 10688, 15808, 21952 | = | 125, 160, 194, 228 | 25.0, 26.7, 27.7, 28.5 | 114, 145, 177, 209 | 32 | 10,63,149 / 6,31,106 / 25,77,186 / 61,180,337 |
| X normal | 1 | 121 | – | 16 | 16.0 | 15 | 90.5 | 1, 7, 20 |
| X normal | 2 | 1943 | ≥1927 | 64 | 32.0 | 61 | 90.5 | 6, 16, 58 |
| X normal | 3 | 10139 | 10239 | 144 | 48.0 | 141 | 90.5 | 67, 191, 328 |
| X normal | 4 | 26624 | = | 234 | 58.5 | 230 | 90.5 | 87, 273, 496 |
| X normal | 5 | 51200 | = | **326** | **65.2** | 319 | 90.5 | 13, 79, 300 |
| Y radical | 1..6 | 13 … 4339 (CI) | = | 6, 14, 28, 48, 72, 102 | 6, 7, 9.3, 12, 14.4, 17 | 4 … 92 | 32 | — |
| X radical | 1..5 | 16 … 6144 (CI) | = | 6, 16, 36, 70, 116 | 6, 8, 12, 17.5, 23.2 | 5 … 110 | 90.5 | — |

**On V.**
- ν = 8D − 6 for 2 ≤ D ≤ 6. After that ν grows by 9 per degree.
- The ratio therefore climbs toward slightly above 8. The negative conics a = 0 and b = 0 lift the
  pseudo-effective threshold to about 8.6.

**On X.**
- For D ≤ 3 the order is exactly ν = 16D².
- From D = 4 on, ν tracks the dimension count: +4 at D = 4, +7 at D = 5.
- At D = 3 the dimension 10139 is below p_g = 10239. Products of degree-1 sections miss 100 canonical
  forms; nothing below depends on this.

**Models compared.** The radical model of detcover is far weaker at accessible degrees: 16 sections in
degree 1 against 121 in the normal model. The asymptotic ratio √L² is the same for both, but only the
normal model is worth using in practice.

### 4.2 Base locus (degenerate curves through p)

In every run, the restriction of V_D ∩ m^t to the curve over **a = 0**, and to the curve over
**b = 0**, vanishes identically once t is large enough. The restriction to the curves over
**a = ±b, a = ±2b, 2a = ±b** always has order exactly t, so these curves are never contained.

| model | a = 0 contained from t = | b = 0 contained from t = | L-degree, genus |
|---|---|---|---|
| V | 2D+1 | 2D+1 | 2, 0 (conics) |
| Y | 11, 29, 45, ≤61, ≤77 (D = 1..5) | 2D+1 | a=0: 16, genus 5. b=0: **2**, because all five selected g coincide on it and the cover is trivial over it |
| X | 13, 29, ≤84, ≤174 (D = 1..4) | same | 16, genus 5 (degree 8 over the conic, 6 branch points) |

The best forms always contain C_a and C_b, and no other degenerate curve. These two curves carry no
boards, so this part of the base locus is harmless.

Bezout forces no further common component. At X, D = 4, t = 234, the inequality
(234 − 2α)² ≤ (4L − α(C_a + C_b))² = 131072 − 256α − (80 − 2c)α² holds for every relevant α
(here C_a² = −40, L·C_a = 16, c = C_a·C_b).

Not tested: fixed curves through p that do not lie over a line through [1:0:0], and fixed curves away
from p.

### 4.3 Two points (the other dyadic twists)

**Why two points.**
- After 7-adic sign normalisation, the twist ratios lie in {1, 2}: 2 is a 7-adic square, −1 and −2
  are not.
- A board on a ratio vector τ ≠ 1 is 7-adically close to a lift that is defined only over Q(√2).
- A rational form must therefore vanish at both conjugates, p and δ_A(p).

`jets2p.c` measured this on X for all 15 Klein-invariant flip sets A:

| D | one point | two points, best A | two points, worst A |
|---|---|---|---|
| 1 | 16 | 14 (A = middle row) | 12 |
| 2 | 64 | 50 | 45 |

The loss factor is 0.70–0.88, which is ≈ 1/√2 as the dimension count predicts.

### 4.4 Translation into a lower bound for e

**Set-up.**
- Use one prime, ℓ = 7, after a deck transformation and a sign normalisation.
- The coordinates are power series with **integral** coefficients in (u/8, v/8), checked exactly to
  order 66. So 7^t | F(P) for an integer form F of order t, while |F(P)| ≤ ‖F‖₁ (4√2 e)^D.
- Hence log₂ e ≥ (t·log₂7 − log₂‖F‖₁)/D − 2.5.

**Three ways to estimate ‖F‖₁** (all values below are log₁₀ e):
- *naive*: ignore ‖F‖₁. This is the style of estimate of Note 9 and of an earlier internal estimate.
- *Siegel*: Bombieri–Vaaler over the measured profile, with the measured height of the jet rows of
  ≈ 3.5 bits per order (`code/heights.py`; at most 4). This is an existence statement.
- *LLL*: actual integer forms. Exact integer kernel plus LLL, in one Klein block for Y D=2 and X D=2
  (block coordinates cost an extra 2 bits per degree).

| case | ν/D | naive | Siegel | LLL (measured) | best t |
|---|---|---|---|---|---|
| V D=2 / D=3 | 5 / 6 | 3.5 / 4.3 | −0.6 / −0.2 | **2.0 / 2.1** | 9 / 16 |
| Y D=1 / D=2 | 11 / 15.5 | 8.5 / 12.3 | 0.3 / 2.2 | **4.9 / 5.6** | 10 / 22 |
| X D=1 | 16 | 12.8 | 1.3 | **5.7** | 12 |
| X D=2 | 32 | 26.3 | 6.7 | **≥ 9.7**, still rising (projected ≈ 11.5–12 at t ≈ 44–46) | 36 (time limit) |
| X D=3 / 4 / 5 | 48 / 58.5 / 65.2 | 39.8 / 48.7 / 54.3 | 12.2 / 15.6 / 17.7 | not run (blocks of 2,500–12,800) | |
| X, dim-count, D = 8 / 16 / 100 | 73.6 / 82 / 89 | 61.5 / 68.5 / 74.6 | 20.8 / 23.7 / 26.2 | | |
| X two points, D = 4 / 8 / 16 / 100 | ≈41 / 52 / 58 / 63 | 33.5 / 43.2 / 48.3 / 52.5 | 10.2 / 14.2 / 16.3 / 18.2 | | |
| Y, D = 8 / 50 | 28.5 / 31 | 23.3 / 25.5 | 7.0 / 8.4 | | |

**What is measured and what is estimated.**
- Measured: the profiles, the dimensions, the integrality, and the LLL rows. The LLL rows are exact
  integer computations.
- Estimated: the Siegel column (row heights extrapolated from order ≤ 30) and every row computed from
  the dimension count.

**Findings.**
- The actual forms are far smaller than Siegel predicts: about 0.6–1.1 bit of ‖F‖₁ per order, until
  the kernel thins below ≈ 40–50% of the block. On X D=2, ‖F‖₁ = 2^14.6, 2^22.8, 2^27.7 at
  t = 24, 32, 36 (`results/lll/X_D2_b00_prog.log`). The δ = 0.75 variant (`results/lll/X_D2_b00_fast.log`) is
  7–10 bits worse at equal t.
- They recover ≈ 45–60% of the naive exponent, against Siegel's 10–25% at the same sizes.
- The second-shortest vector is as short as the first (needed for two forms with no common
  component).

**Degree needed.**
- *Beyond 10^15.*
  - Siegel: D = 4 for type-0 boards and D ≈ 12 for all twists.
  - The "half of naive" rule, if it held at larger sizes, would give D = 3 (type-0) and D ≈ 4–5 (all
    twists).
  - That rule is measured only up to lattice dimension 500. At dimensions of 2,000–7,000, LLL's
    Hermite factor (≈ 1.02^n) alone costs 2^40–2^140 in ‖F‖₁, i.e. 4–12 decimal digits of e at
    D = 3–4, unless BKZ is used.
- *Beyond 10^27.*
  - Not reachable with one prime: the Siegel ceiling as D → ∞ is ≈ 10^26.5 (type-0) and ≈ 10^18 (all
    twists).
  - It would need the "half of naive" rule to survive to D ≈ 8 at lattice dimension ≈ 40,000, which is
    not credible.
  - The earlier internal figures (7^45–5^60 ≈ 10^38–10^42 on X; ≈ 10^27 on the degree-16 cover) leave out the
    coefficient cost. On Y even the naive value at D = 8 is only 10^23.3.

## 5. Controls

- **The board over Q(√17, √321)**, (m, a, b) = (425, 104, 304). Since 7 ∤ a, b, there is no 7-adic
  proximity and the method says nothing. Consistent.
- **Degenerate rational points** (the sharpest internal check). On V and on Y, C_b (and C_a on V) is
  a conic with infinitely many rational points 7-adically arbitrarily close to p. Every valid bound
  must therefore put it in the base locus once t/D > 2, and the measurement shows exactly that
  (contained from t = 2D + 1). On X, C_a and C_b have genus 5 and enter the base locus at a ratio of
  about 13–16.
- No rational point with distinct entries and 1680 | a, b is known, so the bound itself cannot be
  tested on a near-miss; only its ingredients can. The 2-point loss ≈ 1/√2 matches the dimension
  count.

## 6. Target and first obstacle

**Theorem to aim for (T7).** Let P be a primitive board with eight primitive progressions. Sign its roots
so that x_c ≡ e (mod 7), and apply the deck transformation that makes P 7-adically close to p. Assume
the resulting point lies on the type-0 twist. There are explicit integer forms F₁, F₂ of degree 3 (or 4)
in the 121 normal coordinates of X, vanishing to order t₀ ≈ 0.7ν at p (≈ 100 at D = 3). For them, either
F₁(P) = F₂(P) = 0, or **e > 10^15**.

Moreover, Z(F₁) ∩ Z(F₂) = C_a ∪ C_b ∪ (a finite explicit set). The extension to all eight-primitive
boards replaces p by the pair {p, δ_A(p)} for each of the 127 other ratio vectors, at degree ≈ 5–12.

**Hypotheses actually used.**
- 1680 | a, b and 7 ∤ e (auxform).
- Integrality of the coordinate series in (u/8, v/8). Computed to order 66; a proof follows detcover's
  G_L(2x, 2y) ∈ 1 + 4Z[[x, y]].
- |coordinates| ≤ 4√2 e.

**Base curves to classify.**
- C_a and C_b (the lifts of a = 0, b = 0; L-degree 16, genus 5). They carry no boards.
- Any further common component of F₁ and F₂. None is forced by Bezout, and none of the six other
  degenerate curves is contained.

**Proof route.**
1. Build the progressive integer kernel (`calib3.sage`) in one Klein block at D = 3 on X. The block
   has dimension 2,563, and the target order is t ≈ 80–100.
2. Reduce the kernel lattice with BKZ and extract two short forms.
3. Certify F₁(P) ≠ 0 off Z(F₁) ∩ Z(F₂), and compute the finite intersection.

**First obstacle.** Step 1 → 2: lattice reduction in dimension ≈ 2,000 with entries of ≈ 300–400 bits.
The small-case rate (0.7 bit per order) must survive at that size. If it degrades to the Siegel rate,
D = 3 gives only ≈ 10^12 and D = 4 (dimension 6,700) is needed. The 127 other twists then push to
D ≥ 8, which is out of reach.

## 7. Not checked

- Fixed components of V_D ∩ m^t other than the eight degenerate lines through p.
- The finite set Z(F₁) ∩ Z(F₂).
- The two-point profile for non-Klein-invariant flip sets A. Only 15 of the 127 were measured, and
  only at D ≤ 2.
- X at D ≥ 6 (the dimension count is extrapolated).
- Y at D = 6–8 and the radical models at the second prime.
- Exact LLL beyond lattice dimension 500.
- A proof of the series integrality to all orders.
- Other intermediate covers of degree 16. Y is one Klein-invariant choice; χ depends only on the
  number of selected lines.
- Joint use of the 2- and 3-adic proximity on the cover, which needs z-sign compatibility (open in
  auxform).

