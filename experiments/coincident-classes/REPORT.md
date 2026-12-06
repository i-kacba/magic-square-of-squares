# Cross-axis pairings for coincident step classes

References used throughout:
- THEOREM.md = [`effective-heights-lean/squares/THEOREM.md`](https://github.com/i-kacba/effective-heights-lean/blob/main/squares/THEOREM.md), the (2,2) theorem and its same-axis coupling identity;
- REPORT.md = [`effective-heights-lean/squares/REPORT.md`](https://github.com/i-kacba/effective-heights-lean/blob/main/squares/REPORT.md).

## 1. Verdict

**KILL** (high confidence) for the goal "a second coupling identity makes the classical range empty for
sf(S) = sf(D)". Only three of the nine cross pairings ⟨P_i,Q_j⟩ couple to board data: the **aligned** pairs
(i = j), through the step S − D. The six non-aligned pairs put their local mass on primes of an absolutely
irreducible ternary quadratic form in (m,S,D). Those primes divide no cell and no step, so the only bound on
these entries is Cauchy–Schwarz, and the (2,2) spectral method cannot exclude merged rank ≤ 4.

A weaker statement survives: an exact **aligned coupling identity** (§2.3). It is cheap to prove and
verified on every local stratum, but on its own it excludes nothing.

## 2. Statement tested and definitions

### 2.1 Common curve

Cells m + iS + jD (i, j ∈ {−1,0,1}). Row i (step D, middle M_i = m+iS) gives P_i; column j (step S,
middle N_j = m+jD) gives Q_j. When sf(D) = sf(S) = n, put D = nd², S = ns². All marks then lie on
C_n : nW² = X³ − X, which is ≅ E_n via (x,y) = (nX, n²W):

- P_i = (M_i/D, y_i/(n²d³)) and Q_j = (N_j/S, y'_j/(n²s³)), where y_i and y'_j are the products of the
  line roots.

### 2.2 Height conventions (THEOREM.md)

- ĥ ~ h(x)/2, with ⟨P,P⟩ = ĥ(P). For a double R, ĥ(R) = h(X(R))/2 + ξ(R).
- 2⟨P,Q⟩ = Σ_v A_v + (ξ(P+Q) − ξ(P−Q))/2.
- A_p = (n₊(p) − n₋(p))·log p / 4, where n± is the pole order of X(P±Q) at p. A_∞ is the real term.
- Write o_p = |n₊ − n₋|, so |A_p| = o_p log p / 4.

The key quantity is

  **Δ_ij := M_i S − N_j D = c_ij (S − D) + (i − j) D S**, so that X(P_i) − X(Q_j) = Δ_ij/(DS),

where c_ij is the crossing cell. Explicitly, Δ_ii = c_ii(S − D), and for i ≠ j, Δ_ij = m(S−D) + q_ij with:

| (i,j) | (1,0) | (0,1) | (−1,0) | (0,−1) | (1,−1) | (−1,1) |
|---|---|---|---|---|---|---|
| q_ij | S² | −D² | −S² | D² | S² + D² | −(S² + D²) |

The determinants of these forms are ±1/4 and ±1/2, so they are nondegenerate and absolutely irreducible
([`data/forms.txt`](data/forms.txt)).

### 2.3 Identities tested, prime by prime

**(L) Local rule, any two doubles, odd p.** Let t_A, t_B be the pole orders and v = v_p(X_A − X_B).

- Both are poles of equal order t: o_p = 2(v + t).
- Unequal poles, or exactly one pole: o_p = 0.
- Both integral: o_p = 2(v − 2κ). Here κ = min(v_p(X_A − a), v_p(X_B − a))/2 if both reduce to the same
  2-torsion point (a,0), and κ = 0 otherwise.

**(B) Board form for (P_i, Q_j), odd p.**

- p divides both steps: o_p = 2(v_p(Δ_ij) − min(v_pD, v_pS)).
- p divides exactly one step: o_p = 0.
- p ∤ DS: o_p = 2(v_p(Δ_ij) − v_p gcd(cell(i,−a), cell(−a,j))), with a the index of the 2-torsion
  coincidence.

Exception (E): at a prime of exactly one step, a line content can contain the whole prime power of that
step while both marks reduce to the same 2-torsion point. In that case (L) applies. This never happens
for i = j.

**(Dy) Dyadic rule, all cells odd.** If v₂D = v₂S = t, then o₂ = 2(v₂(Δ_ij) − t − 2); otherwise o₂ = 0.

**(X) Aligned identity (i = j).** Put T = (S − D)/gcd(S,D), K₀ = {−1,1}, K₁ = {0,1}, K₋₁ = {−1,0}, and

  K^×_i := ½ log( |T| / gcd(T, ∏_{k∈K_i}(m + kD)) ) − [2 | T]·log 2.

Then **Σ_{all p} |A_p(P_i,Q_i)| = K^×_i exactly.**

- The m + kD are central-row cells; modulo T they equal the central-column cells m + kS.
- Real place (when X > 1 for both marks): |A_∞| ≤ ½ log(2(M_iS + N_iD)/(c_ii|S−D|)).
- Hence |⟨P_i,Q_i⟩| ≤ K^×_i/2 + ¼ log(2(M_iS + N_iD)/(c_ii|S−D|)) + (log 2)/12.

For comparison, the existing identity is Σ_p |A_p(P_i,P_k)| = K_S − (1 − ½v₂(i−k)) log 2, with
K_S = ½ log(S/∏ g'_j). In (X), T plays the role of S and the central-row contents play the role of the
column contents.

## 3. Data, code, validation

Code is in [`code/`](code/), data in [`data/`](data/). Exact rational arithmetic throughout; SageMath is used only for
`factor`; heights come from PARI/GP 2.19.1.

### 3.1 Data sets

| set | objects | count |
|---|---|---|
| A, `gen.py 150` → `data/cross150.txt` | Pairs of primitive square progressions (r < 150) in the same class, placed as row i and column j for all nine (i,j). 177 classes have ≥ 2 progressions. | 32,688 coincident configurations with five squares. 27,252 cross pairs have Δ_ij = 0 (row ∝ column, P_i = ±Q_j), so they have no pairing to test. **5,436 pairs tested:** 1,812 aligned and 3,624 non-aligned; 954 aligned and 2,748 non-aligned are positive (m > S + D). |
| B, held out: `gen_mw.py` → `data/mw.txt` | Progressions from doubles of Σc_kG_k (\|c_k\| ≤ 2) of the Mordell–Weil generators (ellrank + ellsaturation) for n = 34, 41, 154, 210 (rank 2) and 1254 (rank 3) | 6,762 configurations, 6,390 pairs, 372 with Δ = 0; m up to 150 digits |
| six squares | The six-square catalogue [`magic-square-curves-lean/prior/squares/six-square-catalogue.txt`](https://github.com/i-kacba/magic-square-curves-lean/blob/main/prior/squares/six-square-catalogue.txt) (99 rows); centre crosses with a square corner (`six_search.py`) | **0/99** coincident in the catalogue. Centre crosses with e ≤ 2·10⁶: 14.3 M, of which 69 are primitive coincident, none with a square corner. Set A: no sixth square |

### 3.2 Scripts

- `analyze.py` checks (L), (B), (X) and (Dy) prime by prime. It writes `data/cross150.jsonl`.
- `check_nofactor.py` gives a factorisation-free version for set B. It uses
  ∏_p p^{o_p} = lcm(N₊,N₋)/gcd(N₊,N₋), where N± are the denominators of X(P±Q).
- `strata.py` reports the per-stratum census. `sizes.py` and `foreign.py` measure sizes.
  `gram_model.py` builds the §6 model.

### 3.3 Validation

Normalisation check on a known case, 300 pairs of set A (`pari_check.py`):

- ellheight(E_n,P) = 2ĥ(P), with ĥ = h(X)/2 + ξ, to within 3.6·10⁻¹⁵.
- It agrees with the duplication limit at k = 6 to within 8.5·10⁻⁵.
- ellheight(E_n,A,B) = 2⟨A,B⟩ = Σ_v A_v + (ξ₊ − ξ₋)/2 to within 3.6·10⁻¹⁵.

So PARI's two-point form is twice the pairing, as REPORT.md §3 states. On 150 set-B pairs with m up to
150 digits, the agreement is within 2.8·10⁻¹⁴ (`pari_check_mw.py`).

Same-axis control (`control_sameaxis.py`): the identity of THEOREM.md is reproduced exactly on 213 pairs,
with 1,845 odd-prime incidences and 213 dyadic ones. All 32 initial dyadic misses had S odd (an even
middle). This lies outside the theorem's scope, which assumes odd roots; inside the scope there were
0 misses.

## 4. Evidence

### 4.1 Prime-by-prime results

| identity | set A | set B (held out) |
|---|---|---|
| (L) local rule, odd p | 73,218 / 73,218 incidences | not run (needs factoring); product forms below |
| (B) board form | exact outside (E). All 128 misses are in (E), where (L) is exact. | non-(E): 5,396 / 5,396 pairs. (E): 120 misses in 994 pairs |
| (X) aligned identity, odd p | 21,126 / 21,126 incidences | 2,130 / 2,130 pairs (full product over all odd p) |
| (Dy) dyadic rule | 5,436 / 5,436 | 6,390 / 6,390 |
| (X) in total, all p | max \|Σ\|A_p\| − K^×_i\| = 1.8·10⁻¹⁵ | — |
| real-place cap, aligned | 954 / 954 positive pairs | — |

### 4.2 Strata of (X), set A

Every case of the proof is populated. Counts are incidences, with the number of nonzero-mass incidences
in brackets.

| stratum | incidences |
|---|---|
| p ∤ DS, p \| T, no content | 6,414 (6,414) |
| p \| T with content, v(cell) < v(T) | 64 (64) |
| p \| T with content, v(cell) ≥ v(T) | 344 (0) |
| p \| T and p \| crossing cell | 32 (32) |
| p \| crossing cell, p ∤ T | 102 (0) |
| shared prime, equal valuations | 360 + 7,404 ramified (p \| n) |
| shared prime, unequal valuations | 72 + 630 ramified |
| p divides one step only | 5,704 (0) |
| p = 2, equal valuations | 726 (726) |
| p = 2, unequal valuations | 1,086 (0) |

### 4.3 What the cross pairings look like (positive pairs of set A, units L = ½ log m)

| quantity | aligned (954) | non-aligned (2,748) |
|---|---|---|
| finite mass Σ_p\|A_p\| / L: median / max | 0.52 / 0.81 (= K^×/L) | 0.51 / 0.89 |
| mass at **foreign primes** (dividing no cell, nor D, S, S∓D) / L | **0 in all 954** | > 0 in **2,716**; median 0.34, 90 % 0.51, max **0.89** |
| \|⟨P,Q⟩\| / L: median / max | 0.17 / 0.41 | 0.15 / 0.44 |
| \|cos\|: median / max | 0.31 / 1.000 | 0.30 / 1.000 |

### 4.4 Extremal cases (all exact)

- **Foreign mass with one sign.** (m,S,D) = (114689702425, 32414237856, 81962634600), n = 154 (Bremner's
  D-class), (i,j) = (−1,1).
  - Δ = −2³3²·7·11·31²·769²·151·239·281·421.
  - The whole mass sits on 151, 239, 281 and 421, each with (n₊,n₋) = (0,2).
  - 2⟨P,Q⟩ = −11.1155, so ⟨P,Q⟩ = −0.436 L and cos = 0.73. No cell or step contains these primes.
- **Largest foreign mass.** (108113927325625, 6315454500264, 97448249078400), n = 426, (i,j) = (1,−1).
  - Mass is on 23, 37, 43, 53, 59, 131, 211, adding up to 0.89 L.
  - The signs are mixed, so ⟨P,Q⟩ = 0.077 L.
- **Aligned bound almost attained.** (263700501149242921, 21781403961549960, 27358037903108640),
  n = 6587490, i = −1.
  - ⟨P,Q⟩ = −5.5109 against a bound of 5.5944 (ratio 0.985).
  - K^× = 9.585, carried by S − D through 11, 23, 89, 241, plus 3 and 13 at the shared primes.
- **Largest K^×/L = 0.814.** (33237625, 117600, 31795224), n = 6 (rank 1), i = −1. Here Q₋₁ = −2P₋₁
  exactly (h_Q = 4h_P, cos = 1). This is an exact aligned cross relation in a positive configuration.
- **Δ = 0 (proportional lines).** (m,S,D) = (625, 600, 24).
  - Row −1 = (1, 25, 49) and column 0 = 25·(1, 25, 49), so P₋₁ = ±Q₀.
  - Since the q_ij are pairwise distinct for S ≠ D > 0, a configuration has **at most one** such pair.
    For S > D it can only be one of (0,1), (−1,0), (−1,1).

## 5. Controls

The number-field board (425, 304, 104) over Q(√17, √321) has sf(S) = 19 ≠ 26 = sf(D). It becomes
coincident over Q(√17, √321, √494).

- Its six non-aligned values are 2³ times 67·331, 3²·103, 43·53, 7·29·59, 3·11·281 and 3·11·23·31.
  The cells and the steps D, S, S∓D involve only 2, 3, 5, 7, 11, 13, 17, 19, 23, 107. The primes
  29, 31, 43, 53, 59, 67, 103, 281 and 331 are therefore "foreign", so they appear on a genuine full board
  too.
- The aligned values are c_ii·(S − D) with S − D = 2³5². Here T = 25 and gcd(25, 321·529) = 1, so
  K^×₀ = log 5.

The verdict excludes nothing, so it cannot contradict the control. I did not compute heights over the
octic field.

## 6. The obstruction, and what survives

### 6.1 Why the line dies

In THEOREM.md, a same-axis pair has X(P_i) − X(P_k) = (i−k)S/D. Its local mass therefore lives on primes
of S, and the column contents absorb it exactly; that yields K_S. For cross pairs, X(P_i) − X(Q_j) =
Δ_ij/(DS):

- For i = j, Δ factors as (crossing cell)·(S − D). This gives (X), whose main term is the content-reduced
  anti-diagonal step.
- For i ≠ j, Δ_ij is an absolutely irreducible quadratic form, so no product of cells, steps or contents
  divides it identically. By (B), each prime p ∤ DS·cells of Δ_ij carries |A_p| = ½ v_p(Δ_ij) log p.
  A "signed combination of depths or contents" vanishes at such primes, so no identity of that style
  exists for these six entries.
- The data show the effect is not marginal: foreign mass up to 0.89 L, all with one sign in the class-154
  example. The only a priori bound on these entries is Cauchy–Schwarz (≈ L).

**Consequence for merged rank ≤ 4.** `gram_model.py` gives a 6×6 Gram, in units of L, with axis ranks
(3,3) and merged rank 4. With K_D = K_S = 0.5 it satisfies:

- every inequality of THEOREM.md (1) on both axes (diagonals 0.9, same-axis entries ≤ 0.281 ≤ 0.375);
- the aligned bound (X), since its aligned entries are 0;
- Cauchy–Schwarz on the non-aligned entries (0.855 < 0.9).

The method has no further inequality, so it cannot exclude merged rank ≤ 4, with or without (X).

**What (X) does exclude.** It excludes Gram matrices in which an aligned entry exceeds K^×_i/2 + (real cap)/2.
For example, an aligned two-mark dependence aP_i = bQ_i needs √(h_P h_Q) ≤ K^×_i/2 + O(log of ratios). This
is not empty: the class-6 example meets it with K^× = 0.81 L.

### 6.2 What survives

The aligned identity (X), for primitive boards.

- **Proof route.** This is THEOREM.md §2 "Finite pairings" verbatim, with S → T and column contents →
  central-row contents, plus one new bullet: at p | c_ii, both marks reduce to (−i, 0) with equal depths,
  so the contribution is exactly v_p(S − D). The dyadic case is the same computation as THEOREM's with
  δ = c(S−D)/(DS).
- **First obstacle.** It controls three of nine entries. The unlocked route would need a mark group whose
  common depth is K^× (the anti-diagonal mark lives on E_{S−D}, in another class in general), and a handle
  on the six entries carried by Δ_ij.

A different route might use the fact that at p | T the two triples are congruent: P_i ≡ ±Q_i mod p, up to
the K_i corrections. That turns merged relations into relations among reduced D-marks. This is a sieve
idea, not a height coupling, and I did not test it.

### 6.3 Summary in one sentence

When the two steps have different squarefree classes, the (2,2) theorem empties the whole classical range of that
surface. When the classes coincide it does not: all six marks lie on one curve, axis ranks (2,3) or (3,3)
are compatible with merged rank 3 or 4, and the coupling extends to only three of the nine cross pairings
(those through the step S − D); the other six are governed by quadratic forms in (m, S, D) with no depth
interpretation, so the method does not reach merged rank ≤ 4 there.

## 7. Not checked

- **No full coincident board, six-square or seven-square configuration.** None is known. The five-square
  cross configurations carry exactly the marks that are paired, so the local identities are fully tested,
  but no Gram of more than two marks was computed on real data.
- **Coincident seven-square configurations** (two full rows and a full column): not searched.
- **Heights over the octic control field:** not computed; only the factorisations in §5.
- **Eight-mark model with diagonal marks:** not examined, including whether the anti-diagonal mark
  couples to K^×.
- **Sieve route via congruent triples at p | T** (§6.2): not tried.
- **Absence claims** (no six-square coincident configuration up to the stated bounds) are inventory only,
  not evidence for any law.
