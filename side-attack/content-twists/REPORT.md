# Content twists of the 128-fold cover: degenerate points, local solubility, reciprocity

Status:
- One written report, refereed by an independent AI agent of another model family ([REFEREE.md](REFEREE.md)). Not peer reviewed.
- Nothing here decides whether a magic square of nine distinct squares exists.
- Code is in [code/](code/). Related material:
  - the cover model: [../detcover/RESULT.md](../detcover/RESULT.md);
  - Note 9: [../note9.md](../note9.md);
  - the manuscript: [../../paper/Manuscript.tex](../../paper/Manuscript.tex).

## 1. Verdict

**TARGET.** No argument can show that every content twist contains a degenerate rational point, and that already fails inside the census range below.

The reason is a theorem. The degenerate rational points of V are exactly the points of the 128 conics over a = 0 or b = 0. Those conics reach only twists whose non-primitive lines are all index rows, or all index columns.

Some twists without a degenerate point are everywhere locally soluble (ELS) and pass the Note-9 tangent-symbol tests. They are the precise places where a global obstruction would still have to be found.

One such twist, a single non-primitive physical middle line with content 417881, has an explicit Brauer–Manin obstruction.

Confidence is high for the proofs below and for the finite calculations, which the referee replayed independently. The full Brauer groups of the remaining targets, and their rational points, are open.

## 2. What was tested

**Board twist.** Notation:
- Index array: cell (i,j) ∈ {−1,0,1}² has value m + i·a + j·b.
- Lines L: three index rows, three index columns, diag, anti.
  - Index row 0 and index column 0 are the physical diagonals ("central").
  - Index diag and anti are the physical middle column and middle row ("middle").
  - The four outer index rows and columns are centred at the physical corners ("outer").
- g_L = 2w + x + y. Use h_L = 2w − x − y when g_L = 0; g_L·h_L = (x − y)².

A rational point lies on the twist X_c of the cover (model in `../detcover/RESULT.md`) with c = (class of g_L)_L in (Q*/Q*²)⁸, modulo the diagonal.

For a positive primitive board with line contents d_L:

> c_L = sf(d_L)·2^{ε_L}, where ε_L = [x_L ≢ y_L mod 4] for the endpoint roots x_L, y_L.

The primitive midpoint is 1 mod 4, so the midpoint of an outer line is ≡ d_L (mod 4). This forces two bits:
- ε_row0 = [d_{col−1} ≢ d_{col+1} mod 4];
- ε_col0 = [d_{row−1} ≢ d_{row+1} mod 4].

Checked on Bremner's seven-square board: row-0 content 5 gives class 5, diag content 17 gives class 34 = 17·2 (`code/validate.py`).

**Sign shifts.** Flipping the root of cell c multiplies the class of g_L by 2 for every line with c as an endpoint, and by −1 for the line with c as its midpoint. This uses the identity (2w + x + y)(2w + x − y) = 2(w + x)². The shifts form a group S of order 128 (modulo the diagonal), and X_c ≅ X_{c·s} over Q.
- S contains the cut space of the complete graph on the four index corners. So the dyadic types belonging to one content pattern are one twist up to isomorphism.
- This includes the eight types of eight-primitive boards, each of which contains a signed trivial square.

**Which contents occur.** A prime p ≥ 5 that divides three roots of a primitive board divides only the cells of one line: the zero set of m + ia + jb mod p is contained in a line, and nonzero area determinants are at most 4. Hence:
- contents are pairwise coprime and prime to 6;
- the six other values are λ·ℓ_L(c), and these must be squares mod p. This gives
  - p ≡ 1 mod 4 on central lines;
  - p ≡ 1 mod 8 on middle lines;
  - p ≡ ±1 mod 8 on outer lines.

**Census range.** At most two non-primitive lines. Each content is squarefree with at most two prime factors, all below 200, admissible for its line type. The census counts labelled classes: both orders of two parallel contents, and row and column patterns separately. That gives **704,124** classes.

**Questions.**
- (a) Is X_c ELS?
- (b) Does X_c contain a degenerate rational point?
- (c) Do the Note-9 tangent symbols obstruct X_c? These are the 28 four-cell relations ∑λ_k X_k² = 0 with d = sf(∏λ_k) ≠ 1, and t_ε = ∑λ_k ε_k X_k. That is 224 coordinates (`../note9.md`, item 4).

## 3. Methods and code

| Step | Method | Code |
|---|---|---|
| Degenerate points | Proof in §6.1. Brute-force control: every primitive (m,a,b) with 0 < m ≤ 400 on the 8 collision lines and the 9 cell lines; 13 triples found, all with a = 0 or b = 0 | `degenerate_check.py` |
| Good primes 5 ≤ q < 49152 | Which of the 128 unit twists X_u have F_q-points (smooth points with all 2⁸ root signs, plus node fibres, where the node's own coordinate is free). Exhaustive over P²(F_q) for q < 2500; sampled until all 128 classes appeared above. For q ≥ 49152 the Weil bound applies (X smooth, b₁ = 0, b₂ = 49150): #X_u(F_q) ≥ q² + 1 − 49150q > 0 | `localimg.c good` → `tables/goodprimes.txt` |
| q = 2, 3 | Image of V(Q_q) in class space: all integer points of a box, all 256 signs. 512 classes at 2 and 64 at 3. Exact by the referee's argument: centre root 1 forces a, b ∈ 8Z₂ or 3Z₃, and the classes are determined mod 64 or 9 | `localimg.c padic` → `tables/img2.txt`, `img3.txt` |
| Content prime p \| d_L | Odd valuation at L forces reduction to the node of L. The other seven unit classes must equal the node's classes up to a common unit; the coordinate of L is free (the cone x² + y² = 2w² carries every class) | `localdata.py` |
| (b), parallel type | Conic search \|p\|,\|q\| ≤ 3000. Then the quartic of §6.1 through its three genus-one quotients V² = uU⁴ + v, mapped to E: Y² = X³ + uvX. Rank zero when ellrank gives upper bound 0 on E or on the 2-isogenous E′: Y² = X³ − 4uvX. If so, every torsion point of E is tested for a lift exactly | `conic.py`, `ranks.py` → `tables/ranks_rows.tsv` |
| (c) | Symbol vectors on primitive root vectors, all unit rescalings at 2 and 3, at ∞, 2, 3 and the content primes. At q ≥ 5 the norm identity t_ε t_ε′ = (unit)·N(l) gives zero (§6.3). Compatibility table of 2-adic × 3-adic classes; explicit witness by linear algebra over F₂ | `bm.py`, `bm2.py`, `law.py`, `apply_law.py`, `law_closed_form.py`, `elementary_law.py`, `witness.py`, `bm_controls.py` |

**Validations.**
- The eight types each carry a signed trivial square.
- The sign-shift identities hold: 0 failures in 1233 tests on conic points and in 4000 tests on F_q-points.
- 625 random rational conic points pass every local test.
- All 1625 tested conic points satisfy the law of §4.4.
- Twists that carry rational points give zero-sum families.
- The 18 conic lifts below are exact.

## 4. Evidence

### 4.1 Local solubility in the census range

| Pattern (≤ 2 lines, contents ≤ 2 primes < 200) | Classes | ELS |
|---|---|---|
| single outer line | 840 | **16** (4 per line: 8977, 8927, 10033, 14351) |
| single central line | 462 | 0 |
| single middle line | 72 | 0 |
| two parallel lines | 253,292 | **1184** |
| one row + one column | 370,182 | 0 |
| any pattern with a middle line | 79,276 | 0 |

Total: **1200 ELS of 704,124**, 600 row patterns and their 600 transposes. With one prime per content, 80 are ELS. The referee regenerated every class independently and matched the ELS set entry by entry.

Where the failures come from:
- the node conditions;
- the **33 small good primes** where some unit twist has no F_q-point: 5, 7, 11, 13, 17, 23, 29, 31, 37, 41, 47, 71, 73, 79, 89, 97, 113, 137, 193, 233, 241, 257, 281, 313, 337, 353, 401, 409, 433, 449, 457, 617, 641. At 17 only 16 of the 128 unit classes occur; at 41, 22; at 73, 36;
- the residue constraints at 2 and 3.

### 4.2 Degenerate points on the ELS row patterns (columns are the transposes)

| Status | Row patterns | Examples (row−1, row0, row+1 contents) |
|---|---|---|
| conic point (exact lift) | 18 | (7,5,1), (41,29,1), (31,41,1), (71,61,1), (23,205,1), (161,689,1), (41,1469,1), (1393,985,1), (17,1,31) and their reflections |
| no degenerate point, proved | **274** | (23,61,1), (71,13,1), (103,101,1), (329,101,1), (79,1,127), single outer (8977,1,1) with 8977 = 47·191 |
| undecided | **308** | (41,101,1), (137,53,1), (41,149,1), (151,53,1); single outer 8927, 10033, 14351 |

A "proved" row has a genus-one quotient of certified rank zero on E or E′, and no torsion point of E lifts. In this range that torsion group is always {O, (0,0)}; its only nonzero point has X = 0, so nothing lifts.

The 274 contain the 142 of the first version of this report and 132 more. Two independent implementations (`ranks.py`; the referee's own code) give the same 274.

The 308 undecided rows have no quotient certified of rank zero: ellrank's upper bound is positive on both isogenous models. That bound does not certify positive rank.

### 4.3 Outside the range

**Single physical middle line with prime content p** (`diagsearch.py`). X_p is ELS exactly when all of the following hold:
- p ≡ 1 mod 8;
- 2 is a quartic residue mod p;
- (p/q) = 1 for q ∈ {5, 7, 13, 17, 29, 31, 37, 41, 47, 313, 641}.

The node condition is exactly the quartic-residue condition: the other g's are 1+I, s(1+I) and 2+s up to squares, with s² = 2, I² = −1, and (2+s)/(1+I) has class [s] (proof by the referee).

Up to 10⁸: 1,439,970 primes ≡ 1 mod 8 → 545 pass the Legendre filter → **276 ELS**. 158 are ≡ 2 mod 3 and 118 are ≡ 1 mod 3. The first are 417881, 872561, 1148681, 1324649; the first ≡ 1 mod 3 is 4555489. None has a degenerate rational point (§6.1).

**Single physical diagonal (central line) with prime content p.**
- ELS for 255 primes below 2·10⁵; the first are **577**, 3001, 3217, 3433, 4513.
- None has a degenerate rational point. The first quotient maps to the fixed curve Y² = X³ + 4X, which has rank 0 and torsion generated by (2, 4). A lift would need A² = B² = pC².

**Single outer line with prime content p.**
- ELS for 815 primes below 2·10⁵; the first are 239, 431, 479, 577, 1151.
- 239 has a conic point (239² + 1 = 2·13⁴).
- 479, 577, 1487, 1583, 1823 and 2111 have none (proved as in §4.2).
- 431, 1151, 1153, 2063 and 2113 are undecided.

### 4.4 Brauer–Manin with the Note-9 tangent symbols

**Projective form.** A single (d, t_ε) is a homogeneous symbol on the root cone, not a class on V: multiplying all roots by 5 changes (6, 4)₂ = +1 into (6, 20)₂ = −1. A product of symbols whose discriminants multiply to a square descends.

The witness below is the projectively defined class

> 𝒜 = (6, t₁ t₂ / x₍₀,₀₎²), with t₁ = 2x₍₋₁,₀₎ + 4x₍₀,₁₎ + x₍₁,₋₁₎ − 3x₍₁,₁₎ and t₂ = x₍₋₁,₁₎ + 2x₍₀,₋₁₎ − 4x₍₁,₀₎ + 3x₍₁,₁₎.

It is unramified on the smooth cover. Near any divisor, each tangent can be traded by the flip identity for one that is a unit there.

The evaluation sets are exact:
- symbol sets of size 8 at 2 and 4 at 3 for every local class;
- one real vector;
- zero at every q ≥ 5, including the content primes (§6.3).

The referee's completeness argument shows these sets are complete, and my sampled sets agree with them. Since all small-place sets are affine over F₂, failure of the zero sum is detected by a projectively defined combination.

**Law.** On classes ELS at 2 and 3, a simultaneous zero sum exists exactly for 8192 of the 32768 pairs (2-adic class, 3-adic class). Equivalently

> χ₁₂(∏_rows d_L) = χ₁₂(∏_cols d_L) = χ₁₂(d_diag) = χ₁₂(d_anti).

The first equality is already forced 2- and 3-adically.

Necessity for boards also follows from two written lemmas of the manuscript (`../../paper/Manuscript.tex`, Section 1):
- the progression law χ₁₂(xyw) = χ₁₂(d_L);
- the sphere law χ₁₂(XYZ) = χ₄(e) = 1 on the four primitive outer physical rows and columns.

Eliminating the root characters gives exactly these relations (`elementary_law.py`). The finite local computation supplies sufficiency for the tested symbol family. All 1200 ELS classes of the census satisfy the law.

**417881.**
- 𝒜 takes the constant values 0 at ∞, 1 at 2, 0 at 3, 0 at 417881, and 0 at every other place.
- The invariants sum to 1/2, so X_c(A)^𝒜 = ∅ and **X_c has no rational point**. No board has exactly this content pattern (one non-primitive physical middle line with content 417881).
- Reflection carries this to the other middle line.
- The same holds for all 158 ELS primes ≡ 2 mod 3 below 10⁸, because the class keys depend only on p mod 24.

**4555489.**
- The 224 raw coordinates have a common zero sum, so every projectively defined combination of the tangent symbols is compatible.
- The same holds for 4769521, 6390721, 6821161, for all 118 ELS primes ≡ 1 mod 3, and for the single central primes 577, 3001, 3217, 3433, 4513.
- This is compatibility with **the tested tangent-symbol family only. The full Brauer group of these twists is open.**

### 4.5 Target list

These twists are ELS, have no degenerate rational point, and pass the tested tangent-symbol family:

1. In range: the 274 row patterns of §4.2 and their 274 transposes.
2. Outside the range:
   - single central content p ∈ {577, 3001, 3217, 3433, 4513, …};
   - single middle-line content p ≡ 1 mod 3 among the 118 primes of §4.3: 4555489, 4769521, 6390721, 6821161, ….
3. In range and undecided for (b): 308 row patterns and their transposes. Each has three genus-one quotients with no rank-zero certificate.

The obstructed case is the single middle-line content p ≡ 2 mod 3 (158 primes below 10⁸, from 417881). The 18 + 18 twists with conic points are closed for reciprocity in the sense of Note 9.

## 5. Controls

- **Trivial square:** the eight-primitive twist is ELS and has a zero sum.
- **Twists with rational points:** 1625 conic points satisfy the law, and 625 pass every local test. These include contents ≡ 2 mod 3 on outer and central rows: 41, 29, 239, 17, 5. Ten such twists give zero-sum families (`bm_controls.py`).
- **Bremner's seven-square board** is a 17-adic point with middle-column content 17 and a 5-adic point with central-row content 5. Using the actual local classes of its two irrational roots, it satisfies the node condition at both primes. This tests the node mechanism only: the rational class vector with contents 5 and 17 and no other content fails both node tests (referee).
- **Number-field board** over Q(√17, √321) (index roots √17, √321, 25, 11, 5√17, 27, 15, 23, 7√17).
  - The referee evaluated 𝒜 there: bits 1, 1, 0, 0 at the four places above 2, and 0 at the place above 3 and at all other places. The sum is 0, so the witness is compatible with this genuine point.
  - No number-field form of the χ₁₂ law is claimed.
  - The degenerate-point theorem uses features of Q (§6.1) and does not transfer.

## 6. Proofs and strategy

### 6.1 Degenerate points

> **Theorem.** A rational point of V with a zero entry or two equal entries has a = 0 or b = 0.

*Zero entry.*
- **Centre zero:** a, −a, b, −b are all rational squares, so a = b = 0.
- **Index edge (1,0) zero:** its row neighbours (1,±1) carry ±b, so b = 0. Then −a and −2a are both squares, so a = 0.
- **Index corner (1,1) zero:** the other entries of its index row are −b (at (1,0)) and −2b (at (1,−1)), and those of its column are −a and −2a. Two nonzero rational squares cannot have ratio 2, so a = b = 0 and then m = 0.

*Equal entries.* (i − i′)a + (j − j′)b = 0 puts (m,a,b) on one of a = 0, b = 0, a = ±b, a = ±2b, b = ±2a.
- On the two 1:1 lines the entries are m + kh with k ∈ {−2,…,2}.
- On the four 1:2 lines they are m + kh with k ∈ {−3,…,3}.

For h ≠ 0 these contain four consecutive distinct squares in arithmetic progression, contradicting Fermat–Euler. The rational points over b = 0 form 64 conics R₋² + R₊² = 2R₀², one for each choice of relative signs in the three rows; a = 0 gives 64 more.

*Twists of conic points.*
- Take a primitive integral root vector. Every root is odd and prime to 3.
- Each column and diagonal through a point of b = 0 uses one root of each magnitude R₋, R₀, R₊ (gcd 1). By the primitive Pythagorean parametrization, its g, or its fallback h, is a signed square or twice one: 2R₀ ± R₋ ± R₊ ∈ {4p², 4q², 2(p ± q)²}.
- A constant row has odd square class equal to the odd part of |R_i|.

So the odd content lives only on index rows, and R_i = ±D_i A_i² with D_i the odd squarefree content and A_i odd. This gives

> D₋² A⁴ + D₊² B⁴ = 2 D₀² C⁴,  A B C ≠ 0.

- A common factor 2 in all D_i cancels from the equation, so the dyadic variant does not matter.
- Each odd prime occurs in at most one D_i, so its support is unambiguous modulo the diagonal.
- Conversely, a point of the quartic gives a constant-row configuration with that content class after a sign adjustment. Its root gcd is a square, by the progression equation.

Consequences:
- A non-primitive physical middle line, or non-primitive lines in two index directions, excludes every degenerate rational point.
- For one non-primitive central line, the first quotient is Y² = X³ + 4X, as stated in §4.3.

### 6.2 The quotients

The three quotients are V² = uU⁴ + v with (u, v) = (2D₋², 2D₊²), (2D₀², −D₊²), (2D₀², −D₋²). The first has U = A/B and V = 2D₀C²/B². Each maps by (X, Y) = (uU², uUV) to E: Y² = X³ + uvX, with X and Y nonzero.

### 6.3 Vanishing at q ≥ 5

For the flip at cell i, t·t′ is a binary quadratic form in the remaining roots. Its leading coefficient is λ_j(λ_i + λ_j) and its discriminant has class d, so (d, t) = (d, t′) + (d, λ_j(λ_i + λ_j)). At q ≥ 5:
- all λ are units, so j can be chosen with a unit leading coefficient;
- a primitive root vector has a unit among any four noncollinear cells, so some sign variant t′ is a unit.

Hence every evaluation vanishes, including at the content primes.

### 6.4 What would turn the targets into theorems

1. **The 308 undecided rows.** One route is rank zero via a full 2-descent, including Sha[2], on the quotients. Another is Chabauty-type arguments on the genus-3 quartic. Its Jacobian splits into the three quotients, so its rank is typically 3–5, above the Chabauty bound. That needs covers or Mordell–Weil sieving.
2. **The clean targets (central 577; middle 4555489).** Compute Br(X_p)/Br₀ beyond the tangent symbols. The algebraic part H¹(Q, Pic X̄_p) changes with the twist through the deck eigenspaces χ with χ(c) ≠ 1. First obstacle: Pic of the 128-fold cover is not known (ρ(V) ≥ 426; b₂ of the cover is 49150). Cheaper next tests:
   - quaternion algebras (d_L, F) with div F split by the twist;
   - the sign and Rédei symbols of `../ksymbols/`, evaluated with `bm2.py`.
3. **The obstruction at 417881** already follows from written manuscript lemmas (§4.4). It can be stated as a corollary: *a board whose only non-primitive progression is a physical middle line has content ≡ 1 mod 3*. The lemmas used have a written proof but no referee report.

## 7. Not checked

- Contents with more than two primes, more than two non-primitive lines, and non-parallel two-line patterns beyond 200. Only single lines were explored there.
- Good reduction of X_c at q ≥ 5 with b₂ = 49150 is used for the Weil step, not re-proved. The orbifold enumeration behind the cover's topology was not rerun.
- For 2500 ≤ q < 49152, "all 128 classes" was found by sampling. This proves existence for those primes but does not enumerate them.
- The 308 undecided row patterns (§4.2) and the open single outer contents 431, 1151, 1153, 2063, 2113.
- Brauer classes other than projectively defined combinations of the 28 tangent symbols: in particular transcendental classes, and the sign and Rédei tests over auxiliary fields.
- A number-field analogue of the χ₁₂ law (§5).
