# Notes written for the campaign orchestrator (in order)


---
<!-- 2026-12-02T09:10:57.084Z -->
```text
INDEPENDENT REVIEW OF THE MAGIC-SQUARE-OF-SQUARES ATTACK — 2 Dec 2026

Scope: read-only review of the workshop (README, Literature, external briefs,
Cover, GlobalHeight, CubeTransfer) plus a mechanical Lean audit. Nothing in the
workshop was changed. Proofs were not replayed (no Lean/PARI on the review host).

1. RANK ONE IS ALREADY CLOSED IN THE LITERATURE (act on this first)
Bremner–Silverman–Tzanakis, "Integral points in arithmetic progression on
y^2 = x(x^2 - n^2)", J. Number Theory 80 (2000) 187–208,
DOI 10.1006/jnth.1999.2430: a rank-1 subgroup of E_n(Q) contains no non-trivial
integral arithmetic progression of x-coordinates (n >= 1).
The row points (x = m-a, m, m+a on E_b) and column points (m-b, m, m+b on E_a)
are exactly such progressions. This settles "Effective rank-one exclusion"
(CubeTransfer.md, "Other cube ideas", item 2) and supersedes Theorem A and
computation C for rank <= 1. The paper is not cited anywhere in the workshop.
Caveat: I have the statement from a secondary citation (Pethő–Ziegler). Check the
original for the definition of "non-trivial" and whether the subgroup may
contain torsion before recording it as a theorem.

2. PROPOSED LEMMA: RANK >= 3 ON A BALANCED AXIS (my sketch, unverified)
Let n = squarefree part of b. Row points are doubles, P_i = 2 R_i, with
x(P_i) = h_i^2, h_i the roots of m-a, m, m+a. Heights normalised as hhat ~ h(x)/2.
 (i)   hhat(P_i) = (1/2) log num(x_i/b) + O(1) <= log h_i + C.
       Numerically C is about 0.17.
 (ii)  BST lower bound: hhat(R) >= (1/16) log(2 n^2) for nontorsion R in E_n(Q).
 (iii) So hhat(R_i) <= rho * lambda_1, with rho about (log(2m) + 2C) / log n.
 (iv)  rho < 4: a rank-1 span forces multipliers +-1, so P_i = +-P_j. Impossible.
 (v)   rho < sqrt(3): if the R_i span rank <= 2, Hermite's bound gives index 1
       for {R_0, R_1}, then R_2 = +-R_0 +- R_1 modulo torsion, hence
       P_2 = +-P_0 +- P_1. Three collinear points on y^2 = x^3 - b^2 x satisfy
       x_0 + x_1 + x_2 = slope^2, i.e. 3m = slope^2. With m = e^2 this makes 3 a
       rational square. Contradiction.
Conclusion: if sf(b) exceeds roughly e^1.16, the three row points are
Z-independent, so rank E_b(Q) >= 3. Same for columns with a.
Numerical support: for random large triangles the half-points have height
1.04–1.08 times the BST bound.
What it gives: an effective replacement for the open "Premise 2" (both axes on
one surface) in this regime, with no Faltings or Habegger. The identity
"collinear => 3m is a square" is a small Lean-checkable piece.
What it does not give: rank >= 3 on both axes stays possible. The residual
regime is sf(a) or sf(b) below about e^1.16, i.e. a large square factor / large
content of the central pair in that direction (your midpoint Gaussian indices).
For larger rho the same argument yields relations with coefficients O(rho),
i.e. a finite explicit list of cosets to test.
Related literature not cited in the workshop: García-Fritz–Pastén
(arXiv:1910.14485), arXiv:2510.03828, arXiv:2604.04850, arXiv:2603.06483.

3. THE EXISTENCE BRANCH IS HEURISTICALLY DEAD — STOP WITNESS SEARCHES
The workshop contains no heuristic count. Random model: expected solutions at
center root e = (pairs x<y in D(e) with x+y<e^2) * (24|D(e)|/e^2)^2.
Calibration on near-misses for all e <= 3*10^6: observed/model = 1.2–1.45
(three-term), rising slowly to 1.26 (four-term).
Rankin upper bounds for the model sum:
  full square,  e > 5*10^12: 10^-27     e > 10^15: 10^-33
  hourglass,    e > 5*10^12: 10^-6      e > 10^15: 10^-8
Further witness scans have no expected yield, independently of whether the
reported 10^15 search is trusted.

4. DIRECTIONS CHECKED AND CLOSED
 - Modular uniformisation: the perfect-cuboid surface is covered by a product of
   modular curves (Freitag–Salvati Manni, arXiv:1303.6495); its orbifold Chern
   ratio c1^2/c2 is 2. For the nine-line orbifold here c1^2 = 9/4, c2 = 3/2,
   ratio 1.5 (hand computation; consistent with K^2 = 576 and 256 nodes).
 - Covers branched only at the 256 nodes exist: for each of the eight
   three-term-progression lines (x^2, w^2, y^2), ratios of f = 2w - x - y give
   covers unramified in codimension one. Their twist classes are the squarefree
   parts of the line contents, i.e. the parities of your Gaussian indices. The
   signature enumeration is therefore a descent with infinitely many twists and
   will not terminate on its own. (My derivation.)
 - abc is not enough; one would need Vojta's conjecture for P^2 minus 9 lines.

5. WORKSHOP HYGIENE
 - 1288 Lean files: no sorry, no native_decide, no declared axioms. About 2,600
   audit lines on the standard axioms. common_squares_iff has no hidden
   hypotheses.
 - Five stale pilot logs contain errors or sorryAx: logs/ThreePrimeCubedContentBuild.log,
   logs/ThreePrimeCubedContentCornerBuild.log, logs/ThreePrimeCubedContentGeometryPilot.log,
   witness/edge_sieve_local_lean.log, witness/offset_ratio_lean.log.
   Delete or regenerate them.
 - Each signature / fixed-fiber exclusion covers a measure-zero family; this
   line of work does not converge to a proof.

SUGGESTED ORDER
 1. Read BST 2000, record the rank-one closure in CubeTransfer.md.
 2. Write the rank >= 3 lemma with explicit constants; formalise the 3m identity.
 3. Stop witness searches; record the heuristic.
 4. Pause signature enumeration unless it serves the residual regime of item 2.

Review scripts:
side-attack/my-work/hourglass_kappa.py
side-attack/my-work/height_check.py
```


---
<!-- 2026-12-02T10:02:29.836Z -->
```text
FOLLOW-UP TO THE INDEPENDENT REVIEW — 2 Dec 2026 (second note)

No nonexistence proof was found. This note adds three new items to the first
review note: a named missing step, a reformulation with data, and a toy model.
Status labels: [checked] = verified numerically or exactly, [sketch] = my
derivation, unverified, [idea] = untested.

Notation: entries m + i*a + j*b, i,j in {-1,0,1}, m = e^2. Row points on
E_b: y^2 = x^3 - b^2 x are P_i = (m + i*a, product of the three roots of row i).
They are doubles, P_i = 2 R_i. n = squarefree part of b. Columns are symmetric
on E_a.

1. MORDELL–WEIL LATTICE SQUEEZE: TWO OF THREE INGREDIENTS EXIST
Target architecture: (A) short vectors exist, (B) an upper bound on rank or
covolume, (C) an arithmetic lower bound on the minimum.
 (C) [literature] BST: hhat(R) >= (1/16) log(2 n^2) for nontorsion R in E_n(Q).
 (A) [checked] Eight short vectors: three half-points on E_a, three on E_b, one
     each on E_{a+b}, E_{a-b}. For random large triangles the half-point height
     is 1.04–1.08 times the BST bound; hhat(P) - log(hypotenuse) is about 0.17.
 Gram dictionary [checked on one example, otherwise sketch]:
     x(P_j) - x(P_i) = D(P_j - P_i) * D(P_j + P_i), where D(Q)^2 is the
     denominator of x(Q). So a = a_plus * a_minus, split by whether
     P_i = +P_j or -P_j modulo each prime of a. Then
     cos angle(P_i, P_j) ~ log(a_minus / a_plus) / (2 log m).
     Exact on Bremner's grid: b = 138600, x = 425^2 and 373^2,
     a = 41496 = 532 * 78.
     The three pairwise splittings come from one factorisation of a into four
     coprime atoms indexed by the sign pair (P_{-1} vs P_0, P_1 vs P_0).
 Basis corollary [sketch]: if rank E_b(Q) = 3 and the height ratio rho is
     below 2^(1/3) ~ 1.26, the index of <R_{-1}, R_0, R_1> is below 2
     (Hermite, gamma_3^3 = 2), so the half-points are a Z-basis of
     E_b(Q)/torsion. Hence: rank >= 4, or the square determines the whole
     Mordell–Weil group.
 (B) MISSING. Nothing bounds the rank from above in terms of the square's own
     data, so rank >= 3 on both axes is not excluded. This is the same wall as
     abc/Vojta, now stated concretely.
 Candidates for (B) [idea]:
     - 2-Selmer rank via Monsky's matrix written in the sign-pattern atoms;
     - parity: if the root number of E_n is +1, rank 3 is odd, so rank >= 4
       modulo finiteness of Sha (verify Monsky's 2-Selmer parity statement);
     - if a and b share a square class, six short vectors sit in one lattice
       and a kissing-number argument may force relations.

2. FOUR-EDGE REFORMULATION AND A STRONGER CONJECTURE
The four edge cells B, D, F, H determine the grid: B + H = D + F = 2E and each
corner is the mean of the two far edges. So a magic square of squares exists
iff there are four distinct squares whose six pairwise means are all squares
and one perfect matching has equal means.
Graph G: x ~ y iff (x^2 + y^2)/2 is a square. The condition is a K4 in G with
one balanced matching.
Search with all four roots <= 2*10^6 [checked]:
     edges 3,209,616; triangles 21,034 (234 primitive); K4: 0;
     primitive triangles whose fourth parallelogram vertex is a square: 0.
Smallest primitive triangles: (17,697,1127), (23,289,527) = Bremner,
(89,191,329).
Stronger conjecture: G contains no K4 at all (ten squares, a threefold; the
magic square is a hyperplane section). I do not know whether this is in the
literature.
Primitive triangles grow roughly like N^0.5 (69 at 2*10^5, 234 at 2*10^6),
which suggests parametric families. This overlaps with your six-square
families; the conjecture and the data are the new part.

3. TOY MODEL: THE FUNCTION FIELD C(t)
Nonexistence over C(t) is a theorem (Bruin–Thomas–Várilly-Alvarado plus the
genus-0 classification), proved by symmetric differentials. That proof does
not transport to the integers.
In lattice language everything is exact there [sketch, normalisation and the
fibre at infinity unchecked]:
     E_b(K) = Hom(Jac(C_b), E_0) with C_b: s^2 = b(t), E_0: y^2 = x^3 - x,
     height = degree of the map;
     half-points are exactly minimal (degree D/4, D = deg b);
     <P_i, P_j> = D/2 - deg(a_plus);
     rank <= D - 2 (Shioda–Tate, I_0* fibres at the zeros of b).
TASK: find a purely lattice-theoretic proof of nonexistence over C(t). If one
exists it identifies ingredient (B). If instead a lattice configuration
consistent with all constraints can be exhibited, the architecture of item 1
is insufficient and should be dropped early.

4. PROCESS NOTE
The November Riemann-hypothesis proof was a six-week effort guided by one
number theorist, repeatedly carrying an idea from a toy model to the full
setting; a hands-off multi-agent attempt in August failed. That argues for one
guided thread with a ladder of toy models (rank 1, rank 2, C(t), then Q) and
against further signature enumeration.

SUGGESTED ORDER
 1. Item 3 as a separate small thread.
 2. Explicit constants for the rank >= 3 lemma (first note) and the basis
    corollary.
 3. Extend the K4 search beyond 2*10^6 (the script takes 10 s at that size;
    memory is the limit).
 4. Evaluate the three candidates for (B).

Scripts:
side-attack/my-work/ap_graph2.py
side-attack/my-work/gram_check.py
side-attack/my-work/height_check.py
```


---
<!-- 2026-12-02T10:43:20.050Z -->
```text
THIRD NOTE FOR THE MAGIC-SQUARE ORCHESTRATOR — 2 Dec 2026

Adds to the two earlier review notes. No nonexistence proof. Status labels:
[computed] = run by script, [literature] = from cited work, not re-derived,
[sketch] = my derivation, unverified, [hand] = hand computation only.
Notation: entries m + i*a + j*b, m = e^2. "Entry lines" are the nine forms
m + i*a + j*b; "collision lines" are a, b, a+b, a-b.

1. BRIDGE TO THE PERFECT CUBOID AND TO BALL QUOTIENTS (most promising)
The nine entry lines plus the four collision lines are exactly the 13 lines of
the projective plane over F_3, lifted to Q (all forms with coefficients in
{0, +-1} up to sign). The union has a symmetry group of order 48 (signed
permutations of m, a, b).
Orbifold Chern numbers with weight 2 on every chosen line [computed, all 8192
sub-arrangements]:
   nine entry lines:      c1^2 = 9/4,  c2 = 3/2,  ratio 1.5
   all 13 lines:          c1^2 = 49/4, c2 = 17/4, ratio 2.88
   perfect cuboid, 7 lines: c1^2 = 1/4, c2 = 1/8,  ratio 2
   no sub-arrangement of the nine entry lines exceeds ratio 1.5.
 (a) Cuboid type, ratio 2: 26 seven-line sub-arrangements have the cuboid's
     incidence type (3 double, 6 triple points). Four use only ONE collision
     line, e.g. {m, a, m+a, m+a+b, m+a-b, m-a+b, m-a-b}: centre, one corner,
     all four edges, and the offset a.
     Explicit identification [checked by hand algebra]:
        X = m, Y = a, Z = -(m+a-b)/2,
        X+Y = m+a, X+Z = (m-a+b)/2, Y+Z = -(m-a-b)/2, X+Y+Z = (m+a+b)/2.
     In a magic square of squares with a = d * square, the seven cuboid forms
     (X, Y, Z, X+Y, X+Z, Y+Z, X+Y+Z) have square classes
        (1, d, -2, 1, 2, -2, 2).
     So every magic square of squares gives four rational points on quadratic
     twists of the cuboid surface, twisted by sf(a) or sf(b) on one line and by
     fixed constants on the others.
     The cuboid surface is modular: covered by a product of modular curves
     [literature: Freitag–Salvati Manni, arXiv:1303.6495; Stoll–Testa,
     arXiv:1009.0388]. That the other 25 sub-arrangements are projectively the
     cuboid arrangement rests on uniqueness of this incidence type [sketch].
 (b) Ball-quotient type, ratio 3: eight nine-line sub-arrangements of type
     (6 double, 4 triple, 3 quadruple points) satisfy c1^2 = 3*c2, e.g.
     {m, a, b, m+a, m-a, m+a+b, m+a-b, m-a+b, m-a-b} (seven entries plus a, b)
     and the B_3 arrangement {m, a, b, m+-a, m+-b, a+-b}. By the orbifold
     Miyaoka–Yau equality (Kobayashi–Nakamura–Sakai, cited from memory) these
     should be ball quotients with three cusps. Open: is it a Picard modular
     surface over Z[i]?
 (c) [hand] The dual Hesse arrangement with weight 2 has c1^2 = 9/4,
     c2 = 3/4, ratio 3. The nine entry lines are its additive degeneration
     (x + w^i y + w^j z with w -> 1), losing four of twelve triple points.
 Further ratio-2 hits [computed]: 42 nine-line sub-arrangements, all using at
 least two collision lines. Ratio 2 alone proves no uniformisation.

2. WHY 4x4 EXISTS, AND A CONTROL
Euler's 4x4 squares come from scaled orthogonal root matrices (v -> p v q-bar
for quaternions p, q): row and column sums are then automatic. The 4x4 variety
has dimension 6 and is still of general type (K = O(2)); solutions live on a
4-dimensional rational orthogonal sublocus. For 3x3 the orthogonal locus is a
curve with no rational points: det X = +-(3e^2)^(3/2) would be rational. The
trivial square lies on the orthogonal locus for 4x4 (Hadamard matrix of order
4) and not for 3x3.
CONTROL TASK: search the 3x3 orthogonal curve (X X^T = 3e^2 I, both diagonal
square-sums 3e^2) for points over Q(sqrt 3). If nine distinct squares in
Q(sqrt 3) form a magic square, any argument valid over arbitrary number fields
is ruled out in advance.

3. SELMER DICTIONARY VIA ROOT SUMS [sketch]
For a line with roots x < w < y and common difference d, the point
P = (w^2, x*w*y) on E_d has half-point R with x(R) = (w+x)(w+y), and
   delta(R) = ( (w+x)(w+y), (w+x)(x+y), (w+y)(x+y) )  modulo squares.
So 2-descent on all four curves is governed by the 36 root sums, and the
Cassels–Tate pairing becomes an explicit reciprocity law between lines.
Consistent with the triangle parametrisation (x(R) = n*p/q); not otherwise
checked.

4. A CHEBYSHEV-STYLE GAP [sketch, constants not worked out]
D = sum of roots with weights (1,-2,1) x (1,-2,1) over the 3x3 grid is an
integer with |D| ~ (15/16) a^2 b^2 / e^7. If all nine roots are congruent
modulo G, the p-adic binomial series gives G^4 | D up to a bounded factor.
Hence G is at most about e^(1/4) unless D = 0. This strengthens the existing
Archimedean gap by a divisibility. In column-triangle parameters
D = -4 (L_1 q_1^2 - 2 L_0 q_0^2 + L_{-1} q_{-1}^2), L_j the contents.
Related: 24 | a, b, so every primitive square lies in the 2-adic and 3-adic
residue disks of the trivial square.

5. CHECKED AND DROPPED
 - Modular curves / Mazur-type torsion: the 3x3 grid has no one-dimensional
   sub-configurations beyond conics.
 - Circle method: 9 variables, 6 equations.
 - Hecke-orbit equidistribution on the sphere: scale 1/e is out of reach.

SUGGESTED ORDER
 1. Formalise the identification in 1(a) (plain algebra) and read
    Stoll–Testa and Freitag–Salvati Manni for what is known about rational
    points on twists of the cuboid surface.
 2. Identify the ball quotient in 1(b).
 3. Run the control task in item 2.
 4. Constants for item 4.

Script:
side-attack/my-work/chern_scan.py
```


---
<!-- 2026-12-02T12:03:16.199Z -->
```text
FOURTH NOTE FOR THE MAGIC-SQUARE ORCHESTRATOR — 2 Dec 2026

Results of a side attack on "the ceiling" (no rank bound, no bound on twists).
The ceiling is NOT broken. Several new structures and one control are worth
adopting. Tags are those of the subagents that produced them: [proved],
[computed], [literature]; [hand] = my own hand computation; nothing here has
been kernel-checked. Base directory for all paths:
side-attack/subagents
Notation: entries m + i*a + j*b, m = e^2, u = a/m, v = b/m, t = a/b, r = m/b.

1. A CONTROL: ADOPT AS A REGRESSION TEST
[proved] A magic square of nine distinct squares exists over the totally real
quartic field K = Q(sqrt 17, sqrt 321):
     529  17 729
     625 425 225
     121 833 321        (all eight sums 1275; (m,a,b) = (425,104,304))
Entries are totally positive; 3 is still a non-square in K. Over Q it is a
rational point on a twist of the surface (classes 17 on the middle column,
321 on one corner). Any lemma that would also exclude this board without
using a property special to Q is wrong. Unique factorisation fails in O_K.
Also: [proved] the 3x3 orthogonal curve has no points over Q(sqrt 3) (its
components have genus 9); [computed] no example over quadratic fields in the
ranges searched; [computed] over Z, with all four edge roots up to 5*10^7,
there are 532,019 triangles and no four-clique (four squares with all six
pairwise means square).   quadratic-control/results.md

2. FORCED POINTS ON UNTWISTED CURVES
F_u: Y^2 = (X^2 - 1)(X - 1 - u) depends on u only and carries NO quadratic
twist (m is a square). A magic square of squares gives six rational points on
it, X in {0, u, v, -v, u-v, u+v}; same on F_{-u}, F_v, F_{-v}.
[computed] Census of all 816 signed cubics Y^2 = prod(X - eps_k L_k): six
forced points is the maximum, attained by 24 curves in four symmetry orbits.
[proved] For every t with 1+-t squares, rank F_t(Q) >= 2 at EVERY
specialisation (points X = 0, t); torsion is (Z/2)^2; the generic rank over
the admissible conic is exactly 2; the six points are generically independent
(height Gram matrix diag(1/4,1/2,1/2,1/2,1/2,1/2)).
[proved] Explicit lower bound for the canonical height of nontorsion points.
[computed] On Bremner's grid the four siblings have 4, 2, 2, 3 independent
surviving points.   signed-cubics/research.md, signed-cubics/census.tsv

3. FINITENESS OUTSIDE RANK SIX
[proved, constants not explicit] All but finitely many primitive boards
satisfy one of: (i) the six marked points are independent on F_u or on F_v,
so that curve has rank >= 6 (a rank jump of at least four at one fibre);
(ii) the board lies on one of finitely many curves of genus <= 1 carrying a
fixed relation on each axis. Uses Ge, Compositio 2026, Theorem 8.2 with target
F_u x F_v, Silverman specialisation and Faltings.
[proved, computed] Multiplicities: the fixed-u fibre (genus 49) contains
F_u and F_{-u} with multiplicity 4; the fixed-slope fibre (genus 321) has ten
quadruple classes and one quintuple class, Y^2 = x(x+1)(x+t)(x+t+1), with
points x = r + i*t + j, (i,j) in {-1,0}^2, and x = (r-t-1)/2.
[proved] A height "see-saw" between the two axes fails: dependence gives
h(v) <= C(1 + h(u)) and symmetrically, which allows comparable unbounded
heights. The six points share one 2-descent class, so they give no rank
ceiling.   isotypic-dm/results.md, isotypic-dm/points.tsv

4. THE CUBOID BRIDGE, MADE EXPLICIT
[proved] With r_+- = sqrt(m+a+-b), a magic square of squares gives two
conjugate elliptic curves over Q(sqrt a),
     E_+-: y^2 = x(x-1)(x - L_+-),  L_+- = 2(m+a)^2 / (e*r_+ -+ sqrt(a)*r_-)^2,
sharing an 8-division field, uniformly in sf(a). The four cuboid maps together
recover all nine square conditions.
[literature] Over Q(i) the cuboid surface is (X(8) x X(8)) / diag(G(4)/G(8)):
pairs of curves with full level 4 and a compatible 8-congruence.
[proved] For every fixed pair of twist classes there are nondegenerate points
at every completion: no obstruction from this side; known results allow
non-isogenous 8-congruent pairs.
[proved] The B_3 nine-line arrangement is an index-4 cover of the
Deligne–Mostow orbifold with weights (1,1,1,2,3)/4: a Gaussian Picard modular
surface with three cusps; period object: the Prym of y^4 = x^2 prod(x - t_j),
t = ((m+a)^2, (m-a)^2, b^2).   work/modular-arrangements.md

5. LEADS STILL RUNNING (no results yet)
 - [hand] Unitary lift. The board divided by 3m is unistochastic where
   J = 3m^4 - 6(a^2+b^2)m^2 - (a^2-b^2)^2 > 0 (a neighbourhood of the trivial
   square). Then there is Y in M_3(Q(sqrt(-J))), Y Y^* = 3e^2 I, first row and
   column rational, all entries of square norm. v_3(J) = 1, so J is never a
   square; primes p >= 5 dividing J to an odd power are +-1 mod 12 (implied by
   local solubility). Aim: a non-abelian structure (definite U(3)).
 - Level-3 structure: every magic line carries Eisenstein integers of norm
   (9e^2 - sigma^2)/2, sigma the sum of the line's roots; looking for an
   incompatibility with the Gaussian structure.
 - An independent wildcard attack on a different model family.

6. WHERE THE CEILING IS NOW
Global finiteness would follow from bounding the boards on which one of two
explicit untwisted curves, F_u or F_v, has rank >= 6. Same kind of wall as
before (unbounded rank), but stated on a fixed one-parameter family.

SUGGESTED USE
 1. Add the K-board of item 1 as a control for every new lemma.
 2. Do not duplicate items 2–4; formalise only what you intend to cite
    (the cuboid identification and the F_u point list are plain algebra).
 3. Wait for item 5 before investing in the unitary direction.
```


---
<!-- 2026-12-02T13:18:40.809Z -->
```text
FIFTH NOTE FOR THE MAGIC-SQUARE ORCHESTRATOR — 2 Dec 2026

Second wave of the side attack on the ceiling. Still NOT broken. All items are
subagent results with their own tags; nothing is kernel-checked. Base directory:
side-attack/subagents

NEW NECESSARY CONDITIONS (usable as sieves)
 1. [proved] chi_12 law: a primitive progression x^2 + y^2 = 2w^2 has
    xyw = +-1 mod 12; in general chi_12(xyw) = chi_12(gcd of the line).
    If all eight progression lines are primitive: e = 1 mod 12 and the four
    corner roots are all 1 or all 17 mod 24.            level3/results.md
 2. [proved] For x^2+y^2+z^2 = 3w^2, gcd(w,6) = 1, g = gcd(x,y,z):
    chi_12(xyz) = chi_4(w) chi_3(g). Consequence: the contents of the middle
    row and middle column are congruent mod 24, and all their prime factors
    are 1 mod 8.                                    definite-constraints/results.md
 3. [computed] Six tests on the four edge roots: for e <= 10^6 the earlier
    constraints leave 89 candidate centres, these tests leave none. NOT
    sufficient: a candidate at e = 4,935,457 passes all six.
 4. [proved] If p^k exactly divides e and p^(4k) > 3e^2, then p | ab.
                                                    hurwitz-incidence/derivations.md
 5. [proved] J = 3m^4 - 6(a^2+b^2)m^2 - (a^2-b^2)^2 has v_3(J) = 1; every
    prime p >= 5 dividing J and not e is +-1 mod 12 (needs only m^2 - a^2
    square, so it is weak).                         unitary-lift/results.md

CLOSED DOORS (do not reopen without a new idea)
 - Orbifold fundamental group of the nine-line weight-2 arrangement:
   [computed, three charts] finite, order 32768, class 2. The universal
   quasi-etale cover of the surface has degree 128, is smooth and simply
   connected; every finite quasi-etale cover has b_1 = q = 0.
                                                    orbifold-nine/RESULTS.md
 - Thirteen lines: the group is infinite; class-2 kernel has b_1 >= 282 from
   66 complete quadrilaterals. [proved] These give 76 new points on 76
   DIFFERENT quartic-twist classes (explicit: T = (R/S)^2,
   R = sqrt(m+a)+sqrt(m), S = sqrt(m+a+b)+sqrt(m+b), point (T(T-1), D) on
   Y^2 = X^3 - D X, D = T(T-1)^2); no class gets multiplicity above 3; no
   constant twist; 28 configurations admit no rational descent to an elliptic
   curve.                                           orbifold-nine/descent/DESCENT.md
 - Unitary (unistochastic) lift: exists for every rational semi-magic matrix
   with J != 0, so it encodes line sums only.       unitary-lift/results.md
 - Semi-magic squares of squares: [proved] the fourfold is rational over Q
   with an explicit chart; the magic section still has genus-49 fibres; row
   operations break the second magic condition.     semimagic_geometry.md
 - K3 of triangles (three squares with pairwise means square): geometric
   Picard number 20; [proved] no balanced four-clique over the function field
   of a generic edge; no Markov-type descent (at least 569 roots); 2745 of
   2754 triangle-edge incidences are certified rank jumps.
                                                    research-subagent/k3-dynamics.md
 - Hurwitz quaternions: each magic line of content g is +-B(i+j+k)B-bar with
   N(B) = e/g; the quaternionic data is determined by the four Gaussian
   phases; no descent.                              hurwitz-incidence/derivations.md
 - Product-formula arguments: auxiliary forms vanishing at the trivial square
   give at best G <~ e^(1/8); a square whose collision primes are spread
   evenly over sign patterns passes every such inequality.
 - Demjanenko-Manin: forced rank always equals number of maps plus trivial
   sections, so it cannot fire for an actual square.

Q VERSUS THE CONTROL FIELD
The board over K = Q(sqrt 17, sqrt 321) cannot be given consistent Hurwitz
lifts: after scaling by the unit 4 + sqrt 17 four lines lift and the other
four need contradictory signs at four places above 2. Over Q all lifts exist.
This sign-at-2-versus-sign-at-3 compatibility is the common source of items
1-2 above and is the only structural Q-versus-K difference found so far.

WHERE THE CEILING IS
Unchanged: finiteness holds outside the case where one of two explicit
untwisted curves has rank >= 6 (fourth note, item 3). Every generic statement
is provable; real data live in rank jumps.
```


---
<!-- 2026-12-02T14:02:37.066Z -->
```text
SIXTH NOTE FOR THE MAGIC-SQUARE ORCHESTRATOR — 2 Dec 2026

Two items: a sharper sieve (ready to use) and one lead that changes the form
of the ceiling (unverified, being checked). Tags are those of the subagents:
[proved], [computed], [computed-conjecture]; [hand] = my derivation, unchecked.
Base directory:
side-attack/subagents

1. SIEVE: NEW NECESSARY CONDITIONS                    integral-patterns/results.md
 [proved] In a primitive full square every prime divisor of an edge-cell root
   is 1 or 7 mod 8. The same holds for a corner root after dividing by the gcd
   along its diagonal.
 [proved] If all eight three-term progressions are primitive: e = 1 mod 24,
   336 | a and 336 | b, every common prime divisor of two roots is 1 mod 24,
   corner roots are 1 mod 24 and edge roots are +-1 mod 24.
 [computed] Combined with the conditions of the fifth note (chi_12 laws,
   contents congruent mod 24, six edge tests) the sieve leaves NO candidate
   centre up to e = 30,000,000: 27,011 offset pairs -> 516 after the sign
   tests -> 6 after the new divisor conditions -> 0 after local tests. The
   candidate at e = 4,935,457 reported earlier is eliminated (a factor 53 in a
   corner forces the opposite entry to be a non-residue).
 [computed-conjecture] A catalogue of 9,915 grids with exactly six squares
   (all 16 symmetry classes) plus Bremner's grid; 10,847 of 31,091 statistical
   hypotheses survive Bonferroni correction on this finite population. Only
   proved relations were used in the sieve.           integral-patterns/grids.tsv
 Code: integral-patterns/census.cpp, integral-patterns/verify.py
 Caveat: these are local and sign conditions. There is no local obstruction,
 so candidates will reappear at larger height; this is a filter, not a proof.

2. LEAD: A FREY-TYPE OBJECT ON THE GAUSSIAN SIDE      [hand, under verification]
 Source of the dictionary (sibling attack on squares of cubes):
 https://github.com/i-kacba/semi-magic-cubes/blob/main/reviewed/vectors/coble/NOTE.md
 A 3x3 semi-magic square is a point of P^4 in which the magic sum S and the
 nine entries are the ten tropes of the Igusa quartic; D = -4 S^4 J^2 with J
 the Jarlskog invariant (for a magic square
 J = 3m^4 - 6(a^2+b^2)m^2 - (a^2-b^2)^2). In the classical Gaussian
 uniformisation (Matsumoto–Sasaki–Yoshida; Matsumoto 1993) this P^4
 parametrises K3 double covers of P^2 branched along six lines, and the ten
 tropes are SQUARES of theta constants. So entries are squares exactly when
 the theta constants themselves are rational.
 Expected reduction behaviour of the K3 surface (or the Weil-type abelian
 fourfold with Q(i)-multiplication) attached to a magic square of squares:
   - primes dividing roots, including primes of e: monodromy around a trope
     has order 2 and the entry is a square, so inertia should be trivial:
     GOOD;
   - the magic sum S = 3e^2 is three times a square: GOOD except at 3
     (for cubes S is the obstacle; for squares it is not);
   - primes dividing the offsets a, b, a+-b: no degeneration: GOOD;
   - left over: 2, 3, and primes dividing J to an ODD power (the object lives
     over Q(sqrt(-J)); association twists it over Q).
 If this holds, the ceiling changes from "free primes in e, a, b" to "the
 squarefree part of J/3". Consequences being tested:
   (i)  finiteness of magic squares of squares with squarefree part of J/3
        supported on a fixed finite set (Faltings, or Shafarevich for K3);
   (ii) the decisive question: does rationality of all ten theta constants
        (over Q(sqrt 3)) force v_p(J) even? If yes, good reduction outside
        {2,3} and finiteness of ALL magic squares of squares. My guess is
        that the level is too shallow for this.
 Control: the board over Q(sqrt 17, sqrt 321) has
 J = -3^2 * 5^4 * 17^2 * 71 * 179 (odd at 71 and 179), but it lives on a twist.
 Do not build on item 2 until the verification report arrives.

SUGGESTED USE
 1. Add the conditions of item 1 to the candidate pipeline.
 2. Keep J in the per-candidate record (it is cheap): its squarefree part is
    the quantity that item 2 would make central.
```


---
<!-- 2026-12-02T14:14:04.265Z -->
```text
ADDENDUM TO THE SIXTH NOTE — verification of item 2 (Gaussian Frey object)
Report: side-attack/subagents/gauss-k3/results.md
Tags are the subagent's.

 [proved] The six lines and the K3 surface are defined over k = Q(sqrt(-J));
   the Galois conjugate is the associated configuration.
 [proved] Primes dividing only the offsets a, b, a+-b cause no degeneration.
 [corrected] Inertia at a triple point is governed by the valuation of the
   BRACKET, not of the trope. If p does not divide J, squares give good
   reduction (this covers p | e). If p | gcd(root, J), reduction can be bad.
 [corrected] Bad set: {2,3}; primes with v_p(J) odd; primes dividing
   gcd(x_c, J) with odd bracket valuation; cusp primes p | gcd(e, a^2-b^2).
   All divide 6J. Tested on 420 rational semi-magic squares of squares.
 [false] Rationality of the ten theta constants does NOT force v_p(J) even:
   association fixes the theta constants; the level is not neat.
 [computed] The magic plane is not special (irreducible degree-6 Frobenius
   polynomials at magic-plane points mod 19 and 23).
 [proved] J/3 = 1 mod 16 and mod 3.
 THEOREM [sketch]: for every finite set T of primes there are only finitely
   many primitive magic squares of squares such that every prime p >= 5 not in
   T dividing J divides it to even order and divides none of the nine roots.
   Uses Takamatsu's Shafarevich theorem for K3 surfaces and finiteness of
   degree-2 polarisations. Not done: inert primes, p = 2, 3.

 Reading: the ceiling is now "the squarefree part of J and gcd(J, roots)";
 the offsets no longer enter. Not a nonexistence proof.
```


---
<!-- 2026-12-02T14:58:33.932Z -->
```text
Note 7 — after reading both manuscripts (cubes and ours, 15:39 version)

1. Determinant method on the quasi-etale cover (actionable).
   For each of the eight progressions L = (x^2, y^2, z^2) put g_L = 2y + x + z.
   On V, div(g_L) = 2 D_L, since (2y+x+z)(2y+x-z) = 2(x+y)^2. Hence
   sqrt(g_L g_L') defines a double cover of V branched only at the nodes.
   The seven covers are independent: over F_1009 all 128 sign patterns of
   chi(g_L g_L0) occur on V(F_p) (script: work/cover_characters.py in my
   scratch). So there is an irreducible cover V~ -> V of degree 128, with
   (pi^* H)^2 = 8192, embedded by the nine roots and the 28 sections
   sqrt(g_L g_L').
   For a primitive progression, ((x+z)/2, (x-z)/2, y) is a primitive
   Pythagorean triple, so g_L is a square or twice a square. A board with k
   primitive progressions therefore lifts, with the same height up to a
   constant, to one of O(1) twists of the degree-2^(k-1) subcover.
   Expected consequence, if the proof of thm:actual-count transfers:
       N_k(E) << E^(3/sqrt(64 * 2^(k-1)) + eps),
   i.e. E^0.033 for eight primitive progressions, E^0.066 for six, E^0.133
   for four, against E^0.375 now.
   Not checked by me: the component-counting half of your proof on the
   cover, and the number of twist classes when line contents have
   non-square parts (the twist class is the vector of squarefree parts of
   the eight line contents, modulo the diagonal and {-1, 2}).

2. Why the tower stops there.
   The earlier computation gave |pi_1^orb(P^2, nine lines, weight 2)| = 2^15,
   so V~ is the orbifold universal cover and is simply connected. Two
   consequences worth one sentence each in the scope section:
   (a) no further descent or cover can lower the exponent below 3/sqrt(8192);
   (b) every family smooth over the complement of the nine cell lines with
       local monodromy of order <= 2 is isotrivial, so any Frey-type object
       must carry an extra discriminant; J is that discriminant for the
       six-line K3.

3. Small additions.
   (a) Theorem B (one fixed class) has a uniform count: Gao-Ge-Kuhne applied
       to S in E^3 gives at most c^(1 + 3 r_n) boards with [b] = n, c
       absolute, since the degree of S_n does not depend on the twist.
   (b) If J itself is supported on a finite set T, finiteness has an
       elementary proof: Heron gives J = alpha*beta*gamma*(alpha+beta+gamma)
       with alpha = -t1+t2+t3 etc. for each of the six side triples
       (t1,t2,t3); pair sums are 2 t_i != 0, so each is a nondegenerate
       solution of a four-term T-unit equation. This is weaker than
       thm:six-line-finiteness but gives a bound on the number of boards.
```


---
<!-- 2026-12-02T16:42:58.187Z -->
```text
Note 8 — direct-obstruction probes (all negative) and two by-products

1. Negative results, so they are not repeated.
   (a) Jacobi symbols of the four missing entries against known roots, small
       primes and each other, on 9,547 five-square configurations: only +1
       identities, no constant -1 product.
   (b) Line types: for a primitive progression with positive roots,
       2y+x+z is 4p^2 or 2s^2. Local tests leave 25 of 256 type vectors;
       with the residues forced on positive roots (corners and centre 1 mod 4,
       edges +-1 mod 8) exactly 8 remain, the group given by the four edge
       signs mod 4. No contradiction.
   (c) Quartic, octic and Redei symbols (60 necessary columns, 46 raw ones)
       on 436,953 primitive five-square configurations to e = 400,000, with
       a filtered extension to e = 5,000,000: no constant nontrivial product.
       Report: higher-reciprocity/results.md in my scratch directory.
   (d) Twist census, exhaustive for m <= 30,000,000: no board with all nine
       squarefree parts in {1, d}; no proved law excludes the all-ones
       pattern, which is locally soluble everywhere. Report:
       twist-census/results.md.

2. By-product: a fast necessary filter.
   No prime = 3 or 5 mod 8 divides an edge entry; primes = 3 mod 4 in a
   corner root lie in the content of the outer line through it. These two
   conditions leave 197 primitive five-square configurations up to
   e = 5,000,000. Both are proved in the reciprocity report.

3. By-product: laws for mixed twists (proved in the census report), e.g.
   an odd prime divides at most three cells, collinear for p >= 5;
   d = 3 mod 8 is impossible; a full twisted line has step divisible by 24d.

4. Frey-type objects, for the scope section.
   The Legendre curve of one progression has discriminant 2^6 (xyz)^4, so its
   4-torsion is unramified at cell primes, but such curves exist for every
   progression. The genus-two curve y^2 = ((x-m)^3 - a^2(x-m))(x^3 - b^2 x)
   keeps this at cell primes and is potentially good at primes of a and b,
   with inertia of order two on an elliptic tail when the valuation is odd.
   A point configuration colliding only on the nine cell lines would need a
   quadruple point of the arrangement. (Derived by hand, not computed.)
```
