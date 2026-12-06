# Independent reading (audit): "How rare are the four opposite pairs?" (`sec:rarity`)

This is an independent reading by an AI system of the section "How rare are the four opposite pairs?" of
[`paper/Manuscript.tex`](../Manuscript.tex) and of the earlier material it uses. It is not peer review.
It was made against commit `e138a6c` of this repository (lines 3221–3926 of the manuscript there); **the
line numbers below refer to that older file.** The repairs listed in section 4a were applied in commit
`c580015`. Date of the reading: 6 December 2026. Sections 0–6 were written before an earlier internal
reading of the same section was opened; the comparison with it is section 8.

Files in this directory:
- `tail_check.py`: recomputes the table of `prop:model-tail` (floating point).
- `bucket19_check.py`: brute-force check of the mod-19 bucket identity.
- `orbifold_indep.py` and `orbifold_runs.log`: an independent rederivation of the orbifold group, written from scratch and run on a second machine.
- The primary texts that were read are listed in [README.md](README.md).

## 0. Verdicts

| Result | Verdict | Status |
|---|---|---|
| `thm:actual-count`: N(E) ≪ E^{3/8}(log 2E)^{12}; centre roots have density 0 | **CONFIRMED** | Written proof, checked in this reading. Two optional clarifying sentences (repairs F, G). |
| `thm:cover-count`: N_k(E) ≪ E^{3/(8√(2^{k−1}))}(log 2E)^{12} | **CONFIRMED WITH REPAIRS** | The proof is correct. For k ≥ 2 it is **conditional on Carlson, aiXiv:2612.00004, Thm 1.1** (unrefereed; I did not check it). The statement and the abstract do not say this (repairs A, B, C). Unconditionally, N_k(E) ≪ E^{1/3} for k ≥ 2 (the remark after the theorem; confirmed). The finite group computation is reproduced independently (order 32768), and it is needed only for k ≥ 5. |
| `thm:step-class-count`: N(Y) ≪ Y exp(−c√(log log log Y)), plus clauses in E | **CONFIRMED WITH REPAIRS** (main estimate) | Correct, given rank E_n(Q) ≥ 2 for every axis class of a board (§`sec:axis`, Heard, aiXiv:2612.02222; none checked by me) and Smith's preprints. The quotation of Smith II, Thm 1.1 needs one sentence (repair D). The o(E^{2/7}) and O(E^{1/14}/log 2E) clauses are additionally conditional on `thm:axis-rank` and `cor:second-minimum`. I checked their height and lattice parts; their pattern exclusions are **NOT CHECKED**. |
| `prop:model-tail` | **CONFIRMED** | Written proof. Every printed table value was reproduced (it is a statement about two random models only). |

No mathematical error was found in the section. The single important defect is an unstated dependence: the headline exponents for k ≥ 2 primitive progressions rest on an unrefereed classification of rational curves.

## 1. Proofs, step by step

Legend: ✔ correct · ✔+ correct, but a sentence is needed (given) · GAP · ✘ wrong.

### Preliminaries (3221–3261)
- 24 | d for every full pair: ✔. Because e is coprime to 6, both endpoint squares are 1 mod 8 and 1 mod 3.
- k = (∏(2a+1) − 1)/2: ✔. The 4∏(2a+1) Gaussian integers of norm e², modulo units and conjugation, form (∏−1)/2 free orbits plus the real class, and distinct orbits give distinct d = 2XY.
- Boards up to symmetry ↔ (x,y) ∈ H_e with 1 ≤ x < y, x+y ≤ M, y ≠ 2x: ✔. The symmetry group acts on (a,b) by signed permutations. Distinctness is exactly y ≠ 2x. "p² ∤ gcd(x,y) for p | e" is exactly primitivity: ✔.
- Equation (rarity-paths), X_e = Σ(b_d − c_d): ✔. The graph for d is a union of paths, and each board (d = min offset, z = y−x) is one pair of consecutive edges. Excluding z = d from the vertices is the condition y ≠ 2x, and the p²-omission is the gcd condition.

### `thm:actual-count` (3263–3426)
| Step | Verdict |
|---|---|
| V is a complete intersection of six quadrics of degree 64, integral, spanning P⁸; 256 nodes; K = 3H on the minimal resolution | ✔. I rederived the node count: 8 triple points of the arrangement × 2⁶/2 = 32 preimages, and locally the cone x²+y² = 2w². The cited Auel–Singer §1.1 is an arXiv preprint, so repair F (optional) removes that dependence. Crepancy of A₁ gives K = 3H. |
| Heights: a board with e ≤ E has largest root < √2·e | ✔ |
| Birational projection to W ⊂ P³ from a rational 4-plane, H(π(P)) ≤ c·H(P) | ✔. CCDN Lemma 5.1 takes an (n−m−2)-plane, here n=8, m=2, so a 4-plane, and gives a degree-preserving birational image. |
| CCDN Thm 3.1.1 with dimension 2 and degree 64: deg G ≪ B^{3/16} + log B + 1; f does not divide G | ✔. The source exponent is (n+1)/(n d^{1/n}) with n = 2. The b(f)/‖f‖ factor is a constant for a fixed f. |
| Bézout: D = Σ d_i ≤ 64 deg G | ✔ |
| Gonality of a general hyperplane section is ≥ 32 | ✔. Lazarsfeld Ex. 4.12 with r = 7 and all a_i = 2 gives (2−1)·2⁵. |
| Finitely many numerical classes of fixed degree (adjunction, Hodge index); Pic⁰ = 0 (q(V) = 0 and rational singularities) | ✔ |
| Two integral curves in one linear system of degree d < 64 stay independent on Y, since H^0(L−H) = 0 because H is nef; this gives a pencil of degree ≤ d, so d ≥ 32; hence finitely many integral curves of degree ≤ 31 | ✔ |
| {x₀₀ = 0} misses V(R); a real curve with a real point has even degree | ✔. An odd real 0-cycle would have a real point on V(R) ∩ {x₀₀=0} = ∅. |
| Phase argument, one conjugate pair: w w̄ = h², φ = γu^{2a}, top-order coefficients of modulus ½, parallelogram identity ⇒ one active corner and both edges ⇒ f₃ ≡ corner ⇒ the other corner ≡ 0 | ✔. Checked in detail, including the case d = 4 with a double pair. The forms are real because the parametrisation is defined over R. |
| Phase argument, two simple pairs: H_j = (c_j, l_j c_j), \|c_j\|² = \|v(P)\|^{4l}/4, the Hermitian identity, Vandermonde in l ∈ {−1,0,1} ⇒ the same conclusion; "at least one active" from the base-point argument | ✔. v is Möbius, so v′(P) ≠ 0. |
| Components not defined over Q: ≤ Σ d_i² ≤ D² | ✔. Two curves in Pⁿ without a common component meet in ≤ d d′ points (generic projection to P²). |
| Fixed curves of degree ≤ 31: odd degree none; genus-0 conics and quartics give finitely many points; genus 1 gives (log B)^{r/2}; genus ≥ 2 finite; degrees 6–30 give O(B^{1/3}) by CCDN Thm 2 (≤ c d⁴ B^{2/d}) | ✔. The genus-1 step is terse: repair G (optional). |
| BCK Thm 1 (c(8) d² B^{2/d}(log B)^{12}): range 32 ≤ d ≤ log B gives B^{1/4}(log B)^{13}; range d > log B gives D²(log B)^{12} ≪ B^{3/8}(log B)^{12} | ✔ |
| Density zero; largest-root version; the E^{3/8+ε} form | ✔ |

### `thm:cover-count` (3428–3573)
| Step | Verdict |
|---|---|
| gh = (x−y)²; the square class of g = 2w+x+y is c or 2c | ✔. Rederived: g = 2c(W+s), and W+s is □ or 2□. |
| Model z_i² = b_i g_i g₀: integral lift, primitive, height O(E), uniform over the finite list of b_i | ✔ |
| Finite and flat over V; no point with all roots zero | ✔ |
| Local structure at a node of line i: g = u², with g of every other line a local square; independence of the k−1 classes (even products detected at a node of a factor) | ✔. At a node only one triple vanishes; if g_j = h_j = 0 then w_j = 0 and x_j = −y_j, so x_j = y_j = 0. |
| Degree D = 64·2^{k−1}; normalisation étale off the nodes; over a node either the node or the smooth double plane; K_R = 3L; ordinary model = normalisation over the distinct locus | ✔. On the distinct locus g_i h_i = (x_i−y_i)² ≠ 0. |
| Orbifold group finite of order 32768 ⇒ π₁(V^sm) finite ⇒ q(R) = 0 | ✔, **independently reproduced** (see below). |
| Small-degree curves: CB for maps to P¹×P¹ (BDELU Rem. 3.2), 3L separates four points, so degree ≥ 5; Hodge index 4d² ≥ 10D contradicts d < 4√D/3; deck group image of order ≤ min(n,4); descended pencil integral; d ≥ 32n/min(n,4) > 4√D/3 | ✔. Each step checked, including the inequality for n = 1, …, 128. |
| Rational curves: none meet the distinct locus | ✔+, conditional on Carlson Thm 1.1. The sentence "gives precisely 128 rational conics" understates what is used, namely that these are *all* the genus-0 curves: repair C. |
| Counting: T ≪ B^δ; non-Q components O(T²); t = ⌈4√D/3⌉, 2/t < δ strictly (4√D/3 is never an integer); BCK in the two ranges | ✔. Checked numerically for k = 1, …, 8, e.g. t = 121 at k = 8. |
| Remark: N₂(E) ≪ E^{1/3} with neither the group computation nor Carlson | ✔. δ+1/16 = 0.195 and 2δ = 0.265 are both < 1/3, and curves of degree < 32 upstairs lie over the finitely many base curves. Hence unconditionally N_k ≤ N₂ ≪ E^{1/3} for every k ≥ 2. |

Independent check of the group computation (`orbifold_runs.log`). I wrote my own wiring-diagram and van Kampen code and my own HLT coset enumerator.
- For the central chart and t = 19/7, my code reproduces the manuscript's crossing blocks exactly.
- For the centre, an edge cell and a corner cell as the line at infinity, with three different sweeps, the trivial subgroup has index 32768 every time.
- A theoretical lower bound gives |G| ≥ 2⁸·2⁷: the abelianisation is (Z/2)⁸, and the seven nodal double covers √(g_i/g₀) are étale over V^sm and independent.
- So |G| = 32768 and π₁(V^sm) ≅ (Z/2)⁷.
- I also checked that the conventions in the manuscript's presentation are consistent. The prefix-conjugation transport preserves the bottom-to-top product that is used both for the local relations and for the meridian at infinity.

### Corner-pair paragraphs (3585–3645)
- Local count 8k and Euler factors (1+6x+x²)(1−x)⁶ and (1−x²)⁴, giving O(E(log E)³): ✔.
- Shape count O(H^{1/2}N^{1/4}log 2N), lattice slope classes, U+V, W, min(W,U+V) ≤ U+√(VW) = U + E^{1/2}P^{1/4}: ✔. I checked the algebra, not every dyadic detail.
- The two consequences "for a board with both triples of rank two …" are vacuous now (section 5).

### `thm:step-class-count` (3647–3713)
| Step | Verdict |
|---|---|
| E_n ≅ E₁ over Q(√n); the marks have X_i = (e²+iS)/\|D\| with X₋₁ + X₁ = 2X₀; Γ³ has rank 3r_n | ✔ |
| C–GF Thms 1.2–1.3 with GGK: ≤ C^{1+3r_n} triples off the Kawamata locus, with C absolute | ✔. The surface (c₁,c₂,c₃) = (1,−2,1) on the fixed curve E₁ has degree ≤ 96 (C–GF Lemma 3.2). |
| The cosets for c = (1,−2,1) on E₁ (A = 0, units ±1, ±i) | ✔. I redid the case analysis. (a) has a coordinate at ∞. (b) forces the moving pair to be the (1,1) slots with u² = −1 and x(R) = −A(…)/… = 0, so X₀ = 0. (c) forces u² = v² = 1, three equal abscissae. (d) needs Z[√−2] and c₁ = 2c₂ = 2c₃, so it is absent. A two-dimensional coset is impossible because the list of elliptic curves in X is finite. |
| Triple ↦ board injective; uniform per-class bound | ✔ |
| E₁ has no rational cyclic 4-isogeny (products −1, 2, 2) | ✔. Smith II Ex. 3.1 gives the criterion, and Smith I, Assumption 1.1(3) holds. |
| #{n ≤ Y : r_n ≥ 2} ≪ Y exp(−c₀√(log log log Y)) | ✔. This is Smith I, Remark 1.3 together with rank ≤ 2^∞-Selmer corank. |
| Σ exp(t r_n) ≪_t Y | ✔+. Smith II Thm 1.1 states Σ_K exp(m·rank A/K) ≤ exp(Cm²)·#X(H) only for H > C and m < c log log log H. For fixed t this gives ≪_t Y for Y ≥ Y₀(t), and O_t(1) below. Repair D. |
| "every class supporting a board has r_n ≥ 2" | Not checked. It is imported from §`sec:axis` (a sketch via Voutier–Yabuta and Verzobio; Heard, Thm 1.1). It is also aiXiv:2612.02222 Thm B. All three are unrefereed or unchecked here. |
| Cauchy–Schwarz with t = 6 log C ⇒ N(Y) ≪ Y exp(−(c₀/2)√(log log log Y)) | ✔ |
| Rank-two axis: 2e² > K_n⁷ and K_n ≥ 4n ⇒ n ≪ E^{2/7} ⇒ o(E^{2/7}) | ✔ given `thm:axis-rank`. I checked its height bounds (ĥ ≥ log T_n/16 = L and 8ĥ(R_i) < log(2e²)) and the lattice argument (indices ≤ 5, the six residual patterns). The pattern exclusions (`thm:axis-character`, `prop:two-residual-exclusions`, eq. `axis-full-depth`, the group-progression note) are **not checked**. |
| n = p, 2p: rank exactly 2 (Monsky ≤ 2) ⇒ per-class bound absolute; p ≪ E^{1/14} ⇒ O(E^{1/14}/log 2E) | ✔ given `cor:second-minimum`. Only its first part is needed: q ≥ (p²+1)/2, so the minimum height is ≥ (1/8) log F, and the `thm:axis-rank` argument with L replaced by U gives 2e² > F⁷. I checked that part. |
| Remark: j odd primes; pq, 2pq outside `prop:two-odd-step` | ✔ given `prop:two-odd-step` (not checked). |

### Mod-19 paragraph (3715–3752)
- T = {0,±3,±4}, the counts 13/13/9 and 4/4/0, and the covariances 56/625 and −1/16: ✔ (computed).
- The sieve inequality: ✔.
- The group-ring bucket identity: ✔. Its derivation is sound, and the brute force in `bucket19_check.py` agrees on four centres (1105, 12025, 37349, 315085).

### Model paragraphs and `prop:model-tail` (3754–3850)
- H(M) = ⌊(M−1)²/4⌋ − ⌊M/3⌋ and the Möbius formula: ✔. At e = 65 I get H_e = 7591, and the means 22773/7700 and 7591/38630900 come out exactly. The q = 19 mean is 0 because no residue pair (r,s) has r, s, s±r all among the four occupied classes {2,8,11,17}.
- Proof of the tail bound: ✔. This covers the 9f/((e²−49)(e²−73)) ≤ 12f/e⁴ bound, the generating function (1+76z+230z²+76z³+z⁴)/(1−z)⁵, the q > 1 factor q²(1+2q/M)²/(1−4q/M)⁴ (geometry count ≤ (M/q+2)²/4, disjoint numerators), the wheel tail 48(P⁻¹+1/(420η))/⌊P^η⌋, and e^u ≤ (1−u/16)^{−16}.
- Table: `tail_check.py` gives 3.2058e−28, 1.1573e−25, 3.5310e−34 and 1.2747e−31, with minimising σ = 23/16, 23/16, 11/8 and 11/8. The printed values 3.206, 1.158, 3.532 and 1.275 are correct upper roundings.

### Calibration paragraphs (3852–3925)
Archived computations: not checked (section 9). Two quick facts I did check:
- gcd(1729, 5775) = 7.
- 2 is a non-square mod 53 and 53 ∤ 4,935,457.
The closing paragraph correctly says that no comparison between the model and actual boards is proved.

## 2. Quoted theorems against their sources

I read all of these myself from the PDFs (listed in README.md), except where a row says otherwise.

| Key | Quoted as | Source says | Hypotheses where applied | Refereed? |
|---|---|---|---|---|
| ccdn | Thm 3.1.1; Thm 2; Lemma 5.1 and proof of Prop 4.3.2 | Thm 3.1.1: deg g ≤ cB^{(n+1)/(n d^{1/n})}·d^{4−1/n}b(f)/‖f‖^{…} + c d^{1−1/n} log B + c d^{4−1/n}, g not divisible by f, for primitive irreducible f. Thm 2: N ≤ c d⁴ B^{2/d} for integral curves. Lemma 5.1 as described. | ✔. W is geometrically integral and f is fixed. The numbering matches v1. | Yes (published 2020) |
| bck | Thm 1, c(8) d² B^{2/d}(log B)^{12} | Thm 1: c(K,n) d² H^{2d_K/d}(log H)^κ, "one may take κ = 12", H > 2, irreducible curves in P^n_K | ✔. K = Q and n = 8 or 7+k are fixed. | arXiv v2 thanks referees; the PLMS publication is not verified by me |
| lazarsfeld | Ex. 4.12 | Stated there as a theorem: for a smooth c.i. of type 2 ≤ a₁ ≤ … ≤ a_{r−1} and A base-point-free with h⁰ ≥ 2, deg A ≥ (a₁−1)a₂⋯a_{r−1}. The proof is left as a guided exercise. | ✔ (smooth Y in P⁷) | Published lecture notes. Hotchkiss–Lau–Ullery (J. Algebra 560, 2020, Thm 1.2) restate it as Lazarsfeld's theorem. I saw that only through a search summary. |
| bdelu | Rem. 3.2 | For a dominant f: X ⇢ Y between smooth projective n-folds with H⁰(K_Y) = 0, the general fibre satisfies CB with respect to \|K_X\| | ✔. Y = P¹×P¹. | Yes |
| auel-singer | §1.1: 256 ODPs | Stated in §1.1 (citing their [12]); also q = 0, K = π*O(3) | ✔ | arXiv preprint (2026). The fact is elementary (repair F). |
| carlson | Thm 1.1: "precisely 128 rational conics; all have repeated entries" | Over an algebraically closed field of char 0, the genus-0 curves on the resolution are exactly the 256 exceptional curves and the transforms of 128 conics (squares with ≤ 3 distinct entries), so V has no rational curve of degree ≠ 2 | Quoted too weakly (repair C). Char 0, geometric: ✔. | **Unrefereed aiXiv preprint.** Its proof is not checked by me. The dependence is not stated in the theorem or the abstract. |
| note-nine | group presentation, Todd–Coxeter 32768 | Repository trail is consistent | Reproduced independently | Workshop note (computational) |
| caro-garcia | Thms 1.2 and 1.3 | Thm 1.2: classification (a)–(d) of the images of E → X_{c}. Thm 1.3: #(X∖Z) ∩ Γ ≤ D^{rk Γ+1}, D absolute, for any nonzero triple c (Cor 1.1 would need non-CM and no vanishing subsum, and is correctly not used) | ✔ (section 1) | Yes (JNT 271, 2025); I read arXiv v1 |
| ggk | uniform Mordell–Lang | Thm 1.1/1.1′: #X°(F) ∩ Γ ≤ c(dim A, deg X)^{1+rk Γ} | ✔. A = E₁³ and X are fixed, so C is absolute; uniform in the varying Γ. | Bibliography says PMIHES 143 (2026); I read arXiv v4 (Mar 2026) |
| smith-twists | I Thm 1.2 and Rem 1.3; II Thm 1.1 and Ex 3.1 | I, Rem 1.3: #{0<\|d\|≤H : r_{2^∞}(A^d) ≥ 2}/2H ≤ exp(−c(log log log H)^{1/2}) under Assumption 1.1. II, Thm 1.1: see section 1 (range of m). II, Ex 3.1: the no-4-isogeny criterion. | ✔, but the II Thm 1.1 quotation needs repair D | arXiv preprints (2022). Publication status not verified by me. The manuscript calls them "unconditional" (true) but does not say they are preprints. |
| babanskyy | Thm 6(i) | Finitely many positive distinct transversal configurations per fixed square class, non-effective, via C–GF | ✔ (historical remark only) | Unrefereed aiXiv |
| (heard, VY) | rank ≥ 2 via `sec:axis` | Not read | — | Heard is a working paper; not checked |

Dependence on unrefereed sources is stated only in places. Carlson, Smith and Heard appear as plain citations in the statements this section relies on.

## 3. The exponents

- **3/8.** CCDN 3.1.1 for a surface (n = 2 in their notation) of degree d in P³ gives an auxiliary form of degree ≪ B^{3/(2√d)}. Here d = deg V = 2⁶ = 64, so δ = 3/16.
  - Bézout on V gives total curve degree D ≤ 64·deg G ≪ B^{3/16}.
  - The binding terms are the components not defined over Q (≤ Σd_i² ≤ D²) and the components of degree > log B (BCK with B^{2/d} = O(1), total ≤ D²·(log B)^{12}).
  - So the exponent is 2δ = 3/√64 = 3/8.
  - All other ranges are smaller: B^{1/4}(log B)^{13}, B^{1/3}, (log B)^c.
- **(log)^{12}.** This is BCK's κ = 12, in the range d > log B. The range 32 ≤ d ≤ log B costs one more log, but against the smaller power B^{1/4}.
- **3/(8√(2^{k−1})).** The model X ⊂ P^{7+k} is finite and flat of degree n = 2^{k−1} over V, and its hyperplane class is the pullback of H. So D_k = 64·2^{k−1} and δ_k = 3/(2√D_k), which gives 2δ_k = 3/√(64·2^{k−1}) = 3/(8√(2^{k−1})). For k = 8: D = 8192 and the exponent is 3/(64√2) = 0.033146.
- **What each input buys.**
  - Without Carlson (with or without the group computation): k = 1 stays 3/8 (no Carlson needed), and **1/3 for every k ≥ 2**. The binding term is a possible fixed rational curve of degree 6 on V meeting the distinct locus, contributing B^{2/6}. Degrees 2 and 4 are excluded by the phases and odd degrees by reality.
  - With Carlson but without the group computation: curves of degree < 32 upstairs are finite because they lie over base curves, and degrees ≥ 32 cost B^{δ+1/16}. The exponent is max(2δ_k, δ_k + 1/16): 0.2652, 0.1875, 0.1326 for k = 2, 3, 4 (the claimed values, because t_k ≤ 31), then 0.1094, 0.0956, 0.0859, 0.0791 for k = 5, …, 8. So the group computation is needed only for k ≥ 5.

## 4. Statements safe to cite

1. **Theorem (actual count).** Let N(E) be the number of primitive 3×3 magic squares of nine distinct positive integer squares, up to the eight symmetries of the square, with centre root e ≤ E (or, with a different constant, largest root ≤ Z). Then N(E) ≪ E^{3/8}(log 2E)^{12} for E ≥ 2. In particular the centre roots of primitive boards have natural density zero.
   - Depends on: CCDN (Thm 3.1.1, Thm 2, Lemma 5.1), BCK Thm 1, Lazarsfeld Ex. 4.12, and standard surface theory.
   - **Status: written proof, independently checked (in this reading).**
2. **Theorem (primitive progressions).** For 2 ≤ k ≤ 8, N_k(E) ≪ E^{1/3}. Here N_k counts the boards above with at least k of the eight progressions having root gcd 1.
   - **Status: written proof, checked in this reading** (remark after `thm:cover-count`).
   - For 1 ≤ k ≤ 8: N_k(E) ≪_k E^{3/(8√(2^{k−1}))}(log 2E)^{12}, and the same for k specified progressions whose relative content classes lie in a fixed finite set.
   - **Status: conditional on Carlson's classification (aiXiv:2612.00004, Thm 1.1)** for k ≥ 2.
   - For k ≥ 5 it also depends on the finite group computation, which is reproduced independently here.
3. **Theorem (step classes).** Let N(Y) count primitive boards, up to symmetry and over all heights, having an axis whose squarefree step class is ≤ Y. Then N(Y) ≪ Y exp(−c√(log log log Y)) for large Y.
   - Depends on: C–GF Thms 1.2–1.3, GGK, Smith I Rem. 1.3 and II Thm 1.1 (preprints), and rank E_n(Q) ≥ 2 for every axis class.
   - **Status: conditional on rank E_n(Q) ≥ 2 for the axis classes of a board** (manuscript §`sec:axis`, Heard, aiXiv:2612.02222 Thm B; not checked here) **and on Smith's preprints.** The proof given these is checked in this reading.
   - The clauses "o(E^{2/7}) boards with e ≤ E having an axis triple of rank two" and "O(E^{1/14}/log 2E) boards with a step class having exactly one odd prime factor" are **conditional additionally on `thm:axis-rank` / `cor:second-minimum`**. Their pattern exclusions are not confirmed here.
4. **Proposition (model tail).** Under the two permutation laws (q = 1, 19), the expected number of full boards with e ≥ E is O_{q,ε}(E^{−3+ε}), with the explicit table.
   - **Status: written proof, checked in this reading.** It is a statement about the models only.

## 4a. Repairs (text ready to insert)

**A. Statement of `thm:cover-count`.** Replace the displayed claim and the sentence after it with:
> For \(2\le k\le8\) and \(E\ge2\) one has \(N_k(E)\ll E^{1/3}\). Assume that the curves of geometric genus zero on \(V\) are exactly the 128 conics whose squares take at most three distinct values, as stated in the preprint \cite[Theorem~1.1]{carlson}. Then for \(1\le k\le8\) and \(E\ge2\),
> \[ N_k(E)\ll E^{3/\sqrt{64\cdot2^{k-1}}}(\log(2E))^{12}. \]
> For \(k=1\) this is Theorem~\ref{thm:actual-count} and needs no assumption. For \(k\le4\) the finite group calculation below is not needed.

**B. Abstract, l. 30–31.** Replace with:
> With at least \(k\ge2\) primitive progressions the count is \(O(E^{1/3})\); assuming a recent classification of the rational curves on the surface \cite{carlson}, it is \(O(E^{3/(8\sqrt{2^{k-1}})}(\log 2E)^{12})\).

Make the same change in Scope l. 3997–3998, i.e. "Theorem~\ref{thm:cover-count} gives a smaller positive exponent …, conditionally on \cite{carlson} when the exponent is below 1/3."

**C. Proof, l. 3554–3556.** Replace with:
> By Carlson's classification in characteristic zero \cite[Theorem~1.1]{carlson}, the only curves of geometric genus zero on \(V\) are 128 conics, and on each of them the nine entries take at most three distinct values.

**D. After l. 3693.** Replace "Indeed … at most \(4Y\)." with:
> Indeed \cite[II, Theorem~1.1]{smith-twists} gives \(c,C>0\), depending only on \(E_1\), such that the sum of \(\exp(t\operatorname{rank}E_1(K))\) over quadratic fields \(K\) of absolute discriminant at most \(H\) is at most \(\exp(Ct^2)\) times their number, whenever \(H>C\) and \(t<c\log\log\log H\). For fixed \(t\) this gives the bound for \(Y\ge Y_0(t)\); for smaller \(Y\) the sum is \(O_t(1)\).

**E. Before "Two unconditional estimates of Smith".** Insert:
> The argument uses three inputs: the rank bound \(r_n\ge2\) of Section~\ref{sec:axis}, which rests on \cite{heard}; uniform Mordell--Lang; and the results of \cite{smith-twists}, which are preprints.

**F. Optional, l. 3280–3281.** Replace the citation-only justification with:
> Over each of the eight triple points of the arrangement, the three roots of the corresponding line vanish and satisfy \(x^2+y^2=2w^2\). The other six roots are units with étale square roots, so the surface is locally the quadric cone, and \(2^6/2=32\) points lie over each triple point. Elsewhere \(V\) is smooth.

**G. Optional, l. 3410–3411.** Insert:
> A genus-one normalization with a rational point is an elliptic curve; the coordinates are sections of a fixed divisor of positive degree on it, so \(h\ge c\hat h-c'\), and there are \(O((\log 2B)^{r/2})\) points of height at most \(B\), where \(r\) is its rank.

**H. Delete l. 3639–3645** ("For a board with both triples of rank two … restricted count."), and abstract l. 83–86, as made vacuous (section 5).

**I. Wording, abstract l. 29 and `thm:actual-count` l. 3269.** The density-zero statement is true but trivial (section 7), so it should not be presented as the consequence. Suggested replacement:
> The centre roots of primitive boards already lie in the density-zero set of integers whose prime factors are all \(1\bmod4\), and the elementary bound for the number of boards is \(O(E(\log E)^3)\); the point of the theorem is the power saving.

## 5. Made vacuous or superseded by aiXiv:2612.02222 (marked ranks)

That preprint (unrefereed) proves the following.
- Thm A: the two axis triples are not both dependent.
- Thm B: each axis triple has rank ≥ 2.
- Cor 1.1: the rank pattern is (2,3), (3,2) or (3,3).
- Cor 1.2: one step class has rank ≥ 3. With a machine check, one class is ≥ 1254.

The manuscript has no section titled "Introduction". The abstract and §1 serve as one, and §1 contains no rank statement.

**Hypothesis can no longer occur (delete or recast):**
- Abstract l. 83–84: "If both axis triples have rank two, each step has a squared prime factor absent from the other." (`cor:one-step-square`, hypothesis "both rank two")
- Abstract l. 84–86: "The square part of either step supported outside the other gives an explicit height cutoff." (same corollary, same hypothesis)
- `sec:rarity` l. 3639–3645: "For a board with both triples of rank two, Theorem axis-rank gives N₁,N₂ ≪ E^{2/7}. Thus at most O_ε(E^{9/14+ε}) … If each n_i has at most three odd prime factors … O_ε(E^{17/28+ε}) in this restricted count."
  - Recasting it to one rank-two axis gives nothing. N₁ ≪ E^{2/7} with N₂ ≤ 4E² yields E^{15/14+ε}, which is worse than the trivial O(E(log E)³) count of corner pairs.
  - The general bound O_ε(E^{1/2+ε}P^{1/4}) stays valid.
- Outside the requested range, the same hypothesis appears in:
  - `cor:two-central-denominators`;
  - `cor:one-step-square`;
  - the second sentence of `thm:axis-support`;
  - Scope l. 4027–4033 ("If both triples have rank two … No uniform bound for their product on rank-two boards has been obtained").

**Still true, but wording superseded:**
- Abstract l. 34–35 and `thm:step-class-count` l. 3654–3655: "at least one axis triple of rank two" now means "exactly one, the other having rank three".
- `sec:rarity` l. 3698 ("every class supporting a board has r_n ≥ 2") now has a second independent proof (Thm B, Cor 1.2).
- Scope l. 4034–4036 ("leaves open the case of two independent triples of rank three") should read: the open patterns are (2,3), (3,2) and (3,3).

**Not affected:**
- `thm:actual-count`, `thm:cover-count` and `prop:model-tail`.
- The o(Y) estimate and both E-clauses of `thm:step-class-count` (the conclusions are not implied by the preprint).
- Abstract l. 60–74 and 86–87: thresholds for a single rank-two axis, and both axes independent below K_n^{16}. These complement Thm A, which says one axis is independent at every height.

## 6. Can the section stand as a paper of its own?

Yes, for the geometric part. A focused paper would contain:
- the setup from §1: grid parametrisation, D(e), primes of e ≡ 1 mod 4, 24 | offsets (≈ 1 page);
- the surface V with its 256 nodes and K = 3H (½ page, self-contained);
- `thm:actual-count` (≈ 4 pages);
- `thm:cover-count` with the unconditional E^{1/3} and the Carlson-conditional exponents (≈ 4 pages), plus an appendix with the presentation and the coset enumeration (≈ 2 pages).

It imports nothing else from the manuscript, which gives about 11–13 pages.

Adding the o(Y) part of `thm:step-class-count` costs about 2 pages and needs only the Robertson correspondence and "rank ≥ 2 on each axis", which can be cited from Heard or aiXiv:2612.02222. The E^{2/7} and E^{1/14} clauses would import `thm:axis-rank` and `cor:second-minimum` with all their pattern exclusions (`thm:axis-character`, `prop:two-residual-exclusions`, the local congruences, `thm:nineteen`, the group-progression note). That is about 8–10 pages of unrefereed material. They are better cited from, or left in, the axis paper.

`prop:model-tail` is self-contained (2–3 pages) but heuristic, and optional.

Recommended cut: §§1–2 basics, then `thm:actual-count`, `thm:cover-count`, the o(Y) estimate and the appendix, about 15 pages.

## 7. Comparison with earlier results

### 7.1 What the general determinant method gives with no work specific to V

**Direct application of published theorems.** These parts need only their hypotheses verified.
- CCDN Lemma 5.1 (birational projection) and Thm 3.1.1, applied to V of degree 64 (and to the cover X of degree D_k = 64·2^{k−1}).
  - Hypotheses verified: V and X are geometrically integral; f is fixed, so the b(f)/‖f‖ factor is a constant; heights are compared under a projection with integer coefficients.
  - Result: every point of height ≤ B lies on a curve of total degree ≪ B^{3/(2√D)}.
- The conjugate-intersection bound (≤ Σd_i²) for components not defined over Q. Elementary and general.
- BCK Thm 1 (irreducible curves, κ = 12).
  - Result: all components of degree > log B contribute ≪ B^{3/√D}(log B)^{12}; components of degree in [c, log B] contribute ≪ B^{3/(2√D)+2/c}(log B)^{13}.
  - **The power of the logarithm (12) is BCK's constant and needs nothing specific.**

So the generic output is the exponent 3/√D: 3/8 for V and 3/√8192 = 0.0331 for the 128-fold cover. It holds **only for the points off the curves of bounded degree on the surface.** Salberger's general surface theorem (PLMS 2023, §6; seen only through a search summary, not read) has the same shape: all but B^{3/√d+o(1)} points lie on O(B^{3/(2√d)} log B) curves of bounded degree. Without surface-specific work these curves are neither fixed nor controlled. V does contain rational conics with infinitely many rational points (the 128 conics of repeated-entry squares), so the unrestricted count of rational points on V is ≫ B.

**Work specific to the manuscript, `thm:actual-count`:**
1. Finiteness of integral curves of degree ≤ 31 on V. The argument is standard (adjunction, Hodge index, Pic⁰ = 0, gonality ≥ 32 of hyperplane sections from Lazarsfeld Ex. 4.12), but V-specific in its verification. It turns the varying bounded-degree curves into a fixed finite set.
2. Odd degree: no real points, because {centre root = 0} misses V(R).
3. **The phase lemma**: a real genus-0 conic or quartic has no smooth real point on the distinct locus. This is short, genuinely new, and the only step where the four opposite pairs enter. It is what excludes curves with B^1 or B^{1/2} points.
4. Degrees 6–31 contribute ≤ B^{1/3} (CCDN Thm 2, direct); positive genus contributes logs or a finite set (standard).

**Work specific to the manuscript, `thm:cover-count`:**
1. The count by primitive progressions. The square class of g = 2w+x+y is c or 2c (elementary), so boards with k primitive progressions lift with height O(E) to finitely many explicit twists (2^{k−1} per choice of progressions) of an ordinary degree-2^{k−1} cover. **Uniformity over the twists is then trivial: the list is finite.** Boards with non-primitive progressions live on infinitely many content twists, and no uniformity is proved for them.
2. Geometric integrality and quasi-étaleness of the cover: local analysis at the nodes.
3. q = 0 of the covers via the finite orbifold group (computer-assisted; reproduced here; needed only for k ≥ 5).
4. **The pencil-descent lemma**: finitely many curves of degree < 4√D/3 on an elementary abelian quasi-étale cover. It combines BDELU's Cayley–Bacharach, Hodge index, the deck image in PGL₂ of order ≤ 4, and descent to the base gonality. I found no earlier statement (no targeted search), and it is lemma-sized.
5. The rational curves upstairs: **Carlson's classification, external and unrefereed.** Without it the k ≥ 2 bound is E^{1/3} (the base curves of degree 6 dominate), and the cover-specific items 3–4 buy nothing.

### 7.2 Trivial bound and earlier literature

**Trivial bound.**
- A centre e carries at most k_e² ≪ e^ε boards, so N(E) ≪ E^{1+ε}.
- With primitivity, the manuscript's own elementary corner-pair count (l. 3585–3598, checked) gives N(E) ≪ E(log E)³.
- The centres of primitive boards consist of integers all of whose prime factors are ≡ 1 mod 4 (classical; §1 of the manuscript). These number ≍ E/√log E (Landau). **So "centre roots have density zero" is trivial and not a consequence of `thm:actual-count`.** The content of the theorem is the power saving E^{3/8} versus E^{1+o(1)}.

**Searches made (6 Dec 2026):**
1. "magic squares of squares" number density counting rational points bounded height
2. Rome–Yamagishi arXiv:2406.09364 (magic squares of powers, circle method)
3. Salberger: counting rational points on surfaces, B^{3/√d}, determinant method off lines and conics
4. "magic square of squares" with "determinant method", "dimension growth", "density zero" or "upper bound for the number"
5. Cilleruelo–Granville, 3×3 GAPs of squares and Bombieri–Lang
6. 3×3 magic square of squares, heuristic expected number, Bombieri–Lang, count up to height
7. Hotchkiss–Lau–Ullery (gonality reference)

**What they found.** No earlier counting, density or upper-bound result for 3×3 magic squares of squares.
- Auel–Singer, arXiv:2609.09351 (read): geometry, Hodge numbers, Picard lattice. No count.
- BTVA, Thm 1.5 (per Carlson and Auel–Singer): finitely many curves of genus 0 or 1. No count.
- Carlson, aiXiv:2612.00004 (read): genus-0 classification. No count.
- Rome–Yamagishi (read the relevant lines): n×n squares of powers for n ≥ 4 by the circle method. For n = 3 only Lang's heuristic ("remarkably rare").
- Cilleruelo–Granville 2007, §8 (read): the 3×3 GAP and elliptic-curve correspondence and the rank ≥ 2 remark. No count.
- Bremner, Robertson, Pierrat–Thiriet–Zimmermann: constructions and searches.
- The only other counting claim found is in-house and unrefereed: the author's repository [`i-kacba/effective-heights-lean`](https://github.com/i-kacba/effective-heights-lean), which claims O(Z(log 2Z)^{94}) for squares of rank ≤ 4.

The earlier internal reading reports the same negative search. A negative search is evidence, not proof of novelty.

### 7.3 Verdict

**"A correct application worth a short note."**
- N(E) ≪ E^{3/8}(log 2E)^{12} is the generic determinant-method exponent for degree 64. The log power is BCK's, and the density statement is trivial. The theorem is not a corollary only because of the low-degree analysis: finiteness below degree 32 and the phase lemma. That analysis is short and checkable, and the result is new as far as the searches show.
- **The cover count is the real content.** It contains the twist reduction by primitive progressions, the pencil-descent lemma and π₁(V^sm) ≅ (Z/2)⁷, and gives E^{0.0331} for eight-primitive boards. But its exponent is again the generic one for the cover's degree, and every exponent below 1/3 is conditional on Carlson's unrefereed classification. It also covers only boards with ≥ k primitive progressions (no uniformity over content twists).
- If Carlson's theorem were refereed, and the count were extended uniformly to all boards, the cover count would become "a result of its own". As it stands it is a well-made note: ≈ 12–15 pages, main theorem stated conditionally, unconditional E^{3/8} and E^{1/3}, and the orbifold group as a computer-assisted proposition.
- `thm:step-class-count` (o(Y)) is likewise a short combination of published theorems (C–GF with GGK per class, as already used by Babanskyy, plus Smith's density and moments) once rank ≥ 2 is known. I found no earlier statement of it.

## 8. Comparison with an earlier internal reading

I read an earlier internal reading of the same section after writing sections 0–6. Its verdicts agree with
those above, including the independent reproduction of the orbifold group of order 2^15. Two of its points
should not be followed:

1. **It proposes rewording "odd-degree curves have no real points" as "a curve defined over R has even
   degree".** That rewording is false without "not contained in {x₀₀ = 0}": real curves inside that
   hyperplane have no real points and may have odd degree. The manuscript's own wording, "a real curve with a
   real point … has even degree; an odd-degree curve has no real points", is correct and should be kept.
2. **It states that "the o(E^{2/7}) part needs only o(Y)".** That is incomplete. The E-clause also needs
   2e² > K_n⁷ on a rank-two axis (`thm:axis-rank`, including its pattern exclusions, which are not checked
   here), and the o(Y) estimate itself needs rank E_n(Q) ≥ 2 for every axis class. The E-clauses of
   `thm:step-class-count` carry these extra dependencies.

## 9. What I did not check

- **Carlson's proof** of Thm 1.1 (the 4-differential, the web first integral, the genus computation).
- **Pattern exclusions** behind `thm:axis-rank` and `cor:second-minimum`: `thm:axis-character`, `prop:two-residual-exclusions`, eq. `axis-full-depth`, `thm:nineteen`, the group-progression note; also `prop:two-odd-step`.
- **The input rank E_n(Q) ≥ 2** for axis classes: Heard's working paper, the hypotheses of Voutier–Yabuta and Verzobio, aiXiv:2612.02222 Thm B.
- **Proofs of the cited published theorems** (CCDN, BCK, GGK, C–GF, BDELU, Smith). I checked their statements and applicability only. I did not verify the journal publication of BCK (PLMS), GGK (PMIHES 2026) or Smith.
- Salberger PLMS 2023 §6 and Hotchkiss–Lau–Ullery, seen only through search summaries.
- **Archived computations** in the calibration paragraphs:
  - the square-centre runs to 20000 and 6000;
  - the 650–1912 six-square occurrences;
  - the edge-pair sieve to 3·10⁷;
  - the 2,973,704 base pairs;
  - the window statistics;
  - the e = 425 model predictions 0.06538 and 0.09222.
- **`research/RarityModel.py` itself.** I recomputed the table independently in floating point. Its rigorous upward rounding is not re-proved by me.
- The dyadic bookkeeping in the corner-pair bound U+V/W (the algebra was checked).
- Heath-Brown's moment theorem as an alternative to Smith II.
