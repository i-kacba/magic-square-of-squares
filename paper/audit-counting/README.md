# Audit of the counting theorems

Status:
- An independent reading by an AI system, **not peer review**. Its proofs and quotations were read and
  checked against the primary sources listed below; the three scripts were rerun once before publication.
- It was made against commit `e138a6c`; the repairs it lists were applied to the manuscript in commit
  `c580015`. Line numbers in [REPORT.md](REPORT.md) refer to the older file.
- Nothing here decides the existence question for a 3×3 magic square of nine distinct squares.

## What was read

The section "How rare are the four opposite pairs?" (`sec:rarity`) of [`../Manuscript.tex`](../Manuscript.tex),
with the earlier material it uses: every proof step, every quoted theorem against its source, the exponents,
and the group computation (reproduced independently).

## Verdicts ([REPORT.md](REPORT.md), §0 and §4)

| Result | Verdict | Depends on |
|---|---|---|
| `thm:actual-count`: N(E) ≪ E^{3/8}(log 2E)^{12} | correct | published theorems (CCDN, BCK, Lazarsfeld) and standard surface theory |
| `thm:cover-count`, unconditional part: N_k(E) ≪ E^{1/3} for 2 ≤ k ≤ 8 | correct | as above |
| `thm:cover-count`, exponents 3/(8√(2^{k−1})) for k ≥ 2 | correct proof, **conditional** | Carlson's unrefereed classification of rational curves (aiXiv:2612.00004, Thm 1.1); for k ≥ 5 also the group computation, reproduced here (order 32768) |
| `thm:step-class-count`: N(Y) ≪ Y exp(−c√(log log log Y)) | correct given its inputs | rank E_n(Q) ≥ 2 for every axis class (not checked here) and Smith's preprints; the two E-clauses also on `thm:axis-rank` / `cor:second-minimum`, whose pattern exclusions were not checked |
| `prop:model-tail` | correct; every table value reproduced | nothing; it is a statement about two random models |

No mathematical error was found. The one important defect was an unstated dependence: the exponents below
1/3 rest on an unrefereed classification. Repairs A–I of REPORT §4a state it and fix smaller points; section 5
lists statements made vacuous by aiXiv:2612.02222. Section 7 judges novelty: the E^{3/8} count is the generic
determinant-method exponent for degree 64, made to work by a short low-degree analysis, and "centre roots
have density zero" is already trivial (Landau).

## Not checked (REPORT §9)

- Carlson's proof of the classification.
- The pattern exclusions behind `thm:axis-rank` and `cor:second-minimum`, and `prop:two-odd-step`.
- The input rank E_n(Q) ≥ 2 for axis classes (Heard's working paper, Voutier–Yabuta and Verzobio,
  aiXiv:2612.02222 Thm B).
- The proofs of the cited published theorems (only their statements and applicability), and the journal
  publication of BCK, GGK and Smith.
- Salberger (PLMS 2023, §6) and Hotchkiss–Lau–Ullery, seen only through search summaries.
- The archived computations of the calibration paragraphs, and the rigorous rounding of
  [`../../research/RarityModel.py`](../../research/RarityModel.py) (the table was recomputed in floating point).
- The dyadic bookkeeping of the corner-pair bound, and Heath-Brown's moment theorem as an alternative to Smith.

## Files

| File | Content |
|---|---|
| [REPORT.md](REPORT.md) | the reading |
| `tail_check.py` | floating-point recomputation of the table of `prop:model-tail` |
| `bucket19_check.py` | brute-force check of the mod-19 bucket identity on four centres |
| `orbifold_indep.py` | wiring diagram, Zariski–van Kampen presentation and coset enumeration for the orbifold group, written independently of `../orbifold/` |
| `orbifold_runs.log` | the five runs of `orbifold_indep.py` (manuscript line numbers refer to commit `e138a6c`) |

## Rerunning

`python3` only (standard library). Each command was rerun once before publication; the two small checks on
one workstation, the coset enumerations on a second one.

| Command | What it checks | Time | Compare with |
|---|---|---|---|
| `python3 tail_check.py` | the four table values 3.2058e−28, 1.1573e−25, 3.5310e−34, 1.2747e−31 and their minimising σ | < 1 s | REPORT §1, `prop:model-tail` (matched) |
| `python3 bucket19_check.py` | brute force against the group-ring formula at e = 1105, 12025, 37349, 315085 (all `True True`) | < 1 s | REPORT §1, mod-19 paragraph (matched) |
| `python3 orbifold_indep.py 0 0 19 7 trivial` | centre chart: index of the trivial subgroup 32768; the crossing blocks of the manuscript | 5 s | `orbifold_runs.log` (matched) |
| `python3 orbifold_indep.py 1 1 5 13 trivial`, `… 1 0 7 17 trivial` | edge and corner charts: index 32768 | 5 s each | `orbifold_runs.log` (matched) |
| `python3 orbifold_indep.py 1 1 5 13`, `… 0 1 -3 11` | index 8192 of a two-meridian subgroup, so \|G\| ≤ 32768 | 1 s each | `orbifold_runs.log` (matched) |

## Sources read

The reading used these texts (downloaded copies are not included here):

- F. Bastianelli, P. De Poi, L. Ein, R. Lazarsfeld, B. Ullery, *Measures of irrationality for hypersurfaces
  of large degree*, arXiv:1511.01359 (BDELU).
- W. Castryck, R. Cluckers, P. Dittmann, K. H. Nguyen, *The dimension growth conjecture, polynomial in the
  degree and without logarithmic factors*, arXiv:1904.13109 (CCDN).
- N. Bruin, J. Thomas, A. Várilly-Alvarado, *Explicit computation of symmetric differentials and its
  application to quasi-hyperbolicity*, arXiv:1912.08908 (BTVA; its Thm 1.5 is cited through Carlson and Auel–Singer).
- Z. Gao, T. Ge, L. Kühne, *The uniform Mordell–Lang conjecture*, arXiv:2105.15085 (GGK).
- A. Smith, *The distribution of ℓ^∞-Selmer groups in degree ℓ twist families I* and *II*,
  arXiv:2207.05674 and arXiv:2207.05143.
- J. Caro, N. Garcia-Fritz, *Linear x-coordinate relations of triples on elliptic curves*, arXiv:2310.17592
  (C–GF).
- G. Binyamini, R. Cluckers, F. Kato, *Sharp bounds for the number of rational points on algebraic curves and
  dimension growth, over all global fields*, arXiv:2401.03982 (BCK).
- N. Rome, S. Yamagishi, *On the existence of magic squares of powers*, arXiv:2406.09364.
- A. Auel, B. Singer, *The algebraic geometry of 3 × 3 magic squares of squares*, arXiv:2609.09351.
- J. Cilleruelo, A. Granville, *Lattice points on circles, squares in arithmetic progressions and sumsets of
  squares*, arXiv:math/0608109.
- R. Lazarsfeld, *Lectures on linear series*, arXiv:alg-geom/9408011.
- D. Carlson, *Rational curves on the surface of 3 × 3 magic squares of squares*, aiXiv:2612.00004.
- O. Babanskyy, *Near-miss constructions, interaction surfaces, and prime-support obstructions for the
  3 × 3 magic square of squares*, preprint (3 October 2026), aiXiv:2610.00154.
- K. Bąk, *The marked ranks of magic squares of squares*, aiXiv:2612.02222.
