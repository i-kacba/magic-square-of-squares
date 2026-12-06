# Side attack: a direct reason for nonexistence

On 2 and 3 December 2026 a separate thread searched for a direct reason why no 3 × 3 magic square of nine distinct positive squares can exist, instead of reducing the problem to finitely many candidates. It tried unconventional framings alongside standard ones and reported to the main campaign in numbered notes. Some results were taken into the paper, for example the six-line finiteness theorem and the counting exponent of §8 for boards with several primitive progressions.

**Status.** These are raw working notes and reports written by AI agents. They are not refereed, with two exceptions: the survey in [content-twists/](content-twists/README.md) and the measurement in [jets/](jets/README.md) each carry an independent referee report by an AI agent of another model family. Tags in the notes mean: `[proved]` a written proof by a subagent, read by the thread but neither kernel-checked nor independently refereed; `[computed]` a numerical result; `[hand]` or `[argument]` the thread's own reasoning. Some statements were later corrected or superseded; the known corrections are listed below. The [paper](../paper/Manuscript.pdf) is the authoritative statement of results. **Nothing in this trail settles the existence question.** For boards with eight primitive progressions the side attack found no obstruction. Note 9 shows that every finite set of Brauer classes leaves adelic points near the constant square; the scope of that statement is narrower than the note says and is given under the known corrections. For boards with a non-primitive progression the later survey of content twists found a Brauer–Manin obstruction in one family and lists the twists that remain open.

## Contents

- [orchestrator-notes.md](orchestrator-notes.md) contains the nine notes sent to the campaign, in order: the independent review, its follow-up, the third to sixth notes, the addendum to the sixth note, and Notes 7 and 8. It is the most compact record of the results.
- [note9.md](note9.md), 3 December: the counting bound on the cover of Note 7 with a written proof, a finite-Brauer statement for the main case (the note calls it "reciprocity closed"; see the known corrections), a sampling trap, and 28 unramified quaternion classes.
- [my-work/](my-work/) holds the thread's own scripts and two write-ups, [modular-arrangements.md](my-work/modular-arrangements.md) and [semimagic_geometry.md](my-work/semimagic_geometry.md).
- The continuation of 3 December, which Note 9 cites: [detcover/](detcover/RESULT.md) (determinant method on the cover), [auxform/](auxform/RESULT.md) (auxiliary forms), [symbols/](symbols/) (Hilbert-symbol laws on local boards), [ksymbols/](ksymbols/RESULTS.md) (symbols over cyclotomic fields and quartic symbols, [methods](ksymbols/METHODS.md)) and [qcheck/](qcheck/) (C++ checks).
- [content-twists/](content-twists/README.md), 5 December: the twists of the 128-fold cover by the contents of non-primitive progressions. Which are everywhere locally soluble (1200 of 704,124 in the surveyed range), which provably have no degenerate rational point, the family with a Brauer–Manin obstruction (a single physical middle line of prime content p ≡ 2 mod 3, from 417881), and the twists left open. With the [referee report](content-twists/REFEREE.md), code and tables.
- [jets/](jets/README.md), 5 December: the auxiliary-polynomial idea of Note 9 (item 5), measured. On the 128-fold cover the vanishing order of a form at the trivial lift reaches 65 times its degree at degree 5, eight times the ratio on the surface. Once the size of the coefficients is paid for, one prime reaches about 10^15 only at degree 4 and on one of the eight twists, a range the exhaustive searches already cover. With 7, 5, 3 and 2 used case by case, a Bombieri–Vaaler estimate gives about 10^24 (all eight twists) to 10^27 (one twist) at degree 4, but only off the zero locus of an unknown short form; a theorem needs a nonvanishing statement (the common zeros of short sections, or an index lemma on the cover) that is not known. With the [referee report](jets/REFEREE.md), code and tables.
- The 13 delegated investigations, one folder each with the report, sources and logs:

| Folder | Topic | Report |
| --- | --- | --- |
| definite-constraints | Definite quadratic forms; new necessary conditions | [results.md](subagents/definite-constraints/results.md) |
| gauss-k3 | Gaussian Frey object: the six-line K3 surface over Q(√−J) | [results.md](subagents/gauss-k3/results.md) |
| higher-reciprocity | Quartic, octic and Rédei symbols on partial boards | [results.md](subagents/higher-reciprocity/results.md) |
| hurwitz-incidence | Hurwitz quaternions and the four Gaussian phases | [derivations.md](subagents/hurwitz-incidence/derivations.md) |
| integral-patterns | Integral sieve with the proved sign and divisor conditions | [results.md](subagents/integral-patterns/results.md) |
| isotypic-dm | Forced points on untwisted cubics; isotypic decomposition | [results.md](subagents/isotypic-dm/results.md) |
| level3 | Level-3 structure, Eisenstein integers, χ₁₂ laws | [results.md](subagents/level3/results.md) |
| orbifold-nine | Orbifold fundamental group of the plane with nine lines of weight 2 | [RESULTS.md](subagents/orbifold-nine/RESULTS.md) |
| quadratic-control | The 4 × 4 orthogonal locus and controls over number fields | [results.md](subagents/quadratic-control/results.md) |
| research-subagent | K3 surface of triangles, Markov-type descent, dynamics | [k3-dynamics.md](subagents/research-subagent/k3-dynamics.md) |
| signed-cubics | Census of 816 signed cubics | [research.md](subagents/signed-cubics/research.md) |
| twist-census | Squarefree-part patterns for central value at most 3·10⁷ | [results.md](subagents/twist-census/results.md) |
| unitary-lift | Unitary (unistochastic) lifts of semi-magic matrices | [results.md](subagents/unitary-lift/results.md) |

## Known corrections

Recorded by the thread itself:

- A linear Néron–Tate pairing identity it used was false.
- "About 141 elliptic quotients over Q" was too strong; the correct count is 76 twist classes.
- The formulation with eight Hurwitz quaternions of common norm has a gap.
- The predicted set of bad primes of the Gaussian Frey K3 surface was too small; see the addendum to the sixth note.
- "Primes dividing J are ±1 mod 12" is weaker than first stated: it needs only that m² − a² is a square.
- Ideas taken from the cubes manuscript (finiteness for a fixed class, absence of parametric families, uniform Mordell–Lang) were already in the campaign's notes ([CubeTransfer.md](../notes/CubeTransfer.md), [CongruentDescent.md](../notes/CongruentDescent.md)) and were not new.
- Note 9, item 3: sampling local boards at primes below 200 suggested that seven of the eight 2-adic types are obstructed, through laws such as "p divides a corner root implies that the edge root is a residue mod p". This is false. Those strata are empty at small primes, and with every stratum populated (primes up to 68,633) all eight types are compatible. A law read off small primes or a few hundred partial boards proves nothing until each stratum of bad reduction is populated.
- Note 9, item 2 ("reciprocity closed", "no reciprocity law of any degree"): too strong. The argument, Harari's formal lemma applied at the constant square, gives for each finite set of Brauer classes an adelic point orthogonal to them, with finitely many local conditions. It does not cover a condition imposed at every prime at once, such as primitivity of all eight progressions; it says nothing about the whole Brauer group or about covers ramified along the degenerate locus; and a reciprocity probe is covered only once it is shown to come from finitely many Brauer classes on the open surface. The same statement for the surface itself was already in the public MagicNumbers archive (record `finite-brauer-boundary-20260912`), which states the same limits.
- Note 9, item 5: the proposed scale (a bound for the centre root far beyond 10^15, and gcd(a, b) ≪ e^{1/90}) used one prime at full strength and did not count the size of the auxiliary form. With both counted, the estimates for one prime do not exceed the searched range. See [jets/](jets/README.md).

The counting bound of Note 7 was stated there as unverified; Note 9 replaces it with a written proof, and the paper's §8 gives the version that was adopted.

## Not included

- The private handoff instructions, the conversation log, the snapshot of the campaign workshop (its notes are in [notes/](../notes/README.md)) and the cubes manuscript, which is published in the [semi-magic cubes repository](https://github.com/i-kacba/semi-magic-cubes).
- Third-party papers saved as text: `research-subagent/naskrecki.txt` (Naskręcki, arXiv:1210.6933) and `isotypic-dm/ge.txt`, `isotypic-dm/degeneracy.txt`.
- The compiled binaries `qcheck/qcheck` and `qcheck/qcheck2` (build them from the `.cpp` sources), bytecode caches, platform recording files, and `my-work/build_handoff.py`, which built the private handoff bundle.
- `higher-reciprocity/boards.jsonl.gz` (17 MB), the population of partial boards; `population.py` in the same folder writes it.

Local paths in these files are replaced by repository-relative paths, and the two machines the work ran on are described neutrally.
