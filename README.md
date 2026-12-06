# Magic square of nine squares

Can nine **distinct positive integer squares** fill a 3 × 3 grid so that every row, column and both diagonals have the same sum? The existence question remains open. This repository collects arithmetic restrictions on any such grid, bounds on how many primitive grids can occur, and Lean 4 proofs of individual results. [Read the paper (PDF)](paper/Manuscript.pdf) · [Research supplement](research/README.md) · [Lean sources](lean/)

## Results

Write `e` for the positive square root of the center and `u` for the smallest of the nine positive roots. A board is primitive if its nine roots have greatest common divisor one.

| Result | Scope | Paper |
|---|---|---|
| At least six distinct primes divide the product of the nine roots. The smallest root satisfies $4e^3<3u^{12}$, hence $e<u^4$. | Every primitive board. The six-prime proof uses the Lean-checked intermediate-index theorem for a center supported on three primes. | §2 |
| On either congruent-number curve the three axis points are independent if $2e^2\le K_n^7$. With all eight progressions primitive, $2e^2\le K_n^{16}$ suffices. | $n$ is the squarefree part of the parallel step, $b_n=4n(6/\gcd(6,n))^2$ and $K_n=\sqrt{(b_n+1)^2+b_n^2}$. | §3 |
| The number of primitive boards up to symmetry with $e\le E$ is $O(E^{3/8}(\log(2E))^{12})$. | A power saving over the elementary bound $O(E(\log E)^3)$. That the center roots of primitive boards have density zero is elementary: all their prime factors are $1\bmod4$. | §8 |
| If at least $k\ge2$ of the eight additive progressions have root gcd one, the count is $O(E^{1/3})$. Assuming Carlson's classification of the rational curves on the surface, it is $O(E^{3/(8\sqrt{2^{k-1}})}(\log(2E))^{12})$. | For $k=8$ the conditional exponent is about $0.03315$. Carlson's classification ([aiXiv:2612.00004](https://aixiv.online/abs/2612.00004)) is a preprint that no human referee has read; two AI systems re-read and recomputed it for a [companion project](https://github.com/i-kacba/magic-square-curves-lean/tree/main/carlson). The $O(E^{1/3})$ bound needs neither that classification nor the finite group calculation supplied here; the conditional exponents use the group calculation only for $k\ge5$. | §8 |

Section 9 lists formal declarations, including the five-prime lower bound and height and rank lemmas. The table of recorded Lean axiom dependencies covers these 24 declarations and the two intermediate-index declarations used in §2. The six-prime bound, the exponent 16 criterion and the counting theorems have written proofs. The counting section was read line by line by an independent AI system on 6 December 2026, and its repairs are applied: [audit of the counting theorems](paper/audit-counting/README.md). No person has read these proofs. [Recorded axiom output](paper/lean-axioms.tsv) · [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/MagicSquares.lean) · [Finite group calculation](paper/orbifold/)

## Research trail

The repository also keeps the raw record of the attack. AI agents wrote these files during the work. They are not refereed, some of their statements were later corrected or superseded, and the paper is the authoritative statement of results. Nothing in the trail settles the existence question.

- [Working notes](notes/README.md): the campaign's topical notes and its index of 3 December 2026.
- [Computational evidence](evidence/README.md): scripts, outputs, witness searches and Lean kernel logs.
- [Side attack](side-attack/README.md): a separate search for a direct reason for nonexistence, with its notes, subagent reports and known corrections.
- [Experiments of 5 December](experiments/README.md): three tests of precise statements (a depth floor on a rank-two axis, pairings for coincident step classes, size inequalities against boards over number fields), each with its counterexamples recomputed by a second reader.

## Reproduce the results

The project pins Lean 4.33.1 and its dependencies. The Lean directory contains the build instructions and the formalization index. [Lean project](lean/)

To typeset the paper, run the following in a TeX Live environment with pdfLaTeX. Both passes are needed for the theorem and bibliography references.

```sh
cd paper
pdflatex -halt-on-error Manuscript.tex
pdflatex -halt-on-error Manuscript.tex
```

The dated release includes the PDF and a two-file LaTeX archive. GitHub's full source archive also contains the Lean project and research supplements. [Download the release](https://github.com/i-kacba/magic-square-of-squares/releases/tag/v2026.12.03)
