# Magic squares of nine distinct squares over number fields

Status:
- Written by an AI agent. **Not independently reviewed.** A second reader (an AI agent) checked in exact
  Q(√3) arithmetic that the ζ12 construction gives seven-square boards from rational Pythagorean triples,
  that each of the eight group-law boards has exactly eight Q(√3)-square cells, and that the twisted board
  (11 881 588, 457 470√3, 6 156 304√3) is a nine-square board over Q(√3, √2970397). The rank-two claim
  behind "infinitely many" was not rechecked. See [SPOTCHECK.md](SPOTCHECK.md).
- Not peer reviewed.
- Nothing here decides the existence question for a 3×3 magic square of nine distinct squares.

## Question

Over Q no 3×3 magic square of nine distinct squares is known. Over number fields they exist: the control
(m, S, D) = (425, 104, 304) is one over Q(√17, √321). The rational proofs in
[`paper/Manuscript.tex`](../../paper/Manuscript.tex) and in
[`effective-heights-lean/squares/THEOREM.md`](https://github.com/i-kacba/effective-heights-lean/blob/main/squares/THEOREM.md)
derive size inequalities that a rational board must satisfy (a centre floor e ≥ 65, e⁷ < 11(ab)², e < u⁴,
both steps ≥ 2(e−1)√(2e−1), −F ≥ 1, and arithmetic conditions). Is there a size inequality that holds on
every board over Q but fails on the boards over number fields, so that it could separate Q from them?

## Result ([REPORT.md](REPORT.md))

- **No size inequality separates Q.** Each tested size conclusion rests on the integrality of one
  nine-root quantity. Where it fails on boards over number fields, it fails equally on rational six-square
  boards (for example e⁷ < 11(ab)² fails on 16 of 9,841 catalogue boards and on 7 zoo members).
- **Many boards exist over number fields.** The searches found 4,013 boards with rational entries over
  fields of degree ≤ 8 (the search is complete for max |entry| ≤ 8.39·10⁶, which holds 1,376 of them). Only
  10 have degree ≤ 4, and 2 of those are positive (the control and Bremner's seven-square board). With coordinates in Q(√3) there are **infinitely many eight-square boards**:
  they come from Q(√3)-points of genus-1 curves of rank exactly 2 (j = 16000/3); the group law gives 8
  explicit boards with e from 2·10² to 3·10¹⁷. Two Galois-twisted boards (m, s√3, t√3) with m ≤ 10¹⁰ exist,
  Bremner's and a new one, (11 881 588, 457 470√3, 6 156 304√3).
- **The one Q-special input exposed** is the finiteness of the units of Q(i): when √3 ∈ K, rotation by
  ζ12 turns every Pythagorean pair around a square centre into a seven-square *hourglass*, and the proved
  rational bound "phase rank ≥ 3" fails (rank 2). The report records the resulting hourglass statement over
  number fields as a pointer, not a target with a proof strategy.
- **What this does not show.** The boards found over number fields refute the inequalities only as
  separators: they show that no argument of the form "a rational board must satisfy this size bound, and
  boards over number fields violate it" can work with these bounds. They say nothing about whether a rational
  board exists, and they do not refute the inequalities over Q, which are proved.

## Files

| File | Content |
|---|---|
| [REPORT.md](REPORT.md) | the report |
| `code/zoo.c` | exhaustive search for boards with rational entries and ≤ 4 squarefree classes (`tri`, `line`, `brute` modes) |
| `code/qzoo.c` | boards with coordinates in Q(√d) and ≥ 7 (≥ 8) F-square cells |
| `code/tzoo.c` | Galois-twisted boards (m, s√d, t√d) |
| `code/canon.py`, `qcanon.py`, `build_zoo.py` | canonical forms; merging the search outputs into the zoo |
| `code/analyze.py` | every quantity of REPORT §2 for a board with rational entries (`--heavy` adds the phase rank) |
| `code/analyzeF.py`, `phaseF.sage.py` | the same for boards over Q(√d) |
| `code/tables.py`, `summarize.py`, `crosscheck.py`, `qstruct.py`, `qtwist.py`, `tsummary.py` | tables and cross-checks |
| `code/final.sh`, `run_quad.sh`, `run_twisted.sh` | the batch scripts of the original run |
| `data/zoo_exhaustive.tsv` | the 4,013 boards: `m S D maxabs exhaustiveness sources` |
| `data/zoo_exhaustive.jsonl.gz` | `analyze.py` records for those boards |
| `data/zoo_heavy_input.tsv`, `zoo_heavy.jsonl` | the 242 members with phase ranks |
| `data/sixcat30.tsv.gz` | the 9,841 catalogue boards with centre ≤ 10³⁰ |
| `data/sixcat_sample1500.tsv`, `sixcat_sample1500_heavy.jsonl.gz` | the random 1,500 catalogue boards and their phase ranks |
| `data/tables.md` | the generated tables of REPORT §4 |
| `data/quad/` | `qzoo` outputs with at least one board, canonical classes, the ζ12 family boards; `log.txt` lists every (d, B) run with its count |
| `data/twisted/` | `tzoo` output for d = 3 and its classes; `log.txt` lists every d with its count |
| `data/zoo_quadratic.jsonl` | `analyzeF.py` records for the Q(√3) members |

## Requirements

- a C compiler (`cc -O2 -o zoo zoo.c -lm`, same for `qzoo.c`, `tzoo.c`);
- SageMath (tested with 10.10), run as `sage -python`, for `analyze.py`, `analyzeF.py`, `phaseF.sage.py`,
  `qstruct.py`;
- `python3` for the other scripts.

## Rerunning

Run from `code/` after `gunzip -k ../data/*.gz`. The commands marked *rerun* were run from a copy of this
folder before publication. Times are wall-clock on one workstation under background priority.

| Command | What it checks | Time | Compare with |
|---|---|---|---|
| `./zoo brute 400`, `./zoo brute 1500` | validation (i): direct enumeration, 13 and 27 boards | 1 s, 50 s | rows of `data/zoo_exhaustive.tsv` with maxabs ≤ 400, ≤ 1500 (*rerun*: identical) |
| `./tzoo 3 10000000000` | twisted boards over Q(√3) with m ≤ 10¹⁰ | 4.5 min | `data/twisted/d3.txt` (*rerun*: identical) |
| `./qzoo 3 12 7` | Q(√3)-boards with ≥ 7 square cells, root height ≤ 12 | 26 s | `data/quad/d3_B12_m7.txt` (*rerun*: identical) |
| `sage -python analyze.py IN.tsv OUT.jsonl` on the first 40 rows of `zoo_exhaustive.tsv` | the per-board quantities | 7 s | the same rows of `zoo_exhaustive.jsonl` (*rerun*: every field identical) |
| `sage -python analyze.py IN.tsv OUT.jsonl --heavy` on the first 12 rows of `zoo_heavy_input.tsv` | phase ranks | 7 s | the same rows of `zoo_heavy.jsonl` (*rerun*: every field identical) |
| `python3 tables.py ../data/zoo_exhaustive.jsonl ../data/zoo_heavy.jsonl sixcat30.jsonl ../data/sixcat_sample1500_heavy.jsonl` | REPORT §4 tables | < 1 s | `data/tables.md` (*rerun* with the original `sixcat30.jsonl`; see below) |

**Not rerun for publication; output of the original run shipped:**
- the exhaustive searches: `ORBITS=0,1 ./zoo tri 6144 1 0`, `./zoo tri 8192 16 $p` and
  `./zoo line 8388608 16 $p` for p = 0…15 (16 processes each, several hours in all), merged by `final.sh`
  into `data/zoo_exhaustive.tsv`;
- `run_quad.sh` (all twelve d) and `run_twisted.sh` (all squarefree d ≤ 200), apart from the two single runs
  above;
- the full `analyze.py` passes of `final.sh`, the catalogue pass `analyze.py sixcat30.tsv sixcat30.jsonl`
  and the sample pass with `--heavy`;
- `analyzeF.py`, `phaseF.sage.py`, `qstruct.py`, `qtwist.py`, `tsummary.py`, `crosscheck.py`.

## Left out

- The raw outputs of the exhaustive tri and line runs (about 4 MB, under `data/runs/` in `final.sh`);
  `data/zoo_exhaustive.tsv` keeps every board they found, with its sources.
- `sixcat30.jsonl`, the `analyze.py` records of the 9,841 catalogue boards (16 MB). Regenerate with
  `sage -python analyze.py ../data/sixcat30.tsv sixcat30.jsonl`. `tables.py` needs it for the catalogue
  column of REPORT §4.3.
- The catalogue `grids.tsv` itself: it is written by `catalogue.py` in
  [`side-attack/subagents/integral-patterns/`](../../side-attack/subagents/integral-patterns/);
  `data/sixcat30.tsv.gz` holds the rows used here.
- Empty `qzoo` and `tzoo` outputs (the runs that found nothing; their counts are in the two `log.txt` files),
  superseded partial runs, `zoo_small.tsv` and `sixcat.*` with their analyses (not used in the report), and
  compiled binaries.

One generated file was refreshed for publication: `data/tables.md` had been written while the catalogue
phase-rank sample was still running (1,118 of 1,500 done). Regenerated from the shipped data it reads
1,500 of 1,500 at rank 4, as the report states; no other line changed.
