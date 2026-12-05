# Auxiliary forms on the cover: jet ranks

Status:
- Written by an AI agent.
- Refereed by an independent AI agent of another model family; the referee's repairs are
  incorporated.
- Not peer reviewed.
- Nothing here decides the existence question for a 3×3 magic square of nine distinct squares.

## Question

Note 9 ([../note9.md](../note9.md), item 5) proposed a search-free lower bound for the centre root e
of a board with eight primitive progressions. The board is ℓ-adically close to a lift of the trivial
square (1680 | a, b). A form of degree D vanishing to order t there then gives ℓ^t | F(P), and the
128-fold cover X should allow a much larger t/D than the surface V. The auxiliary forms on V are in
[../auxform/RESULT.md](../auxform/RESULT.md); the cover model is in
[../detcover/RESULT.md](../detcover/RESULT.md).

This folder measures what t/D is actually achievable at small degree and translates it into bounds for
e, honestly. That means counting the size of the forms, the twists of the cover, and several primes
case by case.

## Result ([REPORT.md](REPORT.md), §1)

- **Jet profile.**
  - On the normal model of X, the largest vanishing order ν(D) at the trivial lift gives
    ν/D = 16, 32, 48, 58.5, 65.2 for D = 1, …, 5. On V the ratio is 7.8 at D = 10.
  - Exact over Q: V at D ≤ 3 and X at D = 1. Also X at D = 2: ν = 64, with an exact certificate.
  - Measured modulo two primes: the rest.
- **Base locus.** The best forms contain the lifts of the conics a = 0 and b = 0, which carry no
  boards. Of the eight branches through the point, only these are contained (except V at D = 10).
  Whether other fixed curves exist is open.
- **Twists.** After signing at 7, boards with eight primitive progressions lie on one of 8 twists of
  X: the cuts of the complete graph on the four corners. This is a proof.
- **Thresholds, all off the zero locus of the form.**
  - Explicit integer forms: e > 10^5.7 with one prime and degree 1; e > 10^10.0–10^11.8 with primes
    7 and 5 at degree 1.
  - Estimated (Bombieri–Vaaler, Cauchy row heights), with primes 7, 5, 3, 2 case by case:
    10^26.97 at D = 4 and 10^30.46 at D = 5 (type-0, worst case), and 10^24.38 / 10^27.58 over all
    eight twists.
- **Verdicts.**
  - The one-prime explicit theorem T7 is **not a theorem** and is dropped. At best it would reach
    about 10^15, which an exhaustive search already covers.
  - A several-prime explicit theorem at D ≤ 3: dropped.
  - A several-prime existence theorem at D = 4–5: **parked on nonvanishing**. Nothing shows that the
    short form is nonzero at a board. That needs a uniform control of the common zeros of short
    sections, or an index lemma on X.

## Layout

| File | Content |
|---|---|
| [REPORT.md](REPORT.md) | the corrected report |
| [REFEREE.md](REFEREE.md) | the independent referee report (form-only edits; its section numbers refer to REPORT.v1.md) |
| [REPORT.v1.md](REPORT.v1.md) | the version the referee read |
| `code/jets.c`, `run.py` | one-point jet profiles, modular, Klein-split (V, Y, X; normal and radical models) |
| `code/jets2p.c`, `run2p.py` | two-point profiles {p, δ_A(p)} for Klein-invariant flip sets A |
| `code/jetsq.c`, `runq.py`, `qset.py` | multi-point profiles at arbitrary lifts (no symmetry split), with base test |
| `code/lifts.py` | admissible lifts and twist vectors at ℓ = 5, 3, 2 (local check) |
| `code/calib.sage`, `calib2.sage`, `calib3.sage`, `calibq.sage` | exact integer kernels and LLL forms (one point, one Klein block, progressive, multi-point) |
| `code/heights.py` | exact heights of the Taylor coefficients |
| `code/siegel.py`, `siegelk.py` | the author's first Bombieri–Vaaler estimates (superseded by the agreed table) |
| `code/agreed_table.py` | the single several-prime table of REPORT.md §7.5, from the referee's cost functions |
| `code/make_tables.py` | builds the result tables below from run directories |
| `results/profiles.tsv` | every one-point run: surface, embedding, D, prime, dimension, ν, dimension count, top kernel dimensions, pivots per degree |
| `results/base_test.tsv` | per run: tested window of t, where the axes enter the base locus, behaviour of the six other branches |
| `results/twist_pairs.tsv` | two-point orders for Klein-invariant flip sets, with admissibility |
| `results/multipoint.tsv` | multi-point systems at D = 1, 2, two primes, with admissibility and contained curves |
| `results/lifts.txt`, `heights.txt`, `agreed_table.txt` | outputs of `lifts.py`, `heights.py 20`, `agreed_table.py` |
| `results/lll/` | logs of the exact LLL calibrations (thresholds in log₁₀, except `calib.sage`'s `BEST` tuple, in bits) |
| `referee/` | the referee's code (`jets.py`, `axis.py`, `estimates.py`, `run-sage.sh`), and its logs |

## Requirements

- `python3` (standard library only for the `.py` files in `code/`);
- a C compiler with pthreads;
- SageMath (tested with 10.x) for the `.sage` files and for everything in `referee/` (run as
  `sage -python`, or `./run-sage.sh`).

Build from `code/`:

```sh
cc -O3 -march=native -o jets jets.c -lm -lpthread
cc -O3 -march=native -o jets2p jets2p.c -lm -lpthread
cc -O3 -march=native -o jetsq jetsq.c -lm -lpthread
```

## Rerunning

All of the following were run from inside this folder before publication (reduced runs where noted).
Times are wall-clock on one workstation; `run.py`/`run2p.py`/`runq.py` take a thread count as an
argument, and the full-scale runs used 3–4 threads. Commands in `code/` run from `code/`, commands in
`referee/` from `referee/`.

| Command | What it checks | Wall time | Compare with |
|---|---|---|---|
| `python3 run.py B 0 0 3 30 60 67108859 3 0123 30 2 111 rerun/V/p1/D3` (also D = 1, 2) | V profile; validation against auxform (dims 9, 39, 111; ν = 4, 10, 18) | < 1 s each | `results/profiles.tsv` |
| `python3 run.py B 255 0 2 95 800 67108859 12 012 140 2 1943 rerun/X/p1/D2 300` | X at D = 2: ν = 64, dim 1943 | 2 s | `results/profiles.tsv` |
| `python3 run.py B 199 0 3 75 520 67108859 13 0123 140 2 1471 rerun/Y/p1/D3 120` | Y at D = 3: ν = 59 | 1 s | `results/profiles.tsv` |
| `FLIP=45 python3 run2p.py B 255 0 2 70 800 67108859 12 0123 100 2 1943 rerun/X2p/p1/F45/D2 300` | two-point order 46 for a two-versus-two cut | 1 s | `results/twist_pairs.tsv` |
| `python3 qset.py > sets.txt`, then `python3 runq.py NAME D T NRAND 0 TT 2 runs_q <points of NAME>`, e.g. `twist_star_c++` at D = 1 (T 30, NRAND 160, TT 60) and `adm753` at D = 2 (T 62, NRAND 2050, TT 120) | multi-point orders 10 and 31 | 0.1 s, 36 s | `results/multipoint.tsv` |
| `python3 make_tables.py rerun_tables rerun runs_q` | rebuilds the tables from those runs; every rerun row is identical to a shipped row | < 1 s | `results/*.tsv` |
| `python3 lifts.py` | 32 / 64 / 8 admissible twist vectors at 5 / 3 / 2, 8 at all three; lifts per twist | 0.4 s | `results/lifts.txt` |
| `python3 heights.py 20` | exact heights of the coordinate series (reduced from order 30) | 0.6 s | `results/heights.txt` |
| `python3 agreed_table.py` | the several-prime table (REPORT.md §7.5) | 0.1 s | `results/agreed_table.txt` |
| `python3 siegel.py rerun/X/p1/D2/summary.json`; `python3 siegelk.py` | the author's first estimates (superseded) | < 1 s | REPORT.v1.md §4.4 |
| `sage calib.sage B 0 2 12` | exact LLL forms on V at D = 2 (best threshold 10^2.02) | 1.5 s | `results/lll/V_D2.log` |
| `sage calib2.sage 255 1 00 18 35 8,10,12` | one Klein block of X at D = 1 (10^5.53) | 1.8 s | `results/lll/X_D1_b00.log` |
| `sage calib3.sage 199 2 00 32 110 0` | progressive kernel, Y at D = 2 (10^5.60) | 4 s | `results/lll/Y_D2_b00.log` |
| `PTS="+++++++++:++++++++ +++++++++:++++++-+" sage calibq.sage 1 17 5.129283 1` | primes 7, 5 at D = 1, deck lift: 10^11.79 | 2 s | `results/lll/D1_deck_d1_75.log` |
| `./run-sage.sh jets.py V 1 6`, `V 2 12`, `V 3 20` | exact V profiles | 1.5 s each | `referee/v1.log`, `v2.log`, `v3.log` |
| `./run-sage.sh jets.py X 1 18` (add `--lll`) | exact X profile at D = 1; the order-12 form with ‖F‖₁ = 4932 | 2 s (5 s) | `referee/x1.log` |
| `./run-sage.sh jets.py X 1 32 --two-point` | exact two-point orders of the eight twists at D = 1 | 8 s | `referee/x1-cuts.log` |
| `./run-sage.sh jets.py X 2 65 --prime 1013` | X at D = 2 modulo 1013 | 54 s | `referee/x2-1013.log` |
| `./run-sage.sh estimates.py` | the referee's cost estimates and twist enumeration | 1.5 s | `referee/estimates.log` |
| `./run-sage.sh axis.py` | exact axis restriction at X D = 2 | 10 s | `referee/axis.log` |
| `./run-sage.sh jets.py X 2 65 --prime 1009 --exact-witness` | writes the exact certificate for X at D = 2 (ν = 64, top kernel dimension 6) as `x2-top-kernel.txt.gz`; the log differs from `x2-1009.log` only in the size of the assembled matrix | 3 min, 3.5 GB limit | `referee/x2-1009.log` |

**Full-scale runs** (not repeated for publication; three threads unless noted):
- X at D = 3, 4, 5:
  - `python3 run.py B 255 0 3 185 3200 67108859 13 012 260 3 10239 runs/X/p1/D3 300` (47 s);
  - `… 4 300 8200 67108859 14 012 420 3 26624 runs/X/p1/D4 300` (14 min);
  - `… 5 345 13700 67108859 15 012 520 3 51200 runs/X/p1/D5 300` (61 min, 2.6 GB).
- Y at D = 8: `python3 run.py B 199 0 8 270 6000 67108859 18 0123 380 4 21952 runs/Y/p1/D8 120`
  (18 min).
- The second prime is 67108837. The remaining arguments of every run are in `results/profiles.tsv`
  (surface, D, prime).
- The truncation T must exceed ν, and NRAND must exceed the largest Klein block.

## Omitted

- Compiled binaries; build them as above.
- The run directories with per-run `summary.json` and echelon-row files: 3 MB for the one-point runs,
  7 MB for the multi-point runs. `results/*.tsv` keeps every number used in the report. The commands
  above regenerate the directories.
- The referee's first, aborted X D = 2 attempt (log only) and its Sage cache directories.
- The exact certificate for X at D = 2 (6.4 MB compressed). The last command of the table above
  regenerates it; before publication the regenerated file was compared with the referee's and was
  identical.

Paths in the logs are relative. The computations ran on two workstations, described here only as
such.
