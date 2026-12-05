# Content twists of the 128-fold cover

Status:
- One written report and one independent referee report by an AI agent of another model family.
- Not peer reviewed.
- Nothing here decides the existence question for a 3×3 magic square of nine distinct squares.

## What this is

A board whose eight three-term progressions are all primitive lies on one of eight dyadic twists of the smooth, simply connected 128-fold cover X of the magic-square surface V. Each of those twists contains a signed trivial square, so no Brauer–Manin or descent argument can exclude such boards (`../note9.md`, item 2).

A board with a non-primitive progression lies on a twist of X by the squarefree contents of its non-primitive lines. This folder surveys those content twists. The cover model is in `../detcover/RESULT.md`.

Results ([REPORT.md](REPORT.md); corrections from [REFEREE.md](REFEREE.md) are incorporated):

- **Degenerate points.** The degenerate rational points of V are exactly the points of the 128 conics over a = 0 or b = 0. Hence twists with a non-primitive physical middle line, or with non-primitive lines in two directions, contain no degenerate rational point (proof).
- **Local solubility.** Of 704,124 labelled content twists (at most two non-primitive lines; contents with at most two primes, each below 200), **1200** are everywhere locally soluble. All 1200 have parallel non-primitive lines.
- **Degenerate points on those 1200.**
  - 36 contain a conic point;
  - **548** (274 row patterns and their transposes) provably contain none;
  - 616 are undecided.
- **Single physical middle line with prime content p < 10⁸.** 276 twists are everywhere locally soluble.
  - The 158 with p ≡ 2 mod 3 have an explicit Brauer–Manin obstruction: from 417881, one witness 𝒜 = (6, t₁t₂/x₀₀²).
  - The 118 with p ≡ 1 mod 3 pass the tested Note-9 tangent-symbol family: from 4555489.
- **Single physical diagonal with prime content.** From 577 on, the twists are locally soluble, have no degenerate point, and pass the tested family.
- **Open.** The full Brauer groups of these targets are open.

## Layout

- `REPORT.md` — the report.
- `REFEREE.md` — the referee report.
- `code/` — scripts. Run them from inside `code/`.
- `code/tables/` — small result tables:

| Table | Content | Produced by |
|---|---|---|
| `goodprimes.txt` | the 33 primes 5 ≤ q < 49152 where some unit twist has no F_q-point, with the attained classes | `./localimg good 5 49152` (INCOMPLETE lines) |
| `img2.txt`, `img3.txt` | images of V(Q₂), V(Q₃) in twist-class space (512, 64 classes) | `./localimg padic 2 64 60`, `./localimg padic 3 54 37` |
| `census_els.tsv` | the 1200 everywhere locally soluble classes of the census | `census.py` |
| `census_summary.txt` | census totals per line pattern and number of prime factors | `census.py` (standard output) |
| `conic_found.tsv` | the 18 row patterns with a conic point (search height 3000) | `conic.py 3000` |
| `ranks_rows.tsv` | per row pattern: rank bounds of the three quotients on both isogenous models, lift test, verdict (point / none / open) | `ranks.py` |
| `law_compat.txt` | which (2-adic, 3-adic) class pairs admit a zero sum of the 224 tangent symbols | `law.py 1` |
| `single_line_els_primes.txt` | single non-primitive line, prime content below 2·10⁵, locally soluble | `bigprimes.py 200000` |
| `middle_line_els_primes.txt` | single middle line, prime content below 10⁸, locally soluble, with p mod 3 | `diagsearch.py 100000000` |

## Requirements

- `python3` with `numpy` (needed by `conic.py` and `diagsearch.py`);
- a C compiler;
- PARI/GP `gp` with `ellrank` (2.15 or later). Set the environment variable `GP` if `gp` is not on the path.

## Rerunning the main checks

All commands run from `code/`. Times are for one core.

```sh
cc -O2 -o localimg localimg.c
./localimg good 5 49152 | grep INCOMPLETE > tables/goodprimes.txt   # 15 s
./localimg padic 2 64 60 > tables/img2.txt                         # < 1 min
./localimg padic 3 54 37 > tables/img3.txt
python3 validate.py              # sign-shift identities, Bremner contents, conic classes
python3 validate_local.py        # local machinery on conic points and Bremner's board
python3 degenerate_check.py 400  # degenerate rational points up to m <= 400: only a=0 or b=0
python3 census.py 2 2 census_k2.tsv > tables/census_summary.txt   # about 3 min; rewrites tables/census_els.tsv
python3 conic.py 3000            # conic points matching ELS row patterns
python3 ranks.py                 # rank-zero certificates and exact torsion lifts, about 2 min
python3 bigprimes.py 200000      # single lines beyond the range, about 4 min
python3 diagsearch.py 100000000  # single middle line up to 1e8, about 8 min
python3 law.py 1                 # local symbol sets and the compatibility table, about 17 min
python3 apply_law.py             # law on conic points and on the census
python3 law_closed_form.py       # the law as a character identity on contents mod 24
python3 elementary_law.py        # the same relations from the manuscript's character laws
python3 witness.py 417881 6      # the obstructing class on the twist of content 417881
python3 bm_controls.py           # controls with rational points, obstructed and compatible targets
python3 bm2.py checkq 5 7 11 13  # tangent symbols vanish at q >= 5 on primitive points
```

Files left out:
- `census_k2.tsv`, the full census of 704,124 classes, about 36 MB. Regenerate with `python3 census.py 2 2 census_k2.tsv`.
- `law_table_s1.pkl`, the full local symbol sets (binary). Regenerate with `python3 law.py 1`.
- Compiled `localimg`, the generated `ranks.gp`, and run logs.
