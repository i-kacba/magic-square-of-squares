# Cross-axis pairings when both steps have the same squarefree class

Status:
- Written by an AI agent. **Not independently reviewed.** A second reader (an AI agent) recomputed
  identity (X) independently in exact arithmetic, on 606 configurations and on the quoted extremal cases,
  and likewise the two foreign-prime examples and the foreign primes of the control. See
  [SPOTCHECK.md](SPOTCHECK.md).
- Not peer reviewed.
- Nothing here decides the existence question for a 3×3 magic square of nine distinct squares.

## Question

The (2,2) theorem of [`effective-heights-lean/squares/THEOREM.md`](https://github.com/i-kacba/effective-heights-lean/blob/main/squares/THEOREM.md)
shows that the two marked ranks of a board are not both at most two. When the two steps S and D have
different squarefree classes, this empties the whole classical range. When sf(S) = sf(D), all six marks lie
on one curve, and the merged rank can still be 3 or 4. The theorem's tool is an exact identity that couples
the pairing of two marks on the same axis to the line contents. Does a second identity of that kind couple
the nine *cross* pairings ⟨P_i, Q_j⟩ (row mark against column mark) to board data, strongly enough to
exclude merged rank ≤ 4?

## Result ([REPORT.md](REPORT.md))

- **No, by this method.** Only the three *aligned* pairings (i = j) couple to board data, through the step
  S − D. The six others put their local mass on primes of absolutely irreducible ternary quadratic forms in
  (m, S, D). Those primes divide no cell and no step: up to 0.89·log e of mass sits on such *foreign*
  primes, in one example all of one sign. The only bound left for these entries is Cauchy–Schwarz, and an
  explicit 6×6 Gram model with axis ranks (3,3) and merged rank 4 satisfies every inequality the method has.
- **An exact identity survives.** For the aligned pairs, Σ_p |A_p(P_i,Q_i)| = K^×_i exactly, with
  K^×_i = ½ log(|T|/gcd(T, ∏_{k∈K_i}(m + kD))) − [2 | T] log 2 and T = (S − D)/gcd(S, D). It held at all
  21,126 odd-prime incidences of 5,436 tested pairs and on 2,130 held-out pairs with m up to 150 digits, and
  every stratum of its proof is populated. On its own it excludes nothing.
- **What this does not show.** The method tested here is the (2,2) height-coupling method extended to cross
  pairs. The result says that this method cannot reach merged rank ≤ 4 in the coincident case. It does not
  say that coincident boards with merged rank ≤ 4 exist, and it does not rule out other arguments (a sieve
  through the congruence P_i ≡ ±Q_i modulo primes of T is one untested idea, REPORT §6.2).
- **Control.** The board over Q(√17, √321) becomes coincident over Q(√17, √321, √494); its non-aligned
  values carry foreign primes too (29, 31, 43, 53, 59, 67, 103, 281, 331).

## Files

| File | Content |
|---|---|
| [REPORT.md](REPORT.md) | the report |
| `code/core.py` | exact arithmetic on nW² = X³ − X: marks, chord addition, local pole data, ξ |
| `code/gen.py`, `gen_mw.py` | set A (pairs of primitive progressions, r < 150) and the held-out set B (doubles of Mordell–Weil generators) |
| `code/analyze.py` | prime-by-prime test of (L), (B), (X), (Dy); writes the per-pair records |
| `code/check_nofactor.py` | factorisation-free test on set B |
| `code/strata.py`, `sizes.py`, `foreign.py` | strata census of (X), sizes, foreign-prime mass |
| `code/pari_check.py`, `pari_check_mw.py` | normalisation check against PARI `ellheight` |
| `code/control_sameaxis.py` | validation: the same-axis identity of THEOREM.md |
| `code/gram_model.py` | the 6×6 Gram model of REPORT §6.1 |
| `code/six_search.py` | centre crosses with a square corner |
| `data/cross150.txt.gz` | set A: 32,688 configurations (`n m S D i j` and the two progressions) |
| `data/cross150.jsonl.gz` | per-pair records of `analyze.py` on set A (5,436 pairs) |
| `data/mw.txt.gz` | set B: 6,762 configurations |
| `data/forms.txt` | the nine forms Δ_ij, their factorisations and determinants; the control's factorisations |
| `data/six_search_2e6.txt` | output of `six_search.py 2000000` |
| `out/*.out` | standard output of the analysis scripts |

## Requirements

- SageMath (tested with 10.10), run as `sage -python`, for every script that imports `core.py` with
  factoring (`gen.py`, `gen_mw.py`, `analyze.py`, `strata.py`, `pari_check.py`, `control_sameaxis.py`) and
  for `gram_model.py` (numpy).
- PARI/GP 2.19 for `gen_mw.py`, `pari_check.py`, `pari_check_mw.py`; set `GP` to the `gp` executable if it is
  not on the path.
- `check_nofactor.py`, `sizes.py`, `foreign.py`, `pari_check_mw.py` and `six_search.py` need only `python3`.

## Rerunning

Run from `code/` after `gunzip -k ../data/*.gz`. Each command below was rerun from a copy of this folder
before publication; the `out/` files are the outputs of that rerun (the original run kept only the tables
in the report). Times are wall-clock on one workstation under background priority.

| Command | What it checks | Time | Compare with |
|---|---|---|---|
| `sage -python gen.py 150 cross150.txt` | rebuilds set A | 7 s | `data/cross150.txt.gz` (identical) |
| `sage -python analyze.py ../data/cross150.txt cross150.jsonl` | (L) 73,218/73,218; (B) 128 misses, all in (E); (X) 21,126/21,126; (Dy) 5,436/5,436 | 7 s | `out/analyze.out`; the records equal `data/cross150.jsonl.gz` except the last digit of a floating-point ξ term in 54 of 5,436 lines |
| `sage -python strata.py ../data/cross150.jsonl` | REPORT §4.2 | 5 s | `out/strata.out` |
| `python3 sizes.py ../data/cross150.jsonl` | REPORT §4.3–4.4: total identity to 1.8·10⁻¹⁵, real-place cap 954/954, extremal pairs | < 1 s | `out/sizes.out` |
| `python3 foreign.py ../data/cross150.jsonl` | foreign mass: 0 on all 954 aligned, > 0 on 2,716 of 2,748 non-aligned, max 0.89 L | < 1 s | `out/foreign.out` |
| `python3 check_nofactor.py ../data/mw.txt` | set B: 5,396/5,396, 120 misses in 994 (E) pairs, 2,130/2,130, 6,390/6,390 | < 1 s | `out/check_nofactor.out` |
| `sage -python pari_check.py ../data/cross150.jsonl 300` | normalisation: 3.6·10⁻¹⁵, 8.5·10⁻⁵ | 20 s | `out/pari_check.out` |
| `python3 pari_check_mw.py ../data/mw.txt 150` | set B against PARI: 2.8·10⁻¹⁴ | < 1 s | `out/pari_check_mw.out` |
| `sage -python control_sameaxis.py 120` | same-axis identity: 213 pairs, 1,845 odd and 213 dyadic incidences, 0 misses | 6 s | `out/control_sameaxis.out` |
| `sage -python gram_model.py` | the Gram model of REPORT §6.1 | 2 s | `out/gram_model.out` |
| `python3 six_search.py 2000000` | 14.3 M centre crosses, 69 primitive coincident, none with a square corner | 14 s | `data/six_search_2e6.txt` (identical) |

Not rerun for publication; output of the original run shipped: `PMAX=16 sage -python gen_mw.py mw.txt 2 34 41
154 210 1254` (set B; `data/mw.txt.gz`). Its generators come from PARI's `ellrank` and `ellsaturation`, so
another PARI version may produce a different but equivalent set.

## Left out

- `cross60.*`, a smaller first run of set A (r < 60), superseded by `cross150`.
- The uncompressed data files (6 MB in all); the `.gz` files hold the same content.
