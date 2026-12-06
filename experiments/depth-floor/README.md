# A floor for the pole depth on a rank-two axis

Status:
- Written by an AI agent. **Not independently reviewed.** A second reader (an AI agent) recomputed the
  E₄₈₉₆ family (q = 2, …, 25) and the even-multiple table of REPORT §4.2(d) independently in exact
  arithmetic, and checked the equivalence argument of §4.2(a) by reading. The degree-two exponents were not
  recomputed. See [SPOTCHECK.md](SPOTCHECK.md).
- Not peer reviewed.
- Nothing here decides the existence question for a 3×3 magic square of nine distinct squares.

## Question

The (2,2) theorem of [`effective-heights-lean/squares/THEOREM.md`](https://github.com/i-kacba/effective-heights-lean/blob/main/squares/THEOREM.md)
leaves one sector of boards open: an axis whose three marks have rank two (a *deficient* axis). There, §5
of THEOREM bounds the relation size ν by (2/√3)H / max{K_D, f(n)}, where K_D is the common pole depth of
the three marks of the axis. Two candidate lemmas would close that sector:

1. **A depth floor.** On configurations with two rows of integer squares, K_D ≥ c·log e for some absolute
   c > 2/(5√3).
2. **A restricted common-divisor estimate.** The estimate G_board(κ) of
   [`squares/depth/PART2.md`](https://github.com/i-kacba/effective-heights-lean/blob/main/squares/depth/PART2.md)
   §1.2 with κ < 23√3/40 (its Theorem C).

## Result ([REPORT.md](REPORT.md))

- **Lemma 1 is false.** On the six-square family on E₄₈₉₆ of PART2 §5, K_D stays at ½ log 4896 (½ log 288
  when q ≡ ±3 mod 17) while log e → ∞: K_D/log e = 0.00135 at log e = 3142. Every two-support family behaves
  the same way, with K_D/log e ≈ 0.8/ν². All 1,314 configurations with ν ≥ 3 lie below the threshold
  0.2309. The computations are exact integer arithmetic.
- **Lemma 2 is equivalent to the goal, so it reduces nothing.** G_board(κ) for some κ < κ₀ holds if and only
  if only finitely many primitive boards have a deficient axis. No rational test object short of a board
  was found: in a configuration with two square rows the third mark is quadratic unless three rational
  points have abscissae in progression, and a small search found none. Every class of pairs that
  could be tested instead needs an exponent near or above κ₀ = 0.99593 along infinite families: rational
  doubles, even multiples in rank-two lattices of doubles (exponent 1.08–1.44 for k ≤ 7, 0.995 at k = 9), and
  degree-two pairs with the board's progression structure (0.9957 at worst for ν = 2, at least 1.60 for
  ν ≥ 3).
- **What this does not show.** The counterexample refutes the depth floor *on configurations with two square
  rows*, the class tested. It says nothing about boards themselves, where the floor is equivalent to the
  open sector. It does not refute G_board(κ), and it does not exclude other ways of bounding the rank-two
  sector; it shows only that these two lemmas cannot be proved from the structure of partial boards.
- **Control.** The board over Q(√17, √321) has marked ranks (3,3), so neither lemma applies to it; it is
  consistent with both.

## Files

| File | Content |
|---|---|
| [REPORT.md](REPORT.md) | the report |
| `code/common.py`, `heights.py` | exact helpers: K_D, configurations from two square rows, canonical heights from the abscissa |
| `code/exp1.py`, `exp1_analyse.py` | Lemma 1: K_D/log e on the E₄₈₉₆ family, two-support families, the Bremner–Sallows line families, generic six-square configurations |
| `code/extremal.py` | the explicit E₄₈₉₆ members of REPORT §4.1 |
| `code/exp2.py` | Lemma 2: common divisors on the degree-two board pairs |
| `code/exp2_validate.py` | validation of the unit-prime formula by a full computation in the quadratic field |
| `code/exp2_counter_even.py` | even multiples of the PART2 §1.1 counter-family (REPORT §4.2 d) |
| `code/exp2_rational.py` | search for rational progressions of abscissae on rank-two E_n |
| `code/control_ranks.py` | marked ranks of the control over Q(√17, √321) |
| `out/*.out` | standard output of each script |
| `out/exp1.json.gz`, `exp2.json.gz`, `exp2_rational.json` | per-configuration records written by `exp1.py`, `exp2.py`, `exp2_rational.py` |

## Requirements

SageMath (tested with 10.10); every script runs as `sage -python`. `exp1_analyse.py` needs only `python3`.

## Rerunning

Run from `code/`. Each command was rerun from a copy of this folder before publication. Times are
wall-clock on one workstation under background priority.

| Command | What it checks | Time | Compare with |
|---|---|---|---|
| `sage -python exp1.py 80` | Lemma 1 on all families; validation on Bremner–Sallows and the E₄₈₉₆ exception | 13 s | `out/exp1.out` (identical) |
| `sage -python extremal.py` | the E₄₈₉₆ members of the extremal table | 6 s | `out/extremal.out` (identical) |
| `sage -python exp2.py` | κ_A, κ_B on the degree-two pairs; validation on the PART2 §1.1 table | 19 s | `out/exp2.out` (identical) |
| `sage -python exp2_validate.py` | the four depth claims and the unit-prime formula in K | 9 s | `out/exp2_validate.out` (identical) |
| `sage -python exp2_counter_even.py` | the M = 1, 2, 4 table of REPORT §4.2 (d) | 4 s | `out/exp2_counter_even.out` (identical) |
| `sage -python exp2_rational.py 2500 4` | 126 rank-two curves, no rational progression | 50 s | `out/exp2_rational.out` (identical) |
| `sage -python control_ranks.py` | Gram determinants 26.76 and 40.53 of the control | 34 s | `out/control_ranks.out` (identical) |
| `gunzip -k ../out/exp1.json.gz && python3 exp1_analyse.py ../out/exp1.json` | the ν²·median column of REPORT §4.1 (0.64–0.96 varying n, 0.67–0.87 fixed n) | < 1 s | `out/exp1_analyse.out` (produced for publication from the shipped records) |

`exp1.py` and `exp2.py` rewrite `out/exp1.json` and `out/exp2.json`; the shipped copies are compressed.

## Left out

Nothing beyond compression: the two JSON record files are shipped gzipped (1.5 MB uncompressed).
