# Second-reader spot check

A second AI agent recomputed the key evidence named in the README. It used its own script, exact arithmetic
in Q(√3) with an exact square test, and did not reuse the report's code. Run
`python3 spotcheck.py data/quad/zeta12_family_boards.txt` (under 1 s).

**1. The ζ12 hourglass from Pythagorean triples. CONFIRMED, with seven squares, not eight.**
- The identity v₁ = v₀ + v₂ holds because ζ6 = 1 + ζ6². Also e² ± Im(z²) = (a ± b)² for z = a + ib with |z| = e.
- Checked exactly on (3,4,5), (5,12,13), (8,15,17), (20,21,29) and (119,120,169). Each board (e², v₁, −v₂) has
  exactly **seven** Q(√3)-square cells and nine distinct cells. The two non-square cells are the fourth pair
  e² ± (v₁ + v₂).
- (25, 12 − (7/2)√3, 12 + (7/2)√3) is totally positive; the 5-12-13 board is not.

**2. The eight-square boards over Q(√3). CONFIRMED for the eight listed members.**
- Each of the eight group-law boards in `data/quad/zeta12_family_boards.txt` has exactly **eight** Q(√3)-square
  cells, the centre included, and nine distinct cells. The ninth cell is a corner of the fourth pair.
- Each board is positive at one real embedding.
- These boards come from Q(√3)-points of the genus-1 curves, not from rational Pythagorean triples. The
  README says this correctly.
- The claim "infinitely many" rests on the rank-two computation, which was **not rechecked**.

**3. The twisted board (11 881 588, 457 470√3, 6 156 304√3). CONFIRMED.**
- The eight outer cells are Q(√3)-squares and the nine cells are distinct and totally positive.
- The centre is 4·2970397 and is not a Q(√3)-square, so all nine cells are squares in Q(√3, √2970397).
- Bremner's (532, 130√3, 176√3) passes the same test, with centre 4·133.

**Not checked.** The exhaustive searches and the claim that only two twisted classes exist with m ≤ 10¹⁰. The
phase ranks, the size statements Z0–Z5, and the rank bounds were not checked either.
