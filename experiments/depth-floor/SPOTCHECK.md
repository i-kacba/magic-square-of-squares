# Second-reader spot check

A second AI agent recomputed the key evidence named in the README. It wrote its own scripts from the
definitions in REPORT §2 and PART2 §1.1 and did not reuse the report's code. Everything below is exact
arithmetic except the final logarithms.

**1. The E₄₈₉₆ family (REPORT §4.1). CONFIRMED.** Using `spotcheck.py` (`python3 spotcheck.py`, under 1 s),
for q = 2…25: [q]P computed from P = (145², 127·145·161) on y² = x³ − 4896²x. In every member the rows 0 and
+1 are integer squares (six squares), the board is primitive, and D/lcm gcd(M_i, D) is 4896, or 288 for
q = 3, 14, 20 (the cases q ≡ ±3 mod 17). The table rows agree: q = 2 gives b = 5929630, L = 20.57, K_D/L = 0.2065;
q = 3 gives L = 45.77, K_D/L = 0.0619; q = 7 gives L = 246.60, K_D/L = 0.0172; q = 25 gives b with 1363 digits,
L = 3141.67, K_D/L = 0.00135. The K_S/L values (0.99, 0.67, 0.94, 0.995) and "all nine cells positive and
distinct" for these four members also agree. K_D stays fixed while L grows roughly like q², so the ratio tends to 0.

**2. Lemma 2 (REPORT §4.2). Partly checked.**
- (a) The equivalence argument was checked by reading. ⇒ is Theorem C of PART2 plus the finiteness of boards
  with bounded e. ⇐ takes γ(ε) as a maximum over a finite set. The argument is sound, given Theorem C as stated.
- (d) Even multiples: **CONFIRMED** with `spotcheck.gp` (`gp -q spotcheck.gp`, PARI/GP 2.17, under 1 s).
  log g_n / log n for M = 1, 2, 4 is 0.690/1.275/1.275 (k=3), 1.124/1.278/1.439 (k=5),
  0.958/1.076/1.076 (k=7) and 0.955/0.995/0.995 (k=9). The value at k = 9 is 0.9952, just *below*
  κ₀ = 0.99593, as REPORT §1 says.
- (c) The degree-two exponents κ_A (0.9957, 1.60, …) were **not recomputed**. They need canonical heights
  of quadratic points.

**README wording.** "No rational test object short of a board exists" is stronger than REPORT §4.2(b). There a
rational third mark is shown to need three rational points with abscissae in progression, and a small search
found none. That is an absence in a small box, not a proof.

Not checked: the two-support families, the 1,314-configuration count, the control.
