# Own pole depth on a deficient axis, and the restricted common-divisor estimate

References used throughout:
- THEOREM = [`effective-heights-lean/squares/THEOREM.md`](https://github.com/i-kacba/effective-heights-lean/blob/main/squares/THEOREM.md);
- PART2 = [`effective-heights-lean/squares/depth/PART2.md`](https://github.com/i-kacba/effective-heights-lean/blob/main/squares/depth/PART2.md);
- PART4 = [`magic-square-curves-lean/seven/marks/PART4.md`](https://github.com/i-kacba/magic-square-curves-lean/blob/main/seven/marks/PART4.md).

## 1. Verdicts

**Experiment 1 (own depth K_D): KILL.** The E₄₈₉₆ six-square family keeps K_D = ½ log 4896 fixed while
log e → ∞ (K_D/L = 0.00135 at L = 3142). On every two-support family, K_D/L ≈ 0.8/ν². No content argument
based on two square lines can bound K_D below. Confidence: very high. The kill is exact arithmetic on a refereed family.

**Experiment 2 (G_board(κ), Theorem C): KILL as a target. The hypothesis is not refuted, and cannot be.**
G_board(κ) is logically equivalent to "finitely many boards have a deficient axis", so it reduces nothing.
No rational board pair was found in any configuration short of a board. Every testable enlargement of the
class of board pairs reaches or exceeds κ₀ = 23√3/40 = 0.99593 along infinite families: rational doubles, even multiples in
rank-two lattices of doubles, and AP-structured pairs with one quadratic mark. Two small members sit just below κ₀ (0.9957 and
0.995); the limits along the families are ≥ 1. Confidence: high on all facts. The
judgment "dead as a route" is high.

## 2. Statements tested

Notation of THEOREM. Cells m + iS + jD, i, j ∈ {−1,0,1}. A **D-line**
(row) is i fixed, with middle M_i = m + iS; its mark is P_i = (M_i, y_i) on E_D: y² = x³ − D²x. The mark is a
rational double iff the three cells of the row are squares. Put n = sf(D), L = ½ log m (= log e when the centre is a square),
H = L + ½ log 2, and

  K_D = ½ log( D / lcm_i gcd(M_i, D) ).

This is the common pole depth of the three normalised abscissae M_i/D. For a primitive board it equals ½ log(D/g₋g₀g₊).
A **deficient** axis has marks of rank two, with primitive relation c and ν = ‖c‖∞. THEOREM §5 gives
ν < (2/√3)H / max{K_D, f(n)}. Since ν ≥ 5, a deficient axis has K_D < 2H/(5√3) ≈ 0.2309 H.

**H1 (Experiment 1).** There is an absolute c > 2/(5√3) such that every integral configuration with coprime
square roots and **two D-lines of integer squares** has K_D ≥ c·L. On boards alone, H1 is equivalent to "no deficient
board with large e" (by the inequality above). So H1 has content only on a larger class, and two square
D-lines is the class tested here.

**H2 (Experiment 2)** is G_board(κ) of PART2 §1.2. Take g_n(R,R′) = ∏_{p∤2n} p^{min(v_p B(R), v_p B(R′))}
with x(R) = a/B(R)² on E_n. For every ε > 0 there is a uniform γ(ε) with
log g_n ≤ ε(ĥ(R)+ĥ(R′)) + κ log n + γ(ε) on the board pairs:
(A) (T₋^ε, T₊^ε), T_±^ε = ε_±P_± − P₀, for C_ε ≠ 0;
(B) ([M]P_i, [M]P_j), M = lcm of the nonzero |C_ε|, where {i,j} omits one k with c_k ≠ 0.
Theorem C: H2 with κ < κ₀ = 23√3/40 = 0.99593 closes sector (2,3) for log e > L₀.
**Measured exponent** (regime A, ε_A = 1/160, as in the proof): κ_A = (Σ_ε log g(A_ε) − ε_A Σ_ε(ĥ+ĥ)) / (#phases·log n).
I also report the per-phase maximum. For (B): κ_B = (log g(B) − ε_B·heights)/log n with ε_B = 1.1·10⁻¹⁴ (the
value of Theorem C at κ = ½).

## 3. Data, code, validation

Code: [`code/`](code/) (SageMath 10.10, run as `sage -python`). Outputs: [`out/`](out/). Exact integer
and rational arithmetic throughout; floats only in final logs and in the real part ξ of the heights.

| Object | Count | Script |
|---|---:|---|
| E₄₈₉₆ family (PART2 §5): P = (145², 127·145·161) on E₄₈₉₆, rows P and [q]P, q = 2…25, 3 labellings | 72 | `exp1.py`, `exp2.py` |
| Two-support families on fixed twists: marks [a]2G, [b]2G, G a generator, 15 curves (n = 5…154), 14 pairs (a,b) | 630 | same |
| Two-support families with varying twist: x(T)/n = u, marks [a]2T, [b]2T, about 80 values of u. Covers the profile curves 012/021/102 of PART4 ((a,b) = (2,1), (1,2), labels (0,1), (−1,1)) | 924 | same |
| The two genus-1 line families of PART4 with two full rows (Bremner–Sallows row 0 or 1 fixed, the other row over doubles of E₁₅₄, coefficients in [−3,3]²) | 736 | `exp1.py` |
| Generic six-square configurations: all pairs of primitive progressions (r < 80) in one class, 3 labellings | 303 | `exp1.py` |
| Bremner–Sallows seven (m, S, D) = (425², −41496, 138600); control (425, 304, 104) over Q(√17, √321) | 2 | `exp1.py`, `control_ranks.py` |
| Degree-two board pairs on the two-support families above (24 + 63 + 498) | 585 | `exp2.py` |
| Full computation in K = Q(√A(M₋)) on 6 small members | 6 | `exp2_validate.py` |
| Rational progressions x(P₋)+x(P₊) = 2x(P₀) on E_n, rank exactly 2 (PARI bounds), n ≤ 2500, box ±4 | 126 curves | `exp2_rational.py` |
| Counter-family of PART2 §1.1, members k = 3, 5, 7, 9, multipliers M = 1, 2, 4 | 12 | `exp2_counter_even.py` |

**Validation.**
1. K_D on E₄₈₉₆ gives exactly ½ log 4896 except for q ≡ ±3 (mod 17), where it gives ½ log 288. This is the exception PART2 §5 states.
   Bremner–Sallows is recognised with 7 squares, rows {0,1} and column {−1}.
2. g_n and the heights reproduce the PART2 §1.1 table. For k=3: log n 10.90, ĥ+ĥ 38.40, log g_n 7.52, ratio 0.690. For k=5: 23.06, 106.55, 25.91, 1.124.
   The x-only height formula (`heights.py`, from THEOREM §2) equals Sage's height/2.
3. In the quadratic field, all four depth claims used in §4.2 hold on all 6 members. The full normalised log g over K
   is greater than or equal to my unit-prime formula, with excess 0 to 3.6.

## 4. Evidence

### 4.1 Experiment 1: K_D/L

| Source | N | below 0.2309 | min K_D/L | ν²·median(K_D/L) |
|---|---:|---:|---:|---|
| E₄₈₉₆ (ν = q) | 72 | 72 | 0.00128 | ≈ 0.84 (0.56 if q ≡ ±3 mod 17) |
| two-support, fixed n, ν = 2 / 3–4 / ≥ 5 | 45 / 90 / 495 | 30 / 90 / 495 | max for ν≥5: 0.0389 | 0.67–0.87 |
| two-support, varying n, ν = 2 / 3–4 / ≥ 5 | 264 / 264 / 396 | 172 / 264 / 396 | max for ν≥5: 0.0395 | 0.64–0.96 |
| Bremner–Sallows line families (n = 154, not deficient) | 736 | 600 | 0.0402 (L = 107) | — |
| generic small six-square configurations | 303 | 2 | 0.2125 | — |
| Bremner–Sallows seven (sporadic) | 1 | 0 | 0.712 | — |

So every configuration with ν ≥ 3 is below the threshold (1,314 of 1,314), and the maximum for ν ≥ 5 is 0.0395.

**Extremal members, all from families.** E₄₈₉₆: e = 145b_q, m = 145²b², D = 4896b², S = a² − 145²b², where x([q]P) = a²/b².

| q | b_q | D / lcm g_i | L | K_D/L | K_S/L | all nine cells positive and distinct |
|---|---|---:|---:|---:|---:|---|
| 2 | 5929630 | 4896 | 20.6 | 0.2065 | 0.99 | yes |
| 3 | 522073780001606019 | 288 | 45.8 | 0.0619 | 0.67 | yes |
| 7 | 105 digits | 4896 | 246.6 | 0.0172 | 0.94 | yes |
| 25 | 1363 digits | 4896 | 3141.7 | 0.00135 | 0.995 | yes |

Further extremal members:
- Two-support family on a fixed twist, n = 30, (a,b) = (7,9), labels (−1,1): K_D/L = 0.0046 at L = 348.
- Varying twist, (3,5), u = 16/17, n = 561: K_D/L = 0.0183 at L = 209.

All of these are genuine six-square configurations. Their D-axis has rank two over Q̄ with relation (0, b, −a), and their S-axis has rank
three. This is exactly the (2,3) pattern, refereed for E₄₈₉₆ in PART2 §5.

**Mechanism (sketch, not refereed).** Take a relation c = (0, b, −a). Then P₀ = [a]R and P₊ = [b]R with gcd(a,b) = 1.
At a good odd prime, the two marks are both deep only where R itself is deep, so K_D ≤ (pole depth of R) + O(log n) ≤ ĥ(R) + O(log n).
Meanwhile L ≥ ν²ĥ(R) − O(1). Hence K_D/L ≲ 1/ν², which the constants 0.64–0.96 confirm. For non-deficient pairs on a fixed n, K_D ≈ ½ log n + log gcd(B₀, B₊), which is bounded along generic sequences.

### 4.2 Experiment 2

**(a) Logical status.** G_board(κ) for some κ < κ₀ holds if and only if only finitely many primitive boards have a deficient axis.
The ⇒ direction is Theorem C. For ⇐, take γ(ε) to be the maximum over the finite set; this direction is ineffective. So H2 is the target in another form. It is useful only if it can be proved for a class of pairs defined without a board.

**(b) No rational test object was found.** Consider a configuration with two square D-lines. Its third mark P_k has rational
abscissa. If y_k ∉ Q, the conjugation σ of Q(y_k) gives σP_k = −P_k. Applying σ to the relation gives 2c_kP_k = 0, so c_k = 0.
Every (A) pair contains T^ε with P_k or P₀ quadratic. Every (B) pair omits an index with c ≠ 0, and so contains P_k. A rational third mark
would need A(M_k) = □: three rational points with abscissae in progression. The search over 126 rank-two E_n
(n ≤ 2500, box ±4) found **none**. That absence is uninformative: the expected number of such points in a small box is close to zero anyway. It only means no family exists to test.

**(c) Degree-two board pairs (six-square deficient configurations, third mark quadratic).** At each unit prime p | S
(p ∤ 2Dy₀, s = v_p S):
- p splits in K;
- T₋^ε is deep to order ≥ s at exactly one prime above p;
- T₊^ε has depth s iff ε₊y₊ ≡ y₀ (mod p);
- [M]P₋ and [M]P₀ have depth ≥ s at both primes above p.

All four were validated in K. Hence, normalised by degree, Σ_ε log g(A_ε) ≥ log S^u and log g(B) ≥ log S^u, where S^u is the part of S prime to 2Dy₀.

| Family | N | log S^u / 2L | κ_A min (needed; must stay < 0.9959) | per-phase max of log g/(ĥ+ĥ) | κ_B min |
|---|---:|---|---|---|---:|
| E₄₈₉₆, n = 34 fixed | 24 | 0.65–1.00 (→1) | 2.72 (q=2) … 431.9 (q=25), linear in L | 0.26–0.28 | 11.3 |
| fixed n, ν = 2 / 3–4 / ≥5 | 7 / 14 / 42 | — | 1.75 / 2.84 / 10.6 | — | 7.3 |
| varying n, ν = 2 / 3–4 / ≥5 | 83 / 166 / 249 | — | **0.9957** / 1.60 / 5.95 (medians 1.40 / 2.2–4.4 / 8–11) | — | 4.1 |

Extremal varying-twist members: (a,b) = (1,2), u = 37/7, n = 85470, L = 26.6, κ_A = 0.99569 (per-phase max 2.01);
(1,3), u = 57/22, n = 3467310, κ_A = 1.603. In these families log n/L ≈ 0.34/0.15/0.05 for ν = 2/3/5. So n
grows like a board's twist would, and the exponent still exceeds κ₀ for every ν ≥ 3.

These pairs have degree two. Vojta's degree-two inequality (PART2 §1.5) carries a discriminant term that (G) lacks, so
this does not refute H2 or Corollary C′. What it does show is that the AP structure plus two rational doubles already forces
log g ≈ log S, with S ≥ e^{3/2}. Any proof of H2 must therefore use the rationality of the third mark, which is the third square row: the full board.

**(d) Rational pairs of the shape (B) in rank-two lattices of doubles.** The counter-family of PART2 §1.1 (doubles U₁, U₂ on
E_n of rank ≥ 2), multiplied by M = 2, gives exactly the regime-B shape (M even). Proposition 1.4 excludes only odd multiples.

| k | log n | log g_n / log n, M = 1 | M = 2 | M = 4 |
|---|---:|---:|---:|---:|
| 3 | 10.90 | 0.690 | **1.275** | 1.275 |
| 5 | 23.06 | 1.124 | **1.278** | 1.439 |
| 7 | 54.08 | 0.958 | **1.076** | 1.076 |
| 9 | 88.12 | 0.955 | 0.995 | 0.995 |

Multiplication never lowers g_n at odd good primes. PART2 gives log g_n ≥ 2h − O(1) and log n ≤ 2h + O(1), so the
lim inf is ≥ 1 > κ₀. So clause (B) cannot be proved from "even multiples of doubles in a rank-two lattice" either.

## 5. Controls

Control (m, S, D) = (425, 304, 104) over Q(√17, √321), from [`out/control_ranks.out`](out/control_ranks.out).
- Over K each axis has marks on two quadratic twists. P₀ is orthogonal to the other two, and the other two are independent: the Gram
  determinant on E_{17·104} is 26.76 and on E_{17·304} it is 40.53 (Sage normalisation). So the marked ranks are **(3,3)**: the control
  lies in the generic sector and has no deficient axis.
- K_D/L = 0.767 and K_S/L = 0.945. The contents are all 1; e = 5√17 is below the analytic floor 24. H1 and H2 constrain only deficient axes, so neither is
  tested by the control. It is consistent with both: K_D lies far above 0.231L, and there are no board pairs.
- Every kill above uses rational families. None of them uses anything that would fail over a number field.

## 6. Kill details and what survives

**Experiment 1.** The counterexample is the refereed E₄₈₉₆ family (PART2 §5) and, more generally, every two-support
family: K_D/L ≈ 0.8/ν² → 0. Nothing weaker survives on six-square configurations:
- The only uniform lower bound is the class term K_D ≥ ½ log n, valid on boards where the contents are squares. THEOREM
  already uses it through f(n).
- Three-support relations cannot occur with only two square lines (§4.2b), so "K_D ≥ cL for three-support relations"
  has no test class short of a board, where it is equivalent to the target.
- K_S stays large on these families (0.67–0.995 L). That matches the refereed K_S > 0.23L, and provides no cap.

**Experiment 2.** No counterexample to H2 is possible without a board. The obstruction to using it is §4.2(a)–(d): H2 restates the
conclusion, and each class on which it could be proved violates it:
- arbitrary doubles: κ ≥ 1 needed (counter-family);
- even multiples in rank-two lattices of doubles: exponent 1.08–1.44 for k ≤ 7, 0.995 at k = 9, lim inf ≥ 1;
- AP-structured pairs with one quadratic mark: κ_A ≥ 1.60 for every ν ≥ 3 (0.9957 at worst for ν = 2), and unbounded when n is fixed.

What survives is only the conditional Vojta route (Corollary C′), which is no closer to unconditional. A proof would need an
inequality that sees all three marks rational together with the progression of their abscissae, that is, the board itself.

## 7. Not checked

- Morgenstern's parametric seven-square families and the 14 PART4 line families without two full rows. Seven or eight
  squares still leave the third mark quadratic, so §4.2(b) applies, but I did not compute their K_D.
- Configurations with two full S-lines were not run separately; they are symmetric under S ↔ D.
- The Campedelli twist families (cells in twisted classes, not squares).
- The full ideal-theoretic g over K only on 6 small members. For large members only the unit-prime lower bound (exact at
  those primes) was used. Heights of quadratic points were computed with the x-only formula of THEOREM §2; I checked it against
  Sage on rational points only.
- The rational-progression search is small: rank exactly 2 with proven bounds, n ≤ 2500, coefficients |a|,|b| ≤ 4.
- I did not check numerically that the degree-two data satisfy Vojta's inequality with its discriminant term.
- The asymptotic K_D/L ≲ 1/ν² for two-support relations is a sketch, not a refereed proof. The doubled counter-family at
  k ≥ 11 was not computed: the lim inf ≥ 1 there rests on PART2's bounds.
