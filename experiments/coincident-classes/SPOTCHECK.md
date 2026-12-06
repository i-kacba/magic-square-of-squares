# Second-reader spot check

A second AI agent recomputed the key evidence named in the README. It wrote its own scripts from the
definitions in REPORT §2 and did not reuse the report's code. Run `python3 spotcheck.py` (exact integers,
about 1 s) and `gp -q spotcheck.gp` (PARI/GP 2.17, for the two pairing values only).

**1. Aligned identity (X). CONFIRMED.**
- Method: Σ_p |A_p| = ¼ log(lcm(N₊,N₋)/gcd(N₊,N₋)), where N± are the denominators of X(P_i ± Q_i), so (X) is
  the integer identity lcm/gcd = (|T|/gcd(T, ∏_{k∈K_i}(m+kD)))² / 16^[2|T]. This covers all primes, 2 included.
- Test set: every aligned five-square configuration built from two primitive square progressions in one class
  (r < 80), giving 606 primitive configurations, all with nonzero mass.
- Result: 0 failures. A deliberately wrong content set fails on 66 of 456 configurations, so the check is not vacuous.
- The two quoted extremal cases also satisfy (X) exactly. (263700501149242921, …), i = −1 gives K^× = 9.5852;
  (33237625, 117600, 31795224), i = −1 gives K^×/L = 0.814, and there X(2P₋₁) = X(Q₋₁).

**2. Foreign primes. CONFIRMED.**
- (114689702425, 32414237856, 81962634600), (i,j) = (−1,1): Δ equals the stated factorisation.
  - The part of lcm/gcd on primes that divide no cell, D, S or S∓D is exactly (151·239·281·421)², each prime
    with pole orders (0,2), all of one sign. Its mass is 0.871 L, the whole finite mass.
  - 2⟨P,Q⟩ = −11.1155 and ⟨P,Q⟩/L = −0.436 (|cos| = 0.73).
- (108113927325625, 6315454500264, 97448249078400), (1,−1): the foreign part is carried by 23, 37, 43, 53, 59,
  131 and 211, with mixed signs. Its mass is 0.891 L, and ⟨P,Q⟩/L = 0.077.
- Control (425, 304, 104): the six non-aligned Δ_ij factor as stated. The cells and steps use only
  2, 3, 5, 7, 11, 13, 17, 19, 23, 107, so the foreign primes are 29, 31, 43, 53, 59, 67, 103, 281, 331.
  T = 25 and K^×₀ = log 5.

**Not checked.** The report's own data sets, the strata census, the held-out set, the Gram model and the
six-square search.
