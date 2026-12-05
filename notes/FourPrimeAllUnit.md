# Four all-unit prime rows

Let the middle entry of a primitive magic square of nine distinct positive squares be `e²`, with `e` the product of four distinct primes. Write `d = (x,y,x+y,x−y)` for the two corner and two edge displacements. The all-unit hypothesis is `gcd(|d_j|,e)=1` for every `j`.

Every such square determines exactly one of five switching classes. Three prime factors in the residue classes of the Gaussian generators $5+4i,8+3i,8+5i$ at the level of fourth powers modulo 257 exclude all five, for every fourth prime. In particular a center root $41\cdot73\cdot89\cdot s$ forces at least one exceptional displacement. [Original-board theorem](../lean/MagicSquareResearch/FourPrimeAllUnitFixed.lean)

## Five physical classes

The original grid supplies four Gaussian generators `a_i` of norm `p_i`. In an all-unit column the square of the Gaussian word is the product of four factors chosen from `a_i⁴` and its conjugate. Its imaginary part gives the signed physical displacement up to sign. A prime permutation moves the primes with their rows. Changing a prime generator to its conjugate reverses that entire row. Conjugating a word reverses its entire column. The allowable cell permutations swap the two corners or the two edges independently. [Physical square](../lean/MagicSquareResearch/FourPrimeAllUnitEdges.lean) · [Earlier extraction and rank](../lean/MagicSquareResearch/FourPrimeSquarefreeSquare.lean)

| Zero-based class | Corners | Edges | Absolute determinant |
| --- | --- | --- | ---: |
| 0 | `---- ---+` | `--+- -+--` | 8 |
| 1 | `---- ---+` | `--+- -+-+` | 8 |
| 2 | `---- --++` | `---+ -+--` | 8 |
| 3 | `---- --++` | `---+ -+-+` | 8 |
| 4 | `---- --++` | `-+-+ -++-` | 16 |

Normalizing the first cell and the first prime leaves nine bits. For each of their 512 values, Lean checks either a singular determinant modulo three or a representative and a pair of legal permutations. The reverse check shows that every relabeling of a representative returns its own class, and each representative has full rank. Boolean row and column reversals cancel in the normalized key. The rank condition modulo three is equivalent to membership in exactly one of the classes. The previously proved rank theorem applies it to every physical all-unit matrix. The Python program supplies hints and the kernel checks them. [Lookup certificate](../lean/MagicSquareResearch/FourPrimeAllUnitCatalogue.lean) · [Completeness and disjointness](../lean/MagicSquareResearch/FourPrimeAllUnitOrbit.lean) · [Axioms](../evidence/logs/FourPrimeAllUnitOrbit.log)

## Recovering the four block phases

Use `g_i = (a_i / conjugate(a_i))² = a_i⁴/p_i²` and the unsigned word phase `z_j = word_j/conjugate(word_j)`. With cell-by-prime sign matrix `A`, one has `z_j = ∏ g_i^(A_ji)`. Applying the adjugate isolates `g_i^det(A)`. In fact `B = 4A⁻¹` has integral entries in all five classes. Lean transports a single such matrix under all allowed switches and proves `∏ z_j^(B_ij) = g_i⁴` simultaneously for all primes. The signs in this identity belong to the actual words. The imaginary parts of the words still have to match the board in magnitude. [Recovery and axiom log](../lean/MagicSquareResearch/FourPrimeAllUnitRecovery.lean) · [Kernel output](../evidence/logs/FourPrimeAllUnitRecovery.log)

Every class admits the exact projections `(1/10,3/10,4/10,−2/10)` over the real unit circle, even requiring a fourth root for each block. Indeed the four angles `arcsin(d_j)` have the prescribed sines. The right inverse `4A⁻¹` and division of angles by four lift them through the monomial map. The additional fourth roots exist on the circle. This refutes an exclusion from the layout and torus divisibility over the real circle alone. Requiring integral Gaussian generators of distinct prime norms is an additional arithmetic restriction. [Formal control](../lean/MagicSquareResearch/FourPrimeAllUnitRecovery.lean)

## Dyadic restrictions on primes and edge signs

For any Gaussian integer of odd norm `N`, the imaginary part of its fourth power is 0 modulo 16 if `N≡1 (mod 8)`, and 8 modulo 16 if `N≡5 (mod 8)`. Conjugation and negation preserve each of these residues. The four physical fourth powers all come from Gaussian integers of norm `e`. Since the third projection is the sum of the first two, all four displacements are divisible by 16 and `e≡1 (mod 8)`.

In the two edge columns let `L` be the product of the factors with equal signs and `R` the product of those with different signs, using their orientations in the first edge. The two fourth powers are `(LR)⁴` and `(L conjugate(R))⁴`. The difference of their imaginary parts is `2 Re(L⁴) Im(R⁴)`. It is divisible by 32 because the two physical edges add or subtract to twice a corner. Since `Re(L⁴)` is odd, `N(R)≡1 (mod 8)`. The identity `N(L)N(R)=e` gives the same congruence for the complementary group. In particular **classes 1 and 3 are impossible when all four primes are 5 modulo 8**. Their edge columns differ on an odd number of rows, including after any allowed switch. [Fourth powers](../lean/MagicSquareResearch/FourPrimeAllUnitDyadic.lean) · [Physical partition](../lean/MagicSquareResearch/FourPrimeAllUnitEdges.lean) · [Axioms](../evidence/logs/FourPrimeAllUnitEdges.log)

## Removing a prime from the two layout equations

Orient each complete column so its fourth prime contributes the same `P=a₃⁴`. The residual words are products of three signed fourth powers, with eight conjugation choices. For distinct cells we obtain four distinct choices and a projection sign for each. Write the signed residuals as `F₀,…,F₃`. Both equations then use exactly the same corner signs. The two Gaussian integers

```
S = F₂ − F₀ − F₁
T = F₃ − F₀ + F₁
```

have `Im(PS)=Im(PT)=0`. Thus their determinant `Re(S)Im(T)−Im(S)Re(T)` vanishes. It involves only the other three prime factors. [Physical elimination](../lean/MagicSquareResearch/FourPrimeAllUnitElimination.lean) · [Axioms](../evidence/logs/FourPrimeAllUnitElimination.log)

The two three-term differences and their sum and difference are all nonzero. The first pair has odd coordinate sum. Vanishing of either weighted difference would make one point the midpoint of two points of the same norm, forcing equal absolute edge displacements. All four differences lie on the direction `conjugate(a₃)⁴`. Dividing each Gaussian vector by the gcd of its coordinates gives a vector of norm `p₃⁴` in all four cases. For three specified blocks this gives a finite list of possible fourth primes with no search over their size. [Primitive quotient theorem](../lean/MagicSquareResearch/FourPrimeAllUnitQuotients.lean) · [Axioms](../evidence/logs/FourPrimeAllUnitQuotients.log)

For the three Gaussian generators $5+4i,8+3i,8+5i$, the determinant is nonzero **modulo 257** for every injective choice of four residual words and every shared assignment of the four projection signs. The kernel checks all `8·7·6·5·16 = 26,880` signed choices. This excludes every fourth prime whenever three prime norms have Gaussian generators whose fourth powers have those same coordinate residues modulo 257. Any other generator of a given prime norm differs by a unit and possibly by conjugation. The fourth power absorbs the unit, and conjugation swaps the two signs on that prime's row.

In particular the three norms **41, 73 and 89** force an exception for every fourth prime `s` different from them. Every primitive square with center entry `(41·73·89·s)²` would have a displacement sharing a prime with the center root. The fourth prime is unrestricted in size. A second triple of prime norms is 269377, 267353 and 664177, with generators $519+4i$, $8+517i$ and $-249+776i$. [Fixed triple and original-board corollary](../lean/MagicSquareResearch/FourPrimeAllUnitFixed.lean) · [Axioms](../evidence/logs/FourPrimeAllUnitFixed.log)

For arbitrary prime norms the simultaneous vanishing and primitive-norm requirements remain unresolved in each of the five classes.

The checks used Lean 4.33.1 on the verification machine. From the workshop, run `lake build +MagicSquareResearch.MODULE` in the order Catalogue, Orbit, Dyadic, Edges, Recovery, Elimination, Quotients, Fixed, with module prefix `FourPrimeAllUnit`. The digest manifest includes the sources, kernel logs and compiled modules. [Toolchain and repository pins](../evidence/logs/ThreePrimeResidualAuditVersion.log) · [SHA-256 manifest](../evidence/logs/FourPrimeAllUnit.sha256)
