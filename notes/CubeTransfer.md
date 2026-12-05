# Transfer from the semi-magic cube workshop

2 December 2026. A full grid supplies arithmetic progressions on two congruent-number curves. Heard's rational rank-one exclusion applies to both triples. The geometric finiteness argument and the finite multiplier computation below also apply in the comparison settings indicated.

- **(A) Rank on each axis.** Heard's Theorem 1.1 excludes rank at most one for every full grid. Habegger's earlier finiteness argument is retained below for comparison. [Heard, pp. 2–5](https://github.com/rheard/magic-squares-rank-one/blob/main/paper/rank1-exclusion.pdf)
- **(B) One fixed class.** For each squarefree `d`, only finitely many primitive full squares have `[b]=d` or `[a]=d`. Faltings is a written input. Global finiteness is therefore equivalent to one finite menu of squarefree classes that contains `[a]` or `[b]` for every primitive full square. [CongruentDescent](CongruentDescent.md) needs all four classes fixed simultaneously.
- **(C) Small multipliers excluded at every height.** No admissible rank-one configuration exists with multipliers at most 20, over every twist and every torsion translate. The magic-square conditions are not even needed for this. This is a PARI computation with a planted-root control and has no kernel certificate.

For the squarefree part $n$ of the absolute parallel step, set $b_n=4n(6/\gcd(6,n))^2$, $T_n=(b_n+1)^2+b_n^2$ and $K_n=\sqrt{T_n}$. Each nontorsion rational point has canonical height at least $L=\log(T_n)/16$. Indeed the first reduced denominator is at least $b_n$ and the second reduced numerator is at least $T_n^2$. The point $(12,36)$ on $E_6$ attains this numerator bound. On either axis, $2e^2\le K_n^7$ forces the three points to be independent. It suffices that every line's largest square after division by its root gcd squared is at most $K_n^7$. [Manuscript, §3](../paper/Manuscript.pdf) · [Height floor on rational points](../lean/MagicSquareResearch/AxisRankHeightPoint.lean) · [First denominator](../lean/MagicSquareResearch/AxisRankHeightFloor.lean) · [Duplication estimates](../lean/MagicSquareResearch/AxisRankDuplicationIteration.lean) · [Secant](../lean/MagicSquareResearch/AxisSecant.lean) · [3-adic proof and original source](AxisRankProgression.md)

For a first double with smallest possible denominator $b=b_n$, the numerator $q^2$ satisfies $q^2+b=r^2$. Two independent doubles with that denominator have distinct positive odd $q_i$ and $r_i$. Their even differences $u=q_2-q_1$, $v=r_2-r_1$ satisfy $2v^2-u^2\ge4$, forcing $q_2^2-b\ge(32b^2)^{1/3}$. Thus the second squared minimum is at least $\frac1{16}\log((b+(32b^2)^{1/3})^2+b^2)$. The improved covolume gives the cutoff $F^6\max(F,H)$ defined in the README. A separate estimate for the largest prime divisor of $n$ improves the first minimum used in $F$. [Second-minimum corollary, §3](../paper/Manuscript.pdf) · [Lean gap certificate](../lean/MagicSquareResearch/AxisRankSecondMinimum.lean) · [Kernel log](../evidence/AxisRankSecondMinimumLean.log)

The physical points admit no relation with coefficient magnitudes $(1,2,3)$ at any height. In a relation, a line of magnitude one has root gcd one. If its magnitude is three, every prime of its root gcd is $\pm1\bmod12$, by reduction to a point of order three. The two line ordinates therefore have the same character modulo 12. Their coefficients agree in sign after orientation at three and remain of the same sign at two, contradicting divisibility of the dyadic sum by four. Below $7L$, parity makes the half-classes primitive in their generated lattice. The determinant and shortest-vector bounds exclude pair indices six, seven and eight. At index five they exclude the companion magnitudes $(1,4)$ and $(2,3)$. [Proof and local congruences](../paper/Manuscript.pdf)

The modulus-12 proof has a [Lean certificate for the polynomial identity and the final sign implication](../lean/MagicSquareResearch/AxisRankResidualCharacter.lean), with the local congruences and character values as hypotheses. [Axiom audit](../evidence/AxisRankResidualCharacterLean.log)

The relations of magnitudes $(1,2,5)$ and $(3,4,5)$ are impossible at any height. Their nonzero signed sums exclude $19\mid S$, so $19\mid D$. The cusp at 19 puts coefficient one in the middle for $(1,2,5)$, contradicting the coefficient sum modulo 9. For $(3,4,5)$ the two remaining middle positions fail at 43, both on the cusp and in the order-11 group of doubles. [Proof and tables](../paper/Manuscript.pdf) · [Lean finite checks](../lean/MagicSquareResearch/AxisRankFortyThree.lean) · [Axiom audit](../evidence/AxisRankFortyThreeLean.log)

Modulo 19 the four normalized offsets belong to $\{0,\pm3,\pm4\}$, forcing one step to vanish. The doubles on that axis can be oriented to have common reduction of order 5 at good reduction or 19 on the smooth cusp. A primitive rank-two relation then has even coefficient sum divisible by that order. At sum zero its endpoint coefficients agree modulo 19. Below $7L$ the coefficient bound and the determinant estimate exclude every remaining possibility. The hexagonal lattice attains the squared norms $1,7,7$, including the two residue maps used at good reduction. [Manuscript, Theorem on the axis at 19](../paper/Manuscript.pdf) · [Board reduction](../lean/MagicSquareResearch/AxisRankBoardNineteen.lean) · [Group orders](../lean/MagicSquareResearch/AxisRankSupersingular.lean) · [Physical secants](../lean/MagicSquareResearch/AxisRankPhysicalSecant.lean) · [First-digit implication](../lean/MagicSquareResearch/AxisRankSupersingularTransverse.lean)

In rank three, $\rho=\log(2e^2)/\log K_n\le4/3$ makes the three halves a basis modulo torsion by independent randomized rounding. The normalized logarithmic height of the positive duplication orbit is enclosed after $j\ge1$ steps in an interval of width less than $4^{-j}\log 2$. For $r=7$ on either axis, all three half-points have height $<rL$ exactly when some iterate on all three lines has $(A_{i,j}+B_{i,j})^2\le T_n^{r4^j}$. This gives a test using only integer duplication including when the center-size condition fails. [Written proofs](../paper/Manuscript.pdf) · [Limit and error](../lean/MagicSquareResearch/AxisRankHeightLimit.lean)

For an odd prime dividing both steps, put $q=p^{v_p(S)}$. The three points are independent for $\rho\le\min(2q/3,q^2/16)$. The oriented coefficient sum is divisible by $2q$, including when $v_p(S)>2v_p(D)$. At sum zero the endpoint difference is divisible by $q$. The triangle argument gives the exponent $38/3$ for a common 19. At two the corresponding divisibilities are $2^{s-1}\mid C$ and, at sum zero, $2^{s-2}\mid\Delta$. [Full depth](AxisRankPhysicalSecantFullDepth.md) · [Dyadic coefficient difference](../lean/MagicSquareResearch/AxisRankPhysicalSecantDyadicDifference.lean) · [Axiom audit](../evidence/AxisRankPhysicalSecantDyadicDifferenceLean.log) · [Triangle criterion](../lean/MagicSquareResearch/AxisRankLatticeTriangle.lean) · [Manuscript](../paper/Manuscript.pdf)

Put $S_D=\prod_{p\mid D}p^{v_p(S)}$. A rank-two axis requires $S_D<\max(9\rho^4/4,128\rho^2/(3\sqrt3))<2e+1\le|S|$. Thus a transverse step supported on primes of the parallel step forces an independent axis triple at every height. If both axes have rank two, write $|D|=nk^2$ with $n$ squarefree and let $u$ be the largest divisor of $k$ coprime to the other step $S$. For $c=6/\gcd(6,n)$ the center root satisfies $e<2^{8/5}(u/c)^{14/5}$ for either choice of parallel step. The estimate uses the support theorem on the opposite axis and the offset lower bound $D^2>2e^3$ on this axis. In particular each step has a squared prime factor absent from the other. The four local sign choices account for every shared prime, including two. [Lattice bounds](../lean/MagicSquareResearch/AxisRankLatticeSupport.lean) · [Support theorem and its proof](../paper/Manuscript.pdf)

The same four orientations give a single test covering every prime of the transverse step. Put $B(Q)=\sqrt{\operatorname{den}(x(Q))}$ on the physical curve. The least even $j$ for which $|S|\mid B(2P_0)B(jP_0)$ must be below $\max(9\rho^4/8,64\rho^2/(3\sqrt3))$ in rank two. It is the lcm of 2 and the local orders of $P_0$ modulo the formal subgroup at depths $v_p(S)-v_p(B(2P_0))>0$. The proof covers good primes at the two-torsion branches and common primes on the nonminimal equation. A zero coefficient sum in any signed orientation also requires a spread of at least $2L$ among the three half-point heights. [Written proof, §3](../paper/Manuscript.pdf)

If the three line contents on an axis have the same $\chi_{12}$, the orientations at two and three coincide. With $q=2^{v_2(S)-2}3^{v_3(S)}$, independence follows for $\rho\le\min(2q/3,q^2/16)$. With all eight progressions primitive, $1680\mid D,S$ and the coefficient restrictions at 2, 3, 5 and 7 give independence for $\rho\le\max(16,2q/3)$ on either axis. [Progression character and triangle argument](../paper/Manuscript.pdf)

Suppose $19\mid S$ and $19\nmid D$. Any of $9\mid S$, $32\mid S$ and $43\mid S$ gives exponent eight. Equal characters of the three line contents also suffice if $43\nmid D$. Rank two below $8L$ requires $|S|\mid 7B(2P_0)B(120P_0)$. For magnitudes $1,3,8$, only middle magnitude three survives, with $43\mid D$ at every height. [Detailed proof](AxisRankLatticeEight.md) · [Manuscript](../paper/Manuscript.pdf)

For $p^s\parallel S$ of odd good reduction set $\beta=v_p(y_0)$. If $s>2\beta$, let $h$ be the order of $P_0$ modulo the formal subgroup at depth $s-\beta$. Independence follows for $\rho\le\min(\operatorname{lcm}(2,h)/3,p^{2(s-2\beta)}/16)$. In particular any prime $p\equiv3\bmod8$, $p\ge11$, dividing $S$ gives exponent $2\ell/3$, where $\ell$ is the least prime factor of $(p+1)/4$. The same exponent holds when $p\mid D$. For each fixed upper bound on $\rho$, an explicit arithmetic progression supplies forbidden prime divisors. The positive integers avoiding them have natural density zero. There is no assumption on the distribution of board entries. [Prime divisors of the transverse step, §3](../paper/Manuscript.pdf)

At good reduction with $19\mid S$, set $h=v_{19}(B(5P_0))$ on the physical curve and $s=v_{19}(S)$. The common point has order $5\cdot19^{\max(0,s-h)}$ modulo $19^s$. The same triangle argument forces independence for $\rho\le\max(7,(10/3)19^{\max(0,s-h)})$. Two duplications give $h=1$ unless $(D/m)^2\equiv294$ or $339\bmod361$. Thus $361\mid S$ and avoidance of these two residues suffice for exponent $190/3$, using only board entries. [Manuscript, corollary on good reduction at 19](../paper/Manuscript.pdf)

The quartic-field control has $m=425,\ D=104,\ S=304$. Even though $19\mid S$, its central ordinate on $E_D$ is $\pm115\sqrt{5457}$, so the rational-point height theorem has a missing hypothesis there. The eight magic sums and nine radical identities are recorded with the ground-field control in the manuscript. Separately, for $u=a/m,v=b/m$ the six marked abscissae $0,u,v,-v,u-v,u+v$ on $F_u:Y^2=(X^2-1)(X-1-u)$ follow by factoring the right side into three normalized cells. [Lean checks all four lists and distinctness.](../lean/MagicSquareResearch/ForcedCubicPoints.lean) The side analysis of simultaneous dependence leaves both the rank-six case and the exceptional curves of genus at most one to control. [Manuscript](../paper/Manuscript.pdf)

### A genus-two curve from the two axes

The mixed differences of the two triples $-a,0,a$ and $m-b,m,m+b$ are the nine cells. The double cover branched at all six points has Jacobian $A$ over $\mathbb Q$. Apply Zarhin's formula for halves of the rational Weierstrass classes after sending the branch point 0 to infinity. On a full board the field of all points killed by four is $\mathbb Q(\zeta_8,\sqrt a,\sqrt b)$, of degree at most 16. On Bremner's seven-square control it has degree 64. The general formula detects cells outside the square-class group generated by $-1,2,a,b$; it leaves open the case in which every cell is square. Yelton’s specialization theorem places fourth roots of the five quintic derivatives in the level-eight field. One derivative is twice a positive rational square. Its fourth root generates a nonnormal real quartic whose splitting field is dihedral of degree eight. The explicitly identified subextension over the level-four field has degree between two and sixteen. [Yelton, Corollary 1.2(a)](https://arxiv.org/abs/1802.10504) [Calculation and generators, §1](../paper/Manuscript.pdf) · [Zarhin, §2.1](https://arxiv.org/abs/1807.07008)

### Cuboid twists and the number-field control

The seven forms of the cuboid have classes $(1,d,-2,1,2,-2,2)$ on the four charts $d=[\pm a],[\pm b]$. Over $\mathbb Q(i,\sqrt2,\sqrt d)$ the resulting twists become the ordinary cuboid surface; a Galois element reversing $\sqrt2$ proves that the twist is nontrivial over $\mathbb Q(i)$. Stoll–Testa's Theorem 3.6 computes the algebraic Brauer group for the ordinary model. Their Theorem 7.2 classifies integral curves in low-dimensional spans. The Freitag–Salvati Manni modular description therefore supplies a geometric model and a descent problem. The displayed nine-line arrangement becomes $B_3$ by $(m,a,b)\mapsto(m+a,m-a,b)$. Its labeled ball orbifold is commensurable with the Gaussian Picard modular group, with three cusps before the signed-permutation quotient and one after it. [Cuboid identities](../lean/MagicSquareResearch/AxisSquareClasses.lean) · [Stoll–Testa](https://arxiv.org/abs/1009.0388) · [Freitag–Salvati Manni](https://arxiv.org/abs/1303.6495) · [Deligne–Mostow](https://www.numdam.org/item/PMIHES_1986__63__5_0/)

Reduction of the 13 primitive ternary coefficient vectors modulo 3 gives all projective lines over $\mathbb F_3$. Incidence over $\mathbb Q$ must be computed in characteristic zero. In particular a flat specialization of nine distinct labeled lines preserves each concurrent labeled triple, by the determinant identity. Losing four such triples cannot identify the entry configuration as a specialization of the dual Hesse arrangement with distinct limit lines.

Over $\mathbb Q_3(\sqrt3)$ the orthogonal root-matrix equations contradict the valuation of the diagonal condition. Over a larger explicit real number field the same block formula gives nine distinct positive squares. For the unrestricted positive roots the mixed difference has absolute value strictly below $(2\sqrt6+\sqrt2-6)e$, the sharp real constant. If all nine are congruent modulo $G$ put $c=2\sqrt6+\sqrt2-6$. The exact dyadic valuation gives $G^4<ce$ when $G\not\equiv2\bmod4$ and $G^4<8ce$ otherwise. Independently, at each prime dividing both steps the signed mixed difference has exact valuation $2v_p(a)+2v_p(b)+v_p(15/16)$. The sign choices here are made separately at each prime. [Orthogonal control](OrthogonalMagic3.md) · [Mixed difference and prime-by-prime height bound](../paper/Manuscript.pdf)

### Upper bounds and what the Gram data determine

The pure Selmer dimension is odd when $n\equiv5,6,7\bmod8$. For $pq$ and $2pq$ in these residues, a board therefore needs pure Selmer dimension at least three even when the marked points only have rank two. The same conditions below on $p,q$ exclude any board when they fail. Kane's parity lemma applies with modulus 8 separately to odd twists of $E_1$ and $E_2$. [Kane, Lemma 1](https://msp.org/ant/2013/7-5/ant-v7-n5-p09-s.pdf#page=3)

For a step with two distinct odd prime factors $p,q$, a marked triple of rank three requires one prime $p\equiv1\bmod8$, $(q/p)=1$, and $q\equiv1,5,7\bmod8$ for $n=pq$ or $q\equiv1,3,7\bmod8$ for $n=2pq$. Indeed, a Monsky matrix of rank at most one forces every mutual Legendre symbol to be positive, after which the matrix splits into two-dimensional blocks. Outside these classes rank two is automatic on every board, so the count with center root at most $E$ is $O(E^{1/7}/(\log(2E))^2)$. [Matrix criteria and count, §§3 and 8](../paper/Manuscript.pdf)

For a step class $n=2p$, rank two forces $p\equiv1\bmod16$ by the Cassels pairing, and Qin gives $h(-p)\equiv h(-2p)\bmod16$. For $n=pq$ with $p\equiv1,\ q\equiv3\bmod8$, the Monsky matrix has nullity two if $(q/p)=1$ and zero otherwise. The axis lower bound forces the former and rank exactly two. Qin also gives $h(-pq)\equiv h(-p)\bmod8$. In these formulas $h(-d)$ is the ordinary class number of $\mathbb Q(\sqrt{-d})$. The prime-divisor height bound in §3 therefore applies to every such step. The separate explicit upper bound in §2 from the prime support of the nine cell roots applies at every axis rank. [Manuscript](../paper/Manuscript.pdf) · [Zhang, Theorem 5.3 and Lemma 5.4](https://doi.org/10.4064/aa220709-15-7) · [Qin](https://doi.org/10.1007/s00208-021-02263-x)

- For odd squarefree $n$ with $k$ prime factors the pure 2-Selmer dimension is the nullity of Monsky's explicit $2k$-square matrix. In the range of the second-minimum corollary a board requires nullity at least three. Thus a board with odd prime step class $n=p$ requires $e>2^{-15/2}(p^2+1)^7$. When $n\equiv1,3\bmod8$, Monsky's matrix has even rank, so the necessary nullity rises to four. A uniform bound from the board's factorization remains open. [Monsky's appendix](https://doi.org/10.1007/BF01231536) · [Matrix and parity, §2.1](https://arxiv.org/pdf/1511.03810)
- The rational 2-isogeny gives $(-1)^{r_2}=w(E_n)$ for the 2-Selmer corank. Finiteness of the 2-primary part of the Tate–Shafarevich group gives $r_2=\operatorname{rank}E_n(\mathbb Q)$. For root number $+1$ the rank-three lower bound would then strengthen to four. This supplies a conditional lower bound. [Dokchitser–Dokchitser, Theorem 1.8](https://arxiv.org/pdf/0906.1815#page=3)
- If the two steps have the same square class, their triples belong to one twist. Six minimal directions are compatible with two independent triples in rank three. In the lattice $A_3=\{x\in\mathbb Z^4:\sum x_i=0\}$, take $e_i-e_j$ on the edges of the two paths $1,2,3,4$ and $3,1,4,2$. Each path is a basis and together they use all six unoriented minimal directions. An obstruction for a board would have to use more than the count.
- On the primitive integral model the product of the square roots of the denominators of $x(P_i+P_j)$ and $x(P_i-P_j)$ is exactly $|x_i-x_j|$. A prime can occur in both factors, including $2$ in $41496=78\cdot532$. The full denominator and good-prime sign assertions and the separate numerator and archimedean contributions are distinguished in the proof. [Denominator identity, §3](../paper/Manuscript.pdf)
- Four explicit twists over $\mathbb C(t)$ attain all eight numerical minima, with axis ranks four and both half-point Gram matrices $2I_3$. The full coordinate identities fail. This tests the proposed numerical lattice argument while retaining the two axes and both diagonal steps. [Twists, normalization and quotient maps](AxisFunctionField.md)

## Cube sources read

Semi-magic cubes workshop, modification times on 1 December 2026 unless noted.

| Source | What it contributes here |
| --- | --- |
| `README.md` (14:15), “Global finiteness target” | Index of the cube height criteria. They share one missing input: a uniform upper bound for gap or determinant quantities. |
| `WholeSquareLiterature.md` (08:50), “Two discriminating tests” | Truncated Vojta heights and fixed-sum trades. |
| `magic_literature_transfer.md` (30 November, 14:56), §§1, 3, 4 | One magic transversal forces three-cell progressions, which are impossible for cubes. Semi-magic squares over `Q(ω)` serve as a no-go control. |
| `WholeSquareTrades.lean` (08:59), `semiMagic_iff_trade`, `equal_of_two_common` | Trade equivalence. It uses only injectivity of the weight, so it holds for `n ↦ n²`. |
| `WholeSquareTwistCoupling.md` (14:13), “A criterion for the absolute gap cap”, “Testing an absolute height theorem on the actual nine cells” | `absolute_gap_iff_raw_menu`, and the Habegger lift with its negative result for cubes. |
| `WholeSquareCubicCarrier.md` (14:13) | 31-adic non-collection by fixed cubic polynomials. |
| `WholeSquareSecantClosure.md` (13:57), `WholeSquareCoupledSecants.md` (13:28) | Height caps from bounded normalized secants. Controls show that the step identities alone leave them unbounded. |
| `WholeSquareBiaxialDescent.md` (13:17) | `Z¹²<DQ⁴` on six cube-free models. Doubling cannot glue a rectangle. |
| `WitnessCommonSumJoin.md` (14:07) | Cube-class signatures at primes `≡1 mod 3`, and rematching at a fixed sum. |

The already-known square material was not rederived. This includes the Euclidean and rational corner tests, both twists ([TwistPair](TwistPair.md)), the global quartet and three-block exclusion ([GlobalQuartet](GlobalQuartet.md)), Bremner's lift ([WitnessElliptic](WitnessElliptic.md)), four-class Mordell–Lang ([CongruentDescent](CongruentDescent.md)) and the torus Habegger argument ([SupportTorusRank](SupportTorusRank.md)).

## Why the cube lift fails and the square lift works

In `WholeSquareTwistCoupling.md` the cube grid becomes a fourfold in `E⁶`, where `E:Y³−X³=1`. Freezing the twist ratio and two rows leaves a curve through every grid, so every grid lies on an anomalous curve when `s≤4`. When `s≥5`, the marked point generates a subgroup of dimension at least two. The rows of a semi-magic grid are mutually unconstrained.

Bremner's lift gives the square analogue. `board_seven_sums` shows that three progressions of squares with one common difference `c` and arbitrary middles `L,M,H` give seven equal lines, namely the rows, the columns and one diagonal. `board_last_diagonal_iff` shows that **the second diagonal is exactly `L+H=2M`** ([WitnessElliptic](../lean/MagicSquareResearch/WitnessElliptic.lean)). In the normal form `m+ia+jb`, the three grid rows are progressions of difference `b` with middles `m−a, m, m+a`. The columns are progressions of difference `a` with middles `m−b, m, m+b`.

Put `E: Y²=X³−X`. The map `(x,y)↦(x/b, y/b^{3/2})` sends `E_b: y²=x³−b²x` isomorphically onto `E` over `ℚ(√d)`, where `d` is the squarefree part of `b`. The row points become `P_i∈E(ℚ(√d))`. They have rational abscissae `X_i=(m+(i−1)a)/b`. All twists land on the **same** surface

```text
S = closure of { X(P₀) + X(P₂) = 2 X(P₁) } ⊂ E³,
```

which is defined over `ℚ`. Fixing two rows fixes `X₂=2X₁−X₀`, so the third point is determined up to sign. Unlike the cube lift, the fibre over two fixed rows contains no one-dimensional family. Ordinary curves on `S` do pass through every point. The argument below excludes only positive-dimensional cosets, which are what Habegger's theorem removes.

`official_implies_common_model` checks in the kernel that a full square gives this datum for its rows on the twist `b` and for its columns on the twist `a`. The datum includes the split two-descent squares `dX`, `d(X±1)`, the progression, `X₁=m/b≠0` and `X₀≠X₁≠X₂`. [Lean](../lean/MagicSquareResearch/CubeTransfer.lean)

**How the hypotheses enter.**

- *First diagonal:* one common difference, so one curve.
- *Second diagonal:* the equation of `S`. Without it the locus is all of `E³`, where every point is anomalous.
- *Positivity of the centre:* `X₁≠0`. This excludes the CM cosets below, which are exactly the centre-zero configurations.
- *Distinctness:* `a≠0` gives `X₀≠X₁`, which excludes the collision cosets. `b≠0` makes the twist and the normalization defined. The other collisions `a=±b`, `±2b`, `2a=±b` play no role in the geometry. For squares they are excluded anyway by `distinct_iff` ([GridCollisions](../lean/MagicSquareResearch/GridCollisions.lean)).

## Classification of cosets on S

`E(ℂ)=ℂ/Λ` with `Λ=ωℤ[i]`, `X=℘`, `[i](X,Y)=(−X,iY)` and `End(E)=ℤ[i]`.

**`S` is geometrically irreducible.** Project to `(P₀,P₂)`. The fibre is `±P₁` with `X(P₁)=(X₀+X₂)/2`. On a generic slice with `P₂` fixed, the radicand `g=f((X₀+X₂)/2)`, where `f(t)=t³−t`, is a cubic in `X₀` with roots `−X₂` and `−X₂±2`. These are distinct from `0,±1`, so neither `g` nor `g·f(X₀)` is a square in `ℚ̄(X₀)`. The boundary follows from the homogeneous relation `X₀Z₁Z₂+X₂Z₀Z₁=2X₁Z₀Z₂` on `(P¹)³`: if one abscissa is infinite, so is another. The closure in `E³` therefore adds exactly the three curves `{O}×{O}×E`, `{O}×E×{O}` and `E×{O}×{O}`. The middle curve is reached with `P₁` fixed: take `X₀=s`, `X₂=2X(P₁)−s` and let `s→∞`. After a choice of ordinates both outer points tend to `O`.

**Every positive-dimensional coset in `S` is one of:**

1. *Boundary:* `{O}×{O}×E`, `{O}×E×{O}` or `E×{O}×{O}`. On each, at least two of the points are `O`.
2. *CM:* `{(αs+p, T₀, [±i](αs+p))}` with `T₀=(0,0)`. These have `X₁=0` and `X₂=−X₀`.
3. *Collision:* `{(αs+p, ±(αs+p), ±(αs+p))}`. These have `X₀=X₁=X₂`.

*Proof.* A one-dimensional abelian subvariety is `{(αs,βs,γs)}` with `α,β,γ∈ℤ[i]`. Compose an isogeny `E→B` with the projections. Its translate by `(p,q,r)` is arbitrary, so torsion translates are included. A coefficient may be zero, which gives a constant projection. Coefficients of norm greater than one give curves of degree `N(κ)>1` in that coordinate.

If the coset meets the affine part, `x(αs+p)+x(γs+r)−2x(βs+q)` vanishes identically. Near a pole `u₀`, `℘(κ(u−u₀)+λ)=κ⁻²(u−u₀)⁻²+O((u−u₀)²)`. Hence the sum of the double-pole coefficients vanishes at every point. Clearing `α²β²γ²` gives exactly `pole_balance`. Unless `γ²=−α²`, the three pole sets coincide at every point. If `γ²=−α²`, the middle function has no pole, which is impossible for `β≠0`. Both cases rest on `gaussian_two_ratio`: neither `2` nor `−2` is a square in `ℚ(i)`.

The pole set `P_κ` is a coset of `ker[κ]`. Equal cosets have equal kernels, so `β=εα` and `γ=ε'α` with units, and the balance becomes `1+ε'²=2ε²` (`unit_balance`). Thus `ε²=ε'²=1`. Equal cosets then force `q=±p` and `r=±p`, which is family 3.

If `β=0`, the pole sets of the other two coordinates coincide and `γ=±iα`. The equality of the sets gives `r=[±i]p`, and the constant term forces `X(q)=0`, which is family 2 (`cm_coset`). If `β≠0` and one of `α,γ` vanishes, the balance would give `β²=2γ²` or `β²=2α²`, which is excluded.

A coset contained in the boundary is family 1. A two-dimensional coset would equal `S` and would contain one-dimensional cosets in infinitely many directions. Only the finitely many directions above occur. ∎

**Kernel scope of this section.** Lean checks `pole_balance`, `gaussian_two_ratio`, `unit_balance` and `cm_coset`. The uniformization, the pole-set and kernel argument, irreducibility and the boundary computation are written.

## Theorem A: rank at most one

Habegger, *Intersecting subvarieties of abelian varieties with algebraic subgroups of complementary dimension*, Invent. Math. 176 (2009) 405–447, preprint dated 10 July 2008, p. 2. Let `A` be an abelian variety and `X⊂A` an irreducible closed subvariety, both over `ℚ̄`, with a Néron–Tate height from a symmetric ample bundle. **Theorem 1:** for every integer `s` there is `ε>0` with bounded height on `X^{oa,[s]}(ℚ̄)∩C(A^{[s]},ε)`. Here `A^{[s]}` is the union of all algebraic subgroups of codimension at least `s`, not necessarily connected. `X^{oa,[s]}` removes every irreducible `Y⊂X` contained in a coset `H` with `dim Y ≥ max{1, s+dim H−dim A+1}`. [Preprint](http://user.math.uzh.ch/habegger/abvar.pdf) · [Journal](https://doi.org/10.1007/s00222-008-0170-6)

Take `A=E³`, `X=S` and `s=2`. The removed `Y` are curves equal to one-dimensional cosets, or `S` itself if it were a coset. So `S^{oa}` is `S` minus families 1–3. An admissible full square has three finite abscissae, `X₁≠0` and `X₀≠X₁`, so it lies in `S^{oa}`. Theorem 1 asks only that `X` be an irreducible closed subvariety over `ℚ̄`. `S` is a Zariski closure and geometrically irreducible. The three boundary curves are cosets and are removed together with the other anomalous curves, so nothing else changes.

The torsion of every congruent twist is its full 2-torsion. If the row points span rank at most one, then `P_i=k_iG+t_i` with `t_i∈E[2]`. The triple therefore lies in the algebraic subgroup `{(k_is)}+E[2]³`, which has dimension at most one and so codimension at least two. Theorem 1 with `ε=0` bounds `ĥ(P_i)`, hence the Weil height of the rational numbers `X_i=(m+(i−1)a)/b`. Northcott leaves finitely many ratios `(m:a:b)`. The centre `m=e²` is a square, so a rescaling preserving squarehood is by a square, and the primitive square is determined. The points have degree at most two over `ℚ`, but only rationality of `X_i` is used. Columns on `E_a` are symmetric.

**Not covered.** `Γ∩[i]Γ` is torsion, since `[i]` moves the twist `d` to `−d`. Hence the `ℤ[i]`-rank equals the `ℤ`-rank, and three points of rank two lie only in subgroups of codimension one. The truncated cone `C(A^{[2]},ε)` extends the bound to rank-two triples whose second component has relative height at most `ε`. No explicit `ε` is extracted here. Corollary 1 of the same paper gives finiteness for CM curves only on `(E^g)^{[1+s]}`. For `s=2` these are torsion points, so it adds nothing.

## Theorem B: one fixed class

Fix squarefree `d` and put `S_d=φ_d^{-1}(S)⊂E_d³` over `ℚ`. Faltings (*Diophantine approximation on abelian varieties*, Ann. Math. 133, 1991) writes `S_d(ℚ)` as a finite union of `x+B(ℚ)` with `x+B⊂S_d`. `φ_d` maps cosets to cosets, so by the classification every coset through an admissible rational point is a point. Hence only finitely many primitive full squares have `[b]=d`, and by transposition the same holds for `[a]`.

Conversely, finitely many primitive squares give a finite menu. Thus **global finiteness ⇔ a finite set `D` of squarefree classes containing `[a]` or `[b]` for every primitive full square.** This transfers `absolute_gap_iff_raw_menu`. The cube version needs two inequivalent classes on one axis, because a single class leaves its rows free. For squares the second diagonal removes that freedom. An effective version would need an effective Mordell–Lang argument on `S_d`.

For a quantitative bound, Caro and Garcia-Fritz classify the positive-dimensional cosets for the abscissa relation and bound the complement in a group of rank $r$ by $C^{1+r}$. On the image of $E_d(\mathbb Q)^3$ the rank is $3r_d$, where $r_d$ is the rank of the whole curve. The ratios $X_i+j$ determine a unique primitive board. Smith bounds every fixed exponential moment of $r_d$ over squarefree $d$ and the density of $r_d\ge2$. Cauchy–Schwarz gives $O(Y\exp(-c\sqrt{\log\log\log Y}))$ boards with at least one step class $d\le Y$, at any height. It follows that $o(E^{2/7})$ boards with center root at most $E$ have a rank-two axis. [Manuscript, §8](../paper/Manuscript.pdf) · [Caro–Garcia-Fritz, Theorems 1.2–1.3](https://arxiv.org/abs/2310.17592) · [Smith I](https://arxiv.org/abs/2207.05674) · [Smith II](https://arxiv.org/abs/2207.05143)

## Computation C: rank-one configurations over every twist

[CubeTransferRankOne.py](../evidence/CubeTransferRankOne.py) writes `P_i=k_iG+t_i`. Here `k_i` ranges over `0..K` with `gcd=1`, where `k_i=0` requires `t_i≠O`, and `t_i` ranges over `{O,(0,0),(±1,0)}`. `X(k_iG+t_i)` is a rational function of `u=X(G)`, built from PARI division polynomials and the three 2-torsion translations. For each choice the script finds every rational root of the numerator of `X₀+X₂−2X₁`. It discards `u∈{0,±1}`, poles and spurious roots, and records the twist `d` of `u³−u`.

Every twist class and every height is covered at once, because `u` is solved for. Self-checks compare the formulas with PARI's group law on `E_5` at `(−4,6)`. A planted-root control shifts each of 370 equations by its value at `u=−4/5` and requires `nfroots` to recover that root.

| K | primitive vectors | polynomials | planted controls | admissible solutions |
| --- | --- | --- | --- | --- |
| 6 | 139 | 7694 | 370 | 0 |
| 10 | 549 | 32014 | 370 | 0 |
| 16 | 2037 | 122638 | 370 | 0 |
| 20 | 3885 | 236302 | 370 | 0 |

The only records are the identities `k=(1,1,1)` with equal torsion. These lie in collision family 3. [K≤6 log](../evidence/logs/CubeTransferRankOne.K6.jsonl) · [K≤10](../evidence/logs/CubeTransferRankOne.K10.jsonl) · [K≤16](../evidence/logs/CubeTransferRankOne.K16.jsonl) · [K≤20 log, 212 s](../evidence/logs/CubeTransferRankOne.K20.jsonl) · [Diagnostics](../evidence/logs/CubeTransferRankOneDiag.log): at multipliers up to `(10,9,8)` the numerators have degree up to 244 and coefficients up to 56 digits, and every planted root is recovered.

The finite computation tests a wider surface without the full square conditions. For a full board, Heard's theorem covers all multipliers.

## Controls for cubic-only inferences

1. **“One magic transversal already excludes the square.”** For cubes, `magic_literature_transfer.md` §1 shows that one diagonal forces progressions of three cubes, and these are impossible. For squares, `e210_secant_control` (the Sallows square, common difference `16·210`) and `e210_double_secant_lift` (difference `159988²·210`) are kernel-checked squares with nine distinct positive square entries and seven equal lines. Both have class `210` ([WitnessEllipticLift](../lean/MagicSquareResearch/WitnessEllipticLift.lean)). The forced progressions such as `2²,58²,82²` exist. Because `E_210` has positive rank, `board_of_doubles` yields infinitely many seven-line squares in this one class. **B therefore needs the second diagonal.**
2. **“The Habegger lift fails for squares as it fails for cubes.”** The anomalous locus of `S` is exactly families 1–3. `official_implies_common_model` shows that every full square avoids all three. The cube failure comes from independent rows, which the square equation removes.
3. **“Fermat for exponent three supplies two inequivalent classes on one axis.”** On a magic square both gaps on an axis are equal (`b,b` and `a,a`), so the literal cube menu criterion is vacuous. It is replaced by the single-curve statement B.
4. **Positivity is a real input.** `cm_coset` shows that the CM coset lies on `S`. It is the centre-zero configuration, and only `m>0` removes it.

## Other cube ideas, ranked by an open square premise

1. *Done above:* `WholeSquareTwistCoupling` turns the four-class premise of [CongruentDescent](CongruentDescent.md) into a one-class menu (B), and the rank premise into A.
2. *Rank one on a physical axis is excluded.* Write $|D|=nk^2$ with $n$ squarefree. BST Theorem 1.1 permits torsion in a rank-one subgroup and excludes integral progressions of at least three strictly increasing abscissae, apart from the two-torsion triple and the listed progressions involving torsion at $n=6$. On a primitive board $8\mid D$ and each unscaled middle square is odd, so $k$ is even and all normalized abscissae have negative 2-adic valuation. Heard's Theorem 1.1 handles these rational abscissae. The axis points all lie in $2E_n(\mathbb Q)$. If they generated a cyclic subgroup, its generator would itself have square abscissa. The largest of the three distinct absolute indices has a primitive prime in its denominator by Voutier–Yabuta with Verzobio's correction. The other two abscissae are integral there. A negative valuation of an abscissa is at most $-2$, so even a coefficient of two cannot restore the progression. [BST, Theorem 1.1](https://www.math.uoc.gr/~tzanakis/Papers/BrSiTz.pdf#page=2) · [Voutier–Yabuta, Theorem 1.3](https://arxiv.org/pdf/1009.0872#page=3) · [Verzobio, Theorem 1.3](https://arxiv.org/pdf/2001.09634#page=2) · [Heard, Lemma 3.1](https://github.com/rheard/magic-squares-rank-one/blob/main/paper/rank1-exclusion.pdf)
3. *Class signatures* (`WitnessCommonSumJoin`, cubic characters at `p≡1 mod 3`). The square analogue uses Legendre signatures, which would certify membership in or exclusion from a finite menu `D` for B. It is useful only once a candidate menu exists.

The generic trade lemma (`semiMagic_iff_trade`) holds verbatim for `n↦n²`. It addresses no open square premise, because [Center](../lean/MagicSquareResearch/Center.lean) already fixes the centre and [WitnessOffsetEnumeration](../lean/MagicSquareResearch/WitnessOffsetEnumeration.lean) enumerates the offsets at a centre. `CubicCarrier`, `SecantClosure`, `CoupledSecants` and `BiaxialDescent` concern gap and determinant caps of the additive cube grid. No square premise in the README asks for them.

There is an effective height cutoff for bounded central denominators in the two-rank-two case. Write $q_i=k_i/\gcd(e,k_i)$ for the reduced denominator root of the central abscissa on each squarefree model and $\kappa=2^{33/14}/11^{1/4}$. Then $e<(q_1q_2/\kappa)^{28/13}$. The proof combines the seventh-power bound on both axes with $e^7<11(ab)^2$. With eight primitive progressions the product $q_1q_2$ must instead exceed $\sqrt{32}\,c_1c_2 e^{13/8}/(11^{1/4}2^{1/16})$, where $c_i=6/\gcd(6,n_i)$. The remaining case allows these denominators to grow with the center. [Step product](../lean/MagicSquareResearch/AxisStepProduct.lean) · [Axiom audit](../evidence/AxisStepProductLean.log) · [Constants and proof](../paper/Manuscript.pdf)

Applying the same seventh-power threshold to both axes bounds the residual two-rank-two case. In $E\le e<2E$ each squarefree step part is $\ll E^{2/7}$. At most $O_\epsilon(E^{9/14+\epsilon})$ primitive corner pairs meet these two restrictions before testing the other offsets. For completed boards the determinant argument in §8 gives $O(E^{3/8}(\log(2E))^{12})$ at all axis ranks. [Arithmetic derivation](RarityActualBounds.md) · [Manuscript](../paper/Manuscript.pdf)

## Next direction: both axes on one surface

Put the rows and the columns on one surface `T⊂E⁶` with parameters `r=m/b` and `t=a/b`. The row abscissae are `r−t, r, r+t` and the column abscissae are `(r−1)/t, r/t, (r+1)/t`. Suppose the row points span rank at most two, and so do the column points. Then each triple satisfies its own relation, and the six points lie in an algebraic subgroup of codimension at least two in `E⁶`. That is enough for Habegger's Theorem 1 with `s=dim T=2`, which would extend A to rank at most two on both axes. Its definition of `X^{oa,[s]}` makes two premises necessary:

1. `T` lies in no coset of codimension one;
2. every curve of `T` contained in a coset of codimension at least two is either excluded or avoided by full squares.

**Premise 1 holds.** The argument comes from the parent thread and is written; its finite steps are kernel-checked. Over `K=ℚ̄(r,t)` put `L_ij=r+it+j`.

- The six radicands of `y²=x³−x` are the row products `∏_j L_ij` and the column products `t⁻³∏_i L_ij`.
- Suppose a subproduct with exponents `u_i, v_j ∈ {0,1}` were a square. Its order along each of the nine distinct lines `L_ij=0` is `u_i+v_j`, which must be even, so all six bits agree. Its order along `t=0` is `−3Σv_j`, which is odd when all bits are 1. So only the empty product is a square (`divisor_parity`).
- The six classes are therefore independent. The cover of degree 64 is geometrically irreducible, and its Galois group contains the six single sign changes.
- Suppose a relation `Σα_kP_k=Q` with `α_k∈ℤ[i]` held on all of `T`. Changing only the sign of `Y_i` and subtracting gives `2α_iP_i=0` (`sign_change`). Each projection is nonconstant, so `α_i=0`. Hence `T` lies in no proper coset.

[Lean](../lean/MagicSquareResearch/CubeTransferTwoAxis.lean) · [Kernel log](../evidence/logs/CubeTransferTwoAxis.log)

**Premise 2 is open.** Fixing one row projection and one column projection determines $(r,t)$ uniquely away from the zero cells. If both triples have rank two, both squarefree parts must satisfy the strict inequalities in the first section. More precisely, a rank-two axis needs a progression whose largest square, after division by the square of the line's root gcd, exceeds $K_n^7$. Classifying the remaining curves and proving finiteness on this locus are open.

## What is proved where

| Claim | Status |
| --- | --- |
| Full square ⇒ admissible datum on one twist, for rows and for columns | Kernel: `official_implies_common_model` |
| Pointwise polar balance, `±2` not a square in `ℚ(i)`, unit balance, CM coset on `S` | Kernel: `pole_balance`, `gaussian_two_ratio`, `unit_balance`, `cm_coset` |
| Uniformization, pole sets as cosets, irreducibility of `S`, boundary, completeness of families 1–3 | Written argument (this note) |
| Rank one on a full axis is impossible | Heard, Theorem 1.1, via primitive divisors. The older Habegger argument gives finiteness. |
| Independence at the seventh-power threshold and exclusion of $(1,2,3)$, $(1,2,5)$ and $(3,4,5)$ at every height | Lean checks the duplication estimates, the lattice classification below $3L$, the signed secants and every position of the doubled point. Lean also checks the height limit, the board reduction at 19, the finite-field group order, and the implication from the first formal digits. [The strict lattice theorem and its equality example](../lean/MagicSquareResearch/AxisRankLatticeSeven.lean) are kernel-checked from the two congruences on relations. [Full-depth local coefficient sums](AxisRankPhysicalSecantFullDepth.md), the [odd zero-sum difference](../lean/MagicSquareResearch/AxisRankPhysicalSecantRelation.lean), the [triangle bound](../lean/MagicSquareResearch/AxisRankLatticeTriangle.lean) and [lattice product bounds](../lean/MagicSquareResearch/AxisRankLatticeSupport.lean) have Lean proofs. Lean also checks the [dyadic zero-sum difference](../lean/MagicSquareResearch/AxisRankPhysicalSecantDyadicDifference.lean) for an affine relation and its primitive-board specialization. The line-content and character proof, the seven-height lattice argument, the support theorem and the exponent-eight classification have written proofs. |
| B: finiteness at one class, and the menu equivalence | Written; uses Faltings 1991 |
| C: no admissible rank-one point with multipliers at most 20, over all twists | PARI computation with self-checks and planted roots; no kernel certificate |
| Two-axis surface `T⊂E⁶` lies in no proper coset | Written; parity and sign-change steps in the kernel: `divisor_parity`, `sign_change` |
| Anomalous curves of `T` in codimension ≥2 | Open |

Kernel log: [CubeTransfer.log](../evidence/logs/CubeTransfer.log). Lean 4.33.1, formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The axiom audit lists only `propext`, `Classical.choice` and `Quot.sound`.
