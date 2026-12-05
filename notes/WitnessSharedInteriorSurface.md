# The shared-interior determinant with both depth-two blocks free

**No full witness in the exact point searches.** The six generic directions and 72 of the 768 physical layouts have height-independent exclusions. Consider the common interior column of the \((2,2,1)\) signature for center root \(p^2q^2r\). The two depth-two rows each have one index in \(\{1,3\}\), at that common column. All their other indices are 0 or 4, and the third row is fully extreme. The symbolic analysis fixes no Gaussian generator or prime. It extends the four numerical specializations in [the two-free-block experiment](WitnessDoubleInteriorTwoFree.md).

## The full symbolic family

Let \(P^2=A+iB\), \(Q^2=C+iD\), and set \(s=B/A\), \(t=D/C\) when the first coordinates are nonzero. After orienting the third row, normalize both mixed indices to 3 using simultaneous column conjugation and the freedom to conjugate \(Q\). The four squared words, up to a common nonzero real scale and the missing factor \(R^4\), are

\[
  (1+is)^{a_j}(1-is)^{4-a_j}(1+it)^{b_j}(1-it)^{4-b_j}.
\]

Give the words independent signs. The two edge errors are \(F=V_2-V_0-V_1\), \(H=V_3-V_0+V_1\). Their area is a bidegree-\((8,8)\) polynomial on \(\mathbf P^1\times\mathbf P^1\). The chart and eliminant agree with the physical squared-word bridge. [Physical determinant](../lean/MagicSquareResearch/WitnessDoubleInteriorTwoFree.lean) · [Symbolic replay](../evidence/WitnessSharedInteriorSurface.py)

There are four positions for the common column, 24 ordered triples of distinct extreme pairs, and eight projection sign vectors after simultaneous sign reversal. Repeated extreme pairs would force repeated absolute offsets. Swapping the corners sends \((a,b,a+b,a-b)\) to \((b,a,a+b,b-a)\). Interchanging the edges acts through \(b\mapsto-b\). Each changes the determinant by a sign and applies the indicated sign changes to the projected words. These two permutations act freely on the labeled layouts. The replay compares each group with its full physical orbit, giving 192 primitive polynomials, each with multiplicity four.

Factorization in \(\mathbf Z[s,t]\) gives the following profiles, counted with their physical multiplicities. Every displayed factor occurs to the first power.

| Linear factors in a form | Residual bidegree | Forms |
| ---: | --- | ---: |
| 2 | (6,6) | 48 |
| 1 | (7,7) | 96 |
| 0 | (8,8) | 624 |

The 192 residual factors are distinct and irreducible over \(\mathbf Q[s,t]\) in the exact factorization. Swapping \(s,t\), conjugating both, and applying either reciprocal rotation \(s\mapsto-1/s\), \(t\mapsto-1/t\) give 52 orbits among these factors. The reciprocal rotations are symbolic symmetries from multiplication of a squared generator by \(i\). The arithmetic tests still use squared generators themselves. [Factor list and representatives](../evidence/WitnessSharedInteriorSurfaceFactors.log) · [Symmetry and local audit](../evidence/WitnessSharedInteriorSurfaceLocal.log)

## The six generic rational directions

| Component | Direction \(C:D\) | Corner forms | Edge forms |
| --- | --- | ---: | ---: |
| \(t=s\) | \(A:B\) | 24 | 0 |
| \(t=-s\) | \(A:-B\) | 16 | 32 |
| \(st=1\) | \(B:A\) | 16 | 32 |
| \(st=-1\) | \(B:-A\) | 24 | 0 |
| \((1-s)t=1+s\) | \(A-B:A+B\) | 24 | 0 |
| \((1+s)t=s-1\) | \(A+B:B-A\) | 24 | 0 |

These are exactly the generic rational directions over \(\mathbf Q(s)\). The nonlinear factors have positive degree in each variable and are primitive as polynomials in \(t\) over \(\mathbf Q[s]\), so Gauss's lemma also makes them irreducible over \(\mathbf Q(s)\). On specialization a nonlinear factor can acquire rational roots. There is no identically zero fiber at a finite \(s\), since that would give a vertical factor. At \(s=\infty\) the leading coefficient polynomial in \(t\) is nonzero by the bidegree calculation.

The first two components have equal primitive square norms \(p^2=q^2\), using the conjugate of \(Q^2\) in the second case. For odd Gaussian norms, \(A,C\) are odd and \(B,D\) are even. The other four homogenized equations equate an even product and an odd product. Lean proves the six exclusions for all distinct odd prime norms, with no bound on either norm. [Lean theorem](../lean/MagicSquareResearch/WitnessSharedInteriorSurface.lean) · [Axiom audit](../evidence/WitnessSharedInteriorSurfaceLean.log)

## Height-independent restrictions on the residual factors

For an odd Gaussian prime generator, \(B\) is divisible by 4 and \(A\) is odd. The same holds for \(D,C\). Substitute \(s=4u\), \(t=4v\) in each residual factor and divide its integer content. For 18 factors this polynomial is odd at all four pairs modulo 2. Since \(u,v\) have odd denominators, these 18 factors cannot vanish. Each excludes its four physical layouts because the linear directions are already impossible. Together they exclude 40 corner layouts and 32 edge layouts. The other 174 factors survive the checked local residue filters, which use powers of 2 through 32 and projective Gaussian square directions at the odd primes listed in the replay. [Local audit](../evidence/WitnessSharedInteriorSurfaceLocal.log)

There is a separate necessary physical phase condition modulo 7. A fourth power of a nonzero Gaussian residue lies on an axis. The depth-two extreme factors are horizontal and their interior factors have the axis of the corresponding fourth power. Thus the common interior flips the axis of the other three words exactly when \(P^4,Q^4\) lie on different axes. The four projected offsets are zero or \(\pm K\) for a common nonzero \(K\). The physical tuple \((a,b,a+b,a-b)\) then has either four zeros or three nonzeros and a zero corner. If the two depth-two axes agree, \(R^4\) must be horizontal. If they differ, \(R^4\) must be vertical and the common interior must be a corner. These conditions apply to every physical layout in the family.

## Exceptional fibers and point search

The only finite rational degree-drop parameters are \(s=-1,0,1\). Every finite rational crossing between a nonlinear factor and one of the six generic curves has \(s\in\{-1,0,1\}\) and \(t\in\{-1,0,1,\infty\}\). The replay finds all such crossings by substituting the six homogenized Möbius graphs and factoring the resulting univariate polynomials. For example, the degree-\((8,8)\) factor singled out in the audit has the fiber \(t(t^2-1)^2(t^2+1)\) at \(s=0\), after removing content and sign. It has double roots at \(t=\pm1\), the root \(t=0\), and the projective root at infinity. Here \(P^2\) is axial. [Exceptional fibers](../evidence/WitnessSharedInteriorSurfaceExceptional.log)

To look for new points, the replay factors the specializations on 18 specified vertical fibers, 22 affine graphs in \(s,t\), and the tangents at the origin on components with nonzero derivative in \(t\). A separate set of vertical fibers uses the square-compatible slopes \(s=2ab/(a^2-b^2)\) for \(2\le a\le16\), \(0<b<a\), coprime coordinates of opposite parity, excluding the previous four fixed norms. Every affine rational root is obtained by exact factorization after valid modular rejection. For a pair of finite slopes the replay tests both Gaussian square lifts, distinct split prime norms and, if those pass, all corresponding signed layouts for the missing fourth power. It then verifies positivity, distinctness, squareness and the eight sums. [Fibers](../evidence/WitnessSharedInteriorSurfaceFibers.log) · [Sections](../evidence/WitnessSharedInteriorSurfaceSections.log) · [Tangents](../evidence/WitnessSharedInteriorSurfaceTangents.log) · [Square-compatible fibers](../evidence/WitnessSharedInteriorSurfaceSquareFibers.log)

The 54 square-compatible fibers have zero projective rational roots on every residual component. The other charts yield only boundary pairs with $s,t$ among $-1,0,1,\infty$. No pair has both of the required Gaussian square lifts. Outside the exclusions above and the exact chart search, rational points on the 174 locally surviving residual factors remain open.
