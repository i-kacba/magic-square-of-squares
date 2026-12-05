# Two disjoint interior corners at four distinct prime factors

The primitive center root is \(e=p^2q^2rs\), with four distinct odd split primes. The two depth-two rows have their odd interior indices in different columns. This experiment chooses a signed rank-four profile with the two interior columns at the corners. The exponent signature differs from the earlier [three-prime disjoint interiors](WitnessDisjointInteriorSurface.md), [one odd interior at depth two](WitnessFourPrimeOddInterior.md), and [cubed row](WitnessFourPrimeCubedOdd.md).

## Signed words and exact elimination

Order the opposite-pair offsets as \((a,b,c,d)=(a,b,a+b,a-b)\). Conjugate individual columns so the last simple row uses its positive extreme throughout. This complements the two depth-two indices, complements the extreme index at \(r\), and reverses the signed projection in each conjugated column. The specific normalized profile is
\[
 j_p=(3,0,0,4),\quad j_q=(0,3,4,4),\quad
 \epsilon_r=(+,-,+,-),\quad \epsilon_s=(+,+,+,+),\quad
 \epsilon=(+,-,-,-).
\]
Using \(j_p-2,j_q-2,\epsilon_r,\epsilon_s\) as rows gives rank four. The determinant of the three coordinate differences from the first column has magnitude 38. The rank excludes proportional rows and duplicate projective columns.

Let \(P,Q,R,S\) be Gaussian generators of norms \(p,q,r,s\). Set \(Z=R^4\), \(W=S^4\), and \(C_j=P^{2j}\bar P^{8-2j}\), \(D_j=Q^{2j}\bar Q^{8-2j}\). After removing \(W\) the signed columns are
\[
 V_0=C_3D_0Z,\quad V_1=-C_0D_3\bar Z,\quad
 V_2=-C_0D_4Z,\quad V_3=-C_4D_4\bar Z .
\]
The two edge equations are \(\operatorname{Im}(WF)=\operatorname{Im}(WH)=0\), where \(F=V_2-V_0-V_1\) and \(H=V_3-V_0+V_1\). Their determinant is a homogeneous quadratic in the direction of \(Z\), including the possible projective axis. At a root the direction of \(W\) is the line of \(\bar F\). The real parts of \(F,H\) are odd for the odd-norm Gaussian blocks, so both are nonzero. The primitive direction of each free block is tested for exact Gaussian fourth powers. A completion is checked for integer square roots at all nine cells, all eight sums, positivity, and distinctness. This eliminates both free heights.

If the quadratic is identically zero the program interchanges \(R,S\) and conjugates the negative \(r\) columns. A double identity would make the two linear projection equations proportional on \((WZ,W\bar Z)\), by the [double identity algebra](WitnessCubedTwoFree.md). Each \(r\) sign group contains two different pairs of \(p,q\) indices. Their fixed coefficients have equal Gaussian norms but distinct valuations at a split prime, so they are nonparallel. Each pair of physical error-coefficient columns is linearly independent. These facts exclude a double identity for the distinct prime norms in this profile. [Recovery replay](../evidence/WitnessFourPrimeTwoSquared.py)

## Both interior primes

At \(p\) evaluate at the two roots of \(-1\) in \(\mathbb Z_p\), choosing the plus root so that \(P^+\) vanishes modulo \(p\). Define \(L=Q^+/Q^-\) and \(U=(R^+/R^-)^4,\ V=(S^+/S^-)^4\) in this local field. The first column vanishes modulo \(p^2\). Strip the common unit from the other three signed offsets in that quotient. The four offsets are proportional to
\[
  (0,\ L^6 V,\ L^8 U V,\ -U)\pmod {p^2}.
\]
The solutions of both edge equations in units are exactly \(U=L^{-2},V=L^{-8}\) modulo \(p^2\). At \(q\), use the root of \(-1\) making \(Q^+\) vanish and define \(M=P^+/P^-\). The corresponding normalized tuple is
\[
  (M^6 U V,\ 0,\ M^8,\ U)\pmod {q^2},
\]
so the two targets are \(U=M^8,V=M^{-6}\) modulo \(q^2\).

Since each split prime is \(1\bmod4\), \(L^{-2}\) and \(M^{-6}\) are fourth powers precisely when \(L\) and \(M\) are squares in their residue fields. This is equivalent to \(q\) square modulo \(p\) and \(p\) square modulo \(q\), since \(L=q/(Q^-)^2\) and \(M=p/(P^-)^2\). These conditions give actual local solutions for both free blocks. The two edge equations in \(U,V\), with the common unit removed, have invertible Jacobian at each residue solution. At \(p\) the diagonal entries after reduction are \(L^8 V\) and \(L^6\). At \(q\), subtracting the first equation from the second leaves \(U-M^8\), while the other derivative in \(V\) is \(-M^6 U\). Hensel lifts these unit solutions, and a fourth power of a nonzero residue likewise lifts to a fourth power of a local unit. The restrictions are exact on this signed profile. [Local replay and concrete residues](../evidence/WitnessFourPrimeTwoSquaredSearch.log)

## Rational section

In the rational norm-one phase circle define \(X=(P/\bar P)^2,\ Y=(Q/\bar Q)^2,\ U=Z/\bar Z\). Removing \(\bar P^8\bar Q^8\bar Z\) from the two errors leaves
\[
 F'=-(Y^4+X^3)U+Y^3,\qquad
 H'=-X^3 U-(X^4Y^4+Y^3).
\]
This construction supplies an explicit rational anchor. Choose \(Y=-X^{-4}\), which makes the last parentheses vanish. The determinant becomes the equality of imaginary parts of \(X^3 Y^{-3}U\) and \(X^3Y^{-4}\). The two rational possibilities are therefore \(U=Y^{-1}\) and \(U=-X^{-6}Y^7=X^{-34}\). The first is \(- (P/\bar P)^8\). It would require a fourth root of \(-1\) in \(\mathbb Q(i)\), so it cannot be a fourth-power phase. The second actually gives \(R=\bar P^{17}\) and \(S=P^8\) at \(Q=(1+i)\bar P^4\). Here the \(Q\) norm is even and the prime supports overlap. The signed offsets are proportional to \((0,\operatorname{Im}((P/\bar P)^{38}),\operatorname{Im}((P/\bar P)^{38}),-\operatorname{Im}((P/\bar P)^{38}))\). Thus the constructed point has three repeated square values. It provides a rational determinant anchor on the selected section and a second check of the actual free-block directions. [Section replay](../evidence/WitnessFourPrimeTwoSquaredSection.py)

## Initial program range and control

The program tests both conjugations of each \(P\) in \(6+i,7+2i,8+3i,10+i,11+4i,13+2i\). For each, it tests \(Q=x+iy\) with \(2\le x\le128,\ 0<|y|<x\), coprime coordinates of opposite parity, and split prime norm distinct from \(p\). There are 28,200 fixed pairs on the selected signed profile. Of these, 13,804 pass both interior-prime tests and enter exact recovery. None gives a rational \(R^4\) direction. The auxiliary modular checks are used to identify viable real samples. The initial exact recovery does not discard pairs based on those auxiliary checks.

Four signed pairs pass the auxiliary modular tests and have a noncolliding positive real solution. Two representatives are \(P=11+4i,\ Q=53+12i\) of norms \(137,2953\), and \(P=13+2i,\ Q=71-34i\) of norms \(173,6197\). The two others are their simultaneous conjugates. For the first representative the plus roots of \(-1\) modulo the prime squares are \(12156\bmod137^2\) and \(5765482\bmod2953^2\). The target pairs \((U,V)\) are \((17449,12116)\bmod137^2\) and \((520227,4629316)\bmod2953^2\). Reducing the projected words modulo the irreducible real determinant quadratic checks that each real root gives four nonzero, different absolute displacements with all values positive. The direction is irrational. [Initial audit](../evidence/WitnessFourPrimeTwoSquaredSearch.log)

The odd-norm recovery control uses \(P=R=2+i\), \(Q=S=3+4i\), index rows \((3,0,4,4),(0,3,0,0)\), and positive projection signs. Its row determinant is 6. The first projective direction \((7:-24)\) recovers \(R^4=-7+24i\) and then \(S^4=-527-336i\). The control checks all nine square roots in \(\{390625,1953125,2734375\}\) and all eight sums. The norms \(5,25,5,25\) overlap and the grid has three different values. This check detects a sign mistake that could discard a valid Gaussian fourth power at either recovery step. [Control output](../evidence/WitnessFourPrimeTwoSquaredSearch.log)


At \(P=11+4i\), let \(t=\operatorname{Im}(Q^2)/\operatorname{Re}(Q^2)\). The determinant coefficients in this chart have common content 2. The discriminant core is irreducible of degree 16, and its pullback by \(t=2v/(1-v^2)\), \(v=y/x\), has squarefree core degree 32. The two hyperelliptic genera are therefore 7 and 15. Exact rational-root extraction finds no finite content zero, leading coefficient zero or discriminant zero in this chart. The projective infinity of \(Q^2\) cannot occur at a Gaussian generator of odd norm. This is the symbolic description of the entire section at the chosen \(P\).

The constructed anchor at this \(P\) has \(Q=21761-15199i\) and \(t=-330745439/121265760\). The replay verifies both rational \(R^4\) directions and recovers the composite \(R,S\) on the repeated-value branch. In the direct and reciprocal charts it also checks reduced rational \(t\) of height at most 64. The constructed anchor in each chart is the only seed. Matching the square root through order 8 leaves a polynomial of degree 7 for the residual intersection in each chart. Both residual polynomials have no rational root. The remaining anchor direction of \(Q^2\) fails the prime-norm test. These are exact checks of the stated construction and finite list. [Factorization, anchor and osculation audit](../evidence/WitnessFourPrimeTwoSquaredSection.log)

## Guided range at \(P=11+4i\)

The second replay covers \(129\le x\le1024,\ 0<|y|<x\), with both signs of \(y\) and coprime opposite-parity coordinates of split prime norm. It enumerates the possible \(Q\) projective residues at \(256,7,11,19,23,31\) that have two simultaneous free fourth-power directions. The odd primes used here are inert in \(\mathbb Z[i]\), so the tested unit directions include every split prime generator. At 256 all generators have odd norm, and an associate has odd real coordinate and even imaginary coordinate. Dividing by the real coordinate gives the finite chart. Gaussian unit associates leave both depth-two squared words and the fourth powers unchanged. Multiplication by a unit scalar also preserves the simultaneous equations.

Of 100,000 signed prime generators in this window, 642 pass the external residues. Of those, 327 pass both interior-prime tests and enter exact recovery. None gives a rational \(R^4\) direction. The replay verifies another positive noncolliding real section at \(Q=134+125i\), of norm \(33581\), satisfying both interior-prime tests and these external residues. Its determinant directions are irrational. [Guided search](../evidence/WitnessFourPrimeTwoSquaredDeep.log)

## Kernel exclusion and open scope

For the selected signed profile with \(P=11+4i\), Lean excludes every \(Q\equiv10+12i\bmod43\), including \(53+12i\). In this class the determinant coefficients modulo 43 are \(5,8,32\), so the discriminant is the nonsquare 26. The leading coefficient is nonzero and the kernel check handles the projective axis and every other direction. It proves the formula from the original Gaussian words and requires \(R\) to have unit norm modulo 43 and \(S\ne0\). These hypotheses hold for the two nonzero split prime generators. The class therefore has no height bound on \(Q,R,S\). The kernel uses the standard axioms displayed in the audit. [Lean proof](../lean/MagicSquareResearch/WitnessFourPrimeTwoSquared.lean) · [Lean audit](../evidence/WitnessFourPrimeTwoSquaredLean.log)

The coordinate and seed counts are program results. Larger \(Q\) outside the certified class, the other fixed \(P\) outside the initial window, and the remaining signed rank-four layouts are open.

Run these in the workshop.

```sh
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessFourPrimeTwoSquared.py 128
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessFourPrimeTwoSquaredSection.py 64
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessFourPrimeTwoSquaredDeep.py 128 1024
lake build +MagicSquareResearch.WitnessFourPrimeTwoSquared
```
