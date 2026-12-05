# Finitely many center roots in the four residual EFE classes

The geometric argument below proves finiteness for the four residual EFE families at center root $p^2qr$. The subsequent Runge proof excludes all four families for distinct odd prime norms, and the physical catalogue and the balanced/extreme classification now exclude every primitive grid at that root. The finiteness argument remains relevant to extensions in which several prime rows represent a single block. [Runge calculation](EFERunge.md) · [Primitive grid theorem](../lean/MagicSquareResearch/ThreePrimeCenterExclusion.lean) · [Kernel audit](../evidence/logs/ThreePrimeCenterExclusion.log)

## The correct phase equations

Use \(K=\operatorname{Frac}(\mathbb Z[i])=\mathbb Q(i)\). For generators \(a,c\) of norms \(p,r\), set \(x=(a/\bar a)^2,\ y=(c/\bar c)^2\). The same nonzero factor \(L=\bar a^8\bar c^4\) clears the four stripped columns and their conjugates. More precisely, if \(z_j=L x^{i_j}y^{j_j}\), then \(\bar z_j=L x^{4-i_j} y^{2-j_j}\). The exponent pairs, in the order of the two corners followed by the two edges, are

| Matrix | Corner 0 | Corner 1 | Edge 2 | Edge 3 |
| --- | --- | --- | --- | --- |
| A | (0,0) | (0,2) | (3,1) | (4,2) |
| B | (0,0) | (0,2) | (3,2) | (4,1) |
| C | (0,0) | (4,2) | (1,1) | (4,0) |
| D | (0,0) | (4,0) | (1,1) | (4,2) |

For a sign triple \((s,t,v)\), form the two linear combinations \(S=z_0+sz_1-tz_2\) and \(T=z_0-sz_1-vz_3\). A layout satisfies \(\bar S T-S\bar T=0\). The affine polynomial \(F\) below divides this expression by \(L^2\), using the *same* \(L\) in all terms. A component at \(p\) excludes \(xy=\pm1\), since neither coordinate of \((ac)^2\) can vanish for distinct prime norms. [Exact signed frame](EFEFullPrime.md) · [Axis exclusion](../lean/MagicSquareResearch/EFESaturatedAxes.lean) · [Phase model](../lean/MagicSquareResearch/EFEPhaseTorus.lean)

## Geometry of B and D

Homogenize \(F\) on \(\mathbb P^1_x\times\mathbb P^1_y\) to bidegree \((8,4)\). Simultaneous reversal of the two homogeneous pairs sends \(F\) to \(-F\). View it as a family of binary quartics in the \(y\) coordinates. Its homogeneous discriminant in the \(x\) coordinates has degree 48. For all sixteen choices the kernel identifies the quartic with the cleared determinant, proves its discriminant formula and checks Bézout certificates modulo 13. The homogeneous factorization and the boundary tangent cones are also kernel-checked. [Quartic and discriminant proof](EFEBDBranch.md) · [Axiom audit](../evidence/logs/EFEBDBranchAudit.log) · [Boundary charts](../lean/MagicSquareResearch/EFEPhaseBoundary.lean) · [Boundary audit](../evidence/logs/EFEPhaseBoundary.log) [Discriminants](../evidence/logs/EFEBDDiscriminants.log) · [Boundary and squarefreeness checks](../evidence/logs/EFEBDGeometry.log)

| Matrix | Finite discriminant | Exceptional fibers in \(x\) | Genus of normalization |
| --- | --- | --- | --- |
| B | Squarefree of degree 48, nonzero at 0 | None requiring a separate chart | 21 |
| D | \(x^2H(x)\), with \(H(0)\ne0\) and \(H\) squarefree of degree 44 | One ordinary node over each of 0 and \(\infty\) | 19 |

For each asserted squarefree polynomial the replay preserves the leading degree and finds a prime where the gcd with its derivative is 1. The discriminant criterion works on the projective \(y\)-line, including a root at infinity. At a simple discriminant zero there is one double root and all other roots are simple. In characteristic zero, after separating the simple factors over the completed local ring, the quadratic factor at the double root has the form \(Y^2-h(X)\) in a suitable local coordinate. The simple discriminant implies \(h\) has order one and the curve is smooth there. Multiple double roots, a triple root, or an entire quartic fiber would have discriminant order at least two. This follows respectively from the product formula for the discriminant, the singular locus of the binary quartic discriminant, and homogeneity of degree six. There is no whole fiber in D either, since the maximum order there is two. [Integer replay](../evidence/EFEBDGeometry.py)

For D at \(x=0\) the binary quartic is \(W^2(2sY^2+vW^2)\). The two finite roots are simple. At \(x=0,\ y=\infty\), take local coordinates \(x,w=1/y\). Up to the choice of common scalar, the quadratic tangent cone is \(s w(2w-tx)\). Its two distinct lines give an ordinary node with delta invariant 1. Reciprocity gives the second node at \(x=\infty,\ y=0\). The degree-46 affine discriminant accounts for the multiplicity two at infinity in homogeneous degree 48. These checks cover all boundary charts. [Projective checks](../evidence/logs/EFEBDGeometry.log)

For completeness, geometric irreducibility follows from the same calculation. The generic binary quartic is separable and there is no vertical component, so the divisor is reduced. If it split into two nonempty groups of components, the groups would have bidegrees \((a,b)\) and \((8-a,4-b)\). Their intersection number is \(a(4-b)+(8-a)b\), at least four for every proper nontrivial split. Over an algebraic closure, distinct groups can meet only at singular points. B is smooth. D has just the two ordinary nodes and each contributes at most one to the intersection. This rules out a split. The bidegree genus formula gives arithmetic genus 21, and subtraction of the node invariants gives the displayed geometric genera.

## Faltings and the center roots

For B and D the smooth projective normalizations therefore have genus greater than one over \(K\). Faltings gives a finite set of \(K\)-points. [Faltings (1983)](https://doi.org/10.1007/BF01388432) An admissible affine torus point is smooth, so it lifts to the normalization. For A and C, after removing \(xy=\pm1\), the map \((x,y)\mapsto(x^2,xy)\) has at most two points in each torus fiber and the projected curves have genus 6 or 9. There are finitely many matrices and signs. [A/C projections and hypothesis checks](EFECoordinateGenus.md)

A phase determines at most one odd rational prime norm: equality of phases for generators of different norms would force \((a\bar c)^2\) to equal its conjugate, contrary to the split component. The possible integral generators of each norm form a finite set. Finally \(q^4\) belongs to the four-element candidate set computed from the two generators and the matrix. This proves finiteness of the center roots. The formal arithmetic implication takes the finiteness of the phase point sets as its explicit premise. [Finite fibers](../lean/MagicSquareResearch/EFEPhaseFibers.lean) · [From phase points to centers](../lean/MagicSquareResearch/EFEPhaseTorus.lean)

## Independent positive row depths

The same finite phase sets bound the row-scalings of all four matrices. If the rows have positive depths \(k,j,l\), their columns are precisely the original columns evaluated at \(a^k,b^j,c^l\). The prime component at \(p\) kills \((a^k c^l)^2\) and takes its conjugate to a unit, so the two axial factors still cannot vanish. The two signed equations place the powered phases in the same open curves. Each finite phase set has finite center fibers even as all depths vary. This gives finitely many values of \(p^{2k}q^jr^l\) realizing these specific row-scalings. Other weight patterns with those exponents are outside this conclusion. Lean checks the passage from the same phase points to the scaled roots. [Powered phase fibers](EFEScaled.md) · [Global arithmetic implication](../lean/MagicSquareResearch/EFEScaledGlobal.lean) · [Axiom audit](../evidence/logs/EFEScaledGlobal.log)

## Composite blocks

The Runge argument excludes every composite EFE realization. Primitive outer Gaussian generators $a,c$ may have arbitrary coprime odd norms greater than one. The middle generator may be any nonzero Gaussian integer. The conclusion also applies to products of oriented prime rows whose weights, divided by their depths, match the selected EFE pattern. The kernel checks the four matrices, all signs, and the passage to the row products. [Arithmetic theorem](../lean/MagicSquareResearch/EFERungeCompositeAll.lean) · [Matching criterion](EFEComposite.md) · [Kernel](../evidence/logs/EFERungeCompositeAll.log)

Schwarz previously reported finiteness for all four EFE classes via rational slope triples. The genera in that computation describe different proposed models. The denominator issue found in the pinned torus implementation motivated the independent common-denominator construction above. No priority claim is made for the finiteness conclusion. The geometric arguments and Faltings are classical. [Schwarz’s finiteness statement](https://github.com/uwe-schwarz/magic-squares-of-squares/blob/d35c18fd28ed6606e3d0c26c833c2fc2f8c73491/research/coupled-p2qr-scan/coupled-curves.md#4-finiteness-faltings) · [Denominator audit](ThreePrimeResidualEFC.md)

