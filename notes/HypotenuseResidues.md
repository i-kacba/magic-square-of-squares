# Congruences for the common hypotenuse class

In every primitive full grid, write the two circle points as primitive integer triples (a,b,H) and (c,d,K). The earlier height identity gives HK=e² and the integer corner offsets ac and bd. The new necessary condition is that **both H and K are nonzero squares modulo each of 7, 31 and 47**. If H=s m² and K=s n², this says that s itself is a nonzero square at the three primes. In particular every height with s=73, 113 or 137 is excluded. No upper bound on m,n or on the center enters the proof. [Height identity](../lean/MagicSquareResearch/CircleHeight.lean) · [Congruences and excluded classes](../lean/MagicSquareResearch/HypotenuseResidues.lean) · [Axiom audit](../evidence/logs/HypotenuseResidues.log)

## Why the first triangle constrains the second

For a primitive triangle with even leg b and odd leg a, Euclid's parametrization gives a=r²−t², b=2rt, H=r²+t². Thus H±b=(r±t)² and 2(H+a)=(2r)², 2(H−a)=(2t)². Interchange the legs for the other orientation. For the normalized second point z=c/K, w=d/K, these identities and HK=e² give rational squares H(1±z), 2H(1±w) when c is the even leg. The roles of z,w interchange in the other orientation. [Integer and rational identities](../lean/MagicSquareResearch/CircleAxis.lean) · [Axiom audit](../evidence/logs/CircleAxis.log)

Let p be one of 7, 23, 31 or 47. At these primes −1 is a nonsquare and 2 is a nonzero square. Neither hypotenuse can vanish modulo p, since its two legs would then both vanish. The two hypotenuses have the same quadratic character because HK=e². Suppose their character is negative. Write x=a/H, y=b/H, z=c/K and w=d/K in the residue field. For either orientation H±a are squares modulo p. Since H is a nonsquare, each nonzero 1±x is a nonsquare. The same holds for 1±z.

The four corner roots make 1±xz and 1±yw squares after dividing by e². The circle equations also give v²=(1−x²)(1−z²) for v=yw. The finite-field certificate quantifies over x,z,v and keeps zero among the square residues. It tests both square conditions at each offset. At p=7,31,47 the conditions are contradictory. At p=23 the surviving triples require x²=z²=12=1/2, so the two legs of each triangle agree in square modulo 23. This last conclusion applies when the common class is a nonsquare modulo 23. [Prescribed normalized coordinates](../lean/MagicSquareResearch/CircleLocal.lean) · [Finite tables and global implications](../lean/MagicSquareResearch/HypotenuseResidues.lean)

The residue of 73 modulo 7 is 3, the residue of 113 modulo 47 is 19, and the residue of 137 modulo 31 is 13. Each is a nonsquare at the indicated prime. In particular the bounded search for s=137 is covered by the uniform proof. In total the filter leaves 1035 of the 8280 unit classes modulo 10199=7·31·47, by the Chinese remainder theorem. The class s=1 passes these three tests for every choice of height. The test concerns the product s as a whole; prime factors of s may have different quadratic characters. [Bounded experiment](WitnessGaussianPair.md)

## Exact connection to the target

With m=HK and U=ac, V=bd the paired-circle identities have integral forms
```text
(m−U−V)(m−U+V) = (aK−cH)²
(m+U−V)(m+U+V) = (aK+cH)²
(m−U−V)(m+U−V) = (bK−dH)².
```

These follow from a²+b²=H² and c²+d²=K². In the converse direction the three-product lemma then makes all four edges squares as soon as the center and the four corners are squares. Consequently the official existence statement is equivalent to finding two primitive triangles with HK=e² and the prescribed hypotenuse residues for which m±U,m±V are squares and all nine centered cells are positive and pairwise distinct. This gives an exact search domain with four remaining integer square tests. Finding a witness or excluding every remaining pair is open. [Official target equivalence](../lean/MagicSquareResearch/TriangleCriterion.lean) · [Axiom audit](../evidence/logs/TriangleCriterion.log)

