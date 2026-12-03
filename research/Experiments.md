# Computational results and exact controls

## Quadratic-mean graph

The vertices are positive integers through the stated root cap. Distinct vertices $x,y$ are adjacent if $(x^2+y^2)/2$ is an integer square. The four side-midpoint roots of a full magic square form a four-clique in this graph. For reconstruction, the clique must admit a pairing whose two means are equal.

Divide an edge's roots by their gcd. Their half-sum and absolute half-difference are the legs of a primitive Pythagorean triple. The program generates these triples, includes their common-root multiples through the cap, and counts cliques by intersecting ordered neighbor lists. The triangle column counts all triangles, with its primitive subset listed separately.

| Largest vertex | Edges | Triangles | Primitive triangles | Four-cliques |
| ---: | ---: | ---: | ---: | ---: |
| 2,000,000 | 3,209,616 | 21,034 | 234 | 0 |
| 5,000,000 | 8,602,700 | 52,888 | 350 | 0 |

The smaller case agrees with an independent count. These bounds use the largest of the four side-midpoint roots. To reproduce them from this directory, compile the C++17 source and pass one of the recorded caps. The larger run stores the full ordered adjacency lists. [Enumerator](FourEdgeMeanGraph.cpp) · [Manuscript, §1](../paper/Manuscript.tex)

```sh
c++ -O2 -std=c++17 FourEdgeMeanGraph.cpp -o four-edge-mean-graph
./four-edge-mean-graph 2000000
./four-edge-mean-graph 5000000
```

## Two-row reconstruction

The additive array has entries $H_{ij}=m+ia+jb$ up to translation of the indices. Its rows and columns are arithmetic progressions. The cutoffs here bound the six reduced roots in the first two labeled rows after division by their row and column root gcds. The manuscript proves a height bound and uniqueness of the recovered primitive grid from those six reduced roots. A fixed permutation takes the additive entries to their positions in the physical magic square.

| Cap | Computation | Matching pairs | Positive boards | Square entries in each |
| ---: | --- | ---: | ---: | ---: |
| 301 | Tested 152,654,932 compatible triples of column pairs | 4 | 2 | 6 |
| 401 | Catalogued 427,613 primitive progressions and matched equal square classes of their differences | 6 ordered | 3 | 6 |

The progression method at cap 301 recovered the same four pairs as the direct method. One six-square example is given by the first two additive rows of roots $(497,353,47)$ and $(805,725,635)$. Square these six roots and extrapolate each column to get the third row of the additive array. This also gives reduced ratio $h_{00}h_{11}/(h_{01}h_{10})=10295/8119$. The denominator is divisible by 23, which rules out this labeled ratio on a full primitive grid at any height. [Manuscript, §2](../paper/Manuscript.tex) · [Formal reconstruction](../lean/MagicSquareResearch/WitnessCoreTwoRows.lean) · [Formal ratio obstruction](../lean/MagicSquareResearch/WitnessCoreCrossRatio.lean)

## Partial boards

These recorded counts concern distinct sampling procedures. The units are retained outputs of the respective constructions and can include repetitions or overlap across rows of the table.

| Population | Retained | Exactly 6 squares | Exactly 7 squares | Exactly 8 squares | Exactly 9 squares |
| --- | ---: | ---: | ---: | ---: | ---: |
| Two intact additive rows, primitive progression generator cap 256 | 179 | 178 | 1 | 0 | 0 |
| Circle graph, retained parameter occurrences | 17,675 | 54 | 0 | 0 | 0 |
| Pencil and tangent catalogue with Bremner seed, up to symmetry | 99 | 98 | 1 | 0 | 0 |

The two-row sample gave individual square hits $1,0,0$ in the three residual cells and zero pairwise intersections. The circle-graph sample gave individual hits $14,9,9,22$ in the four residual cells, with zero pairwise intersections. Its 54 hits came from eight rotation graphs at added parameters outside the original box and represent 20 normalized symmetry orbits. The pencil and tangent families were chosen for six squares. These conditional sample frequencies do not determine the rate of full boards at large heights. [Manuscript, §8](../paper/Manuscript.tex)

A separate center-root run through $20{,}000$ recorded 32 ordered seven-square grids, all common-root scales of Bremner's example, and no eight- or nine-square grids. At $e=425$ it gives counts of $(1,0,0)$ for seven, eight and nine squares up to symmetry. The flag-pair model assigns expected seven-square counts of approximately $0.06538$ and $0.09222$ at this same center. The center was chosen because of the known example. [Bremner I](http://www.multimagie.com/Bremner1.pdf#page=2) · [Model and calculator](Counting.md#permutation-models)

## Exact controls

| Center $65^2$ | Lower root | Upper root |
| ---: | ---: | ---: |
| Offset 2016 | 47 | 79 |
| Offset 3000 | 35 | 85 |
| Offset 3696 | 23 | 89 |
| Offset 4056 | 13 | 91 |

The four rows exhaust the positive opposite square pairs at this center. The offset 3000 illustrates why scaled representations matter. The published modular hourglass of Pierrat–Thiriet–Zimmermann at $e=1{,}081{,}235{,}918{,}365$ has three exact opposite square pairs, but its tested row exceeds $3e^2$ by $5{,}328{,}105\cdot2^{57}$. This distinguishes the match modulo $2^{57}$ from exact equality. [Formal controls](../lean/MagicSquareResearch/LiteratureControls.lean) · [Published example](https://members.loria.fr/PZimmermann/papers/squares.pdf#page=4)

A fixed modulus also admits a direct control. For any positive integer $M$, take $e=4M+1$, $a=M$ and $b=3M$ in the centered grid. The nine entries are positive and distinct, meet the eight magic-sum equations and are all $1\bmod M$. Thus a test of square residues alone at one fixed modulus cannot rule out all candidate grids. [Formal control](../lean/MagicSquareResearch/LiteratureControls.lean)

