# Full rows in the positive mixed branch

Write the signed, squared Gaussian words in physical order as \(U,V,X,Y\). Their imaginary parts are \(a,a+b,b,a-b\) after putting the heavy corner first and normalizing the heavy edge to the sum. In sorted coefficient order columns 0 and 1 are light and columns 2 and 3 are heavy. The full digits of type 2 are \((2,0,2,0)\), and those of type 3 are \((2,0,0,2)\). Each row may be reversed as a whole. [Row table](../lean/MagicSquareResearch/SquarefreeDoublePairRows.lean) · [Physical presentation](../lean/MagicSquareResearch/MixedFullRowCyclotomicPhysical.lean)

Let \(N=U\overline U=V\overline V\) and \(H=UV/N=R+iT\). The positive branch is \(\operatorname{Re}(XY)/N=2R^2-1\). This is equivalent to agreement of the signs on the two light words after orienting the columns by the same signed normal. The two heavy signs are retained in the edge equations. [Sign equivalence](../lean/MagicSquareResearch/MixedFullRowCyclotomicPositive.lean)

Take the split component modulo \(p^4\) killing \(U\), for any prime of either full type. On it \(\overline V=0\) and \(b_0=\overline U\) and \(V\) are units. Thus \(h=V/b_0\) is the local value of \(H\). The two unreduced edge equations give the following values. [Local equations](../lean/MagicSquareResearch/MixedFullRowCyclotomicLocal.lean) · [Split map for each prime](../lean/MagicSquareResearch/MixedFullRowCyclotomicRows.lean)

| Position of the light corner | Surviving light components | Positive product identity | Trace factor |
|---|---|---|---|
| \(X\) killed with \(U\) | \(\overline X/b_0=-(h+1),\ Y/b_0=-(h+2)\) | \(Yh^2=\overline X\) | \(K\) |
| \(\overline X\) killed with \(U\) | \(X/b_0=h+1,\ \overline Y/b_0=h+2\) | \(\overline Y=Xh^2\) | \(L\) |

The two phase cubics are \(h^3+2h^2-h-1\) for \(K\) and \(h^3+h^2-h-2\) for \(L\). The opposite component gives the reciprocal polynomial. For \(R=n/d\) in lowest terms, \(2nh=d(h^2+1)\) transfers the selected congruence to \(p^4\mid K(n,d)\) or \(p^4\mid L(n,d)\). [Trace identities](../lean/MagicSquareResearch/MixedFullRowCyclotomic.lean) · [Individual prime divisibility](../lean/MagicSquareResearch/MixedFullRowCyclotomicPrime.lean)

| Sorted positions of \((X,U)\) | Type 2 | Type 3 |
|---|---|---|
| \((0,2)\) or \((1,3)\) | \(K\) | \(L\) |
| \((0,3)\) or \((1,2)\) | \(L\) | \(K\) |

Every prime in the \(K\) group satisfies \(p\equiv\pm1\bmod 7\). Indeed \(x=h^{-1}\) satisfies \(x^3+x^2-2x-1=0\). Writing \(x=z+z^{-1}\) gives \(\Phi_7(z)=0\), and Frobenius fixes \(x\), hence sends \(z\) to \(z\) or \(z^{-1}\). The physical primes are \(1\) modulo 4, so \(p=7\) is excluded. Both full types occur by the rank-three classification. [Cyclotomic proof](../lean/MagicSquareResearch/MixedFullRowCyclotomic.lean) · [Grid implication](../lean/MagicSquareResearch/MixedFullRowCyclotomicGrid.lean)

As an abstract residue, \(p=13,h=5,R=0\) kills both cubics. For a reduced trace the factors are disjoint at every odd prime other than 13. A physical full prime avoids both corner offsets, which already excludes 13. [Disjointness](../lean/MagicSquareResearch/MixedFullRowCyclotomicPositive.lean) · [Small center primes](../lean/MagicSquareResearch/SmallCenterDirections.lean)
