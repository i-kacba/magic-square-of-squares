# A second fibration from the three products of opposite signs

Take positive corner coordinates u,v with u+v<1. The positive roots l,m,r of (1−u)²−v², 1−v² and (1+u)²−v² satisfy l<m<r. These are precisely the three pair-product conditions from the u-descent. The new parameter k=(r−m)/(l−m) is distinct from the original corner slope v/u. The construction imposes no bound on the center.

## Recovering the roots

Write a=2+u, b=2−u. The exact conic relation is a l²+b r²=4m². Intersect the line through (1,1) of slope k with the conic a(l/m)²+b(r/m)²=4. Set

```text
D = a+b k²
L = D−2(a+bk)           R = D−2k(a+bk)
F = 4k(k−1)(a+bk)       G = F−uD²
```

With p=D/m>0 the two equations F=u p² and G=u(pv)² hold. Conversely, for nonzero u,p those equations recover the roots L/p,D/p,R/p, up to their signs. The identities D²−L²=bF and R²−D²=aF verify this directly. With one corner fixed, each of the three individual pairs of cell squares is recovered by the test that 2(λ+|z|) is square for its reconstructed product root z and λ in {1−u,1,1+u}. When the paired conditions are imposed at both corners, the common-class lemma removes these extra tests. [Encoding and decoding](../lean/MagicSquareResearch/CornerFiber.lean) · [Six individual entries](../lean/MagicSquareResearch/CornerSecant.lean) · [Two corners](CoupledKummer.md)

For a weaker common-abscissa test at fixed u the three numbers (1−u)²−v², 1−v², (1+u)²−v² may instead share any square class. The same conic parametrizes their two square ratios. It gives v²=G/F, with F nonzero, and hence y²=FG. The eight distinct branch values on the k-line for 0<u<1 are −a/b, −1, −u/b, 0, 1, a/b, a/u and infinity. Indeed G=−(k+1)(uk−a)(bk+u)(bk−a). The smooth projective double cover thus has genus three. The two separate tests F/u and G/u square pick out the trivial product-root twist.

## Fixing the secant instead of the corner

Let H=4k(k−1)(1−k), M=8k(k−1)(1+k) and T=p²−H. The cubic equation reads uT=M. The kernel checks the resulting sextic identity

```text
(pvT)² = (p²−[2k(k−1)]²)(p²−[2(k−1)]²)(p²−[4k]²).
```

Positivity of the three roots and v>0 force −1<k<−1/3 and (2−u)(1−k)²>4. In particular M≠0. Fix any rational k in this interval and put t=−k. The three positive magnitudes of the six branch points occur in the strict order 2t(1+t)<4t<2(1+t). The smooth sextic has genus two. Faltings gives finitely many rational (p,pvT), whence u=M/T and v=y/(pT) give finitely many normalized full lifts even with u free to vary. A normalized lift has at most one primitive integral representative in the chosen orientation. A bounded denominator of k would therefore imply finiteness of primitive witnesses. The global denominator bound and effectivity of this fixed-fiber argument remain unproved. [Kernel proof of the projection](../lean/MagicSquareResearch/CornerSecant.lean) · [Audit](../evidence/logs/CornerSecant.log) · [Faltings](https://doi.org/10.1007/BF01388432)

## Arithmetic checks

Writing a₂=ord₂(u), b₂=ord₂(v), both at least 3, the only possible valuations of the positive-root secant k are 0, a₂−1 and 1−a₂. In the unit case, either ord₂(k−1)=a₂ or ord₂(k+1)=a₂+2b₂. In particular k has neither valuation 1 nor −1. Together with the real interval this excludes every k=−1/n for a positive integer n. The only possible positive denominator in that interval would be 2, which has the forbidden valuation. This holds for the full square assumptions. [Dyadic proof](../lean/MagicSquareResearch/SecantDyadic.lean) · [Derivation](SecantDyadic.md) · [Audit](../evidence/logs/SecantDyadic.log)

As a separate check, at k=−1/2 the sextic alone gives a point of nonzero ordinate on the split cubic with roots 9,16,36 after doubling p and multiplying the ordinate by 8. PARI gives rank zero and torsion (2,2) there. Its reciprocal elliptic quotient has rank one. The two-rank computation is a control on this weaker set of hypotheses. [PARI output](../evidence/logs/CornerSecantCandidate.log)

