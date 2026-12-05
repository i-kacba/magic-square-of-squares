# Five split primes with two balanced rows in one corner

Write the centre root as \(e=pqrst\). Each of the five independent Gaussian rows has exactly one balanced index. The earlier five-prime records have at most four balanced indices or group two extreme rows. The new multiplicity of the balanced column is independent of grid symmetry or row conjugation.

## Norm obstructions and the independent profile

Use physical offsets \(a,b,c=a+b,d=a-b\), with projection signs \((+,+,+,-)\). Put the two balanced rows \(P,Q\) in \(a\). Put \(R,S,T\) in \(b,c,d\), respectively. Write \(m=pq\).

With all extreme signs positive, at each of \(p,q\), the equality \(b=c\) imposes the same imaginary-coordinate divisibility on \((R\bar S)^2\). The divisibilities combine to modulus \(m^2\). At \(r\), the equality \(a=c\) similarly tests \((PQ\bar S)^2\). At \(s\), the equality \(a=-b\) tests the real coordinate of \((PQ\bar R)^2\). These primitive Gaussian words have odd norm and both squared coordinates nonzero. Taking their strict coordinate bounds gives
\[
 m^2<rs,\qquad r^2<ms,\qquad s^2<mr .
\]
Their product is a contradiction.

A second orientation switches the extreme sign of \(P\) at \(d\), \(S\) at \(b,d\), and \(T\) at \(c\). The two \(a\) congruences still coincide and combine. The imaginary component of \((R S\bar T^2)^2\) is divisible by \(m^2\). The other three unit-coefficient comparisons give primitive imaginary-coordinate divisibilities on the words \(S T^2\overline{PQ}\), \(P Q R T^2\), and \(R S^2\overline{PQ}\). If \(p^2\) and \(q^2\) divide the same coordinate of \(RS\bar T^2\), the resulting bounds are
\[
 m^4<rs t^2,\quad r^4<ms t^2,\quad s^4\le mr t^2,\quad t^4\le mr s^2 .
\]
The last two give \(s^2,t^2\le mr\), and the first two then contradict each other. Lean checks the arithmetic. In the split-coordinate case the two prime squares may divide different coordinates of the primitive mixed word. The shared modulus then gives only \(m^2<rs t^2\), and this argument leaves that case open.

The construction uses distinct corner signatures.

| Row | \(a\) | \(b\) | \(c\) | \(d\) |
| --- | ---: | ---: | ---: | ---: |
| \(P\) | balanced | + | + | − |
| \(Q\) | balanced | + | − | + |
| \(R\) | + | balanced | + | + |
| \(S\) | + | − | balanced | + |
| \(T\) | + | + | − | balanced |

The arithmetic tests on the physical comparisons and on their pairwise eliminations at each prime admit positive log weights \((15,15,12,20,20)\). All five rows are different modulo conjugation. The physical sign matrix has a minor of determinant \(2\). The two corner rows keep separate Gaussian phases.

## Inverting the shared corner and the other rows

In the chosen split component modulo the balanced prime square, write \(X,Y,B,C,D\) for the phase ratios \((P^+/P^-)^2\) through \((T^+/T^-)^2\) in that order. The other evaluations in these ratios are units. The following tuples are the signed offsets after removing a common unit.

| Balanced prime | Signed offsets \((a,b,c,d)\) |
| --- | --- |
| \(p\) | \((0,-BC^2,-Y^2CD^2,-Y^2B^2C^2D)\) |
| \(q\) | \((0,-BC^2,X^2B^2C,X^2D)\) |
| \(r\) | \((-XY,0,-Y^2CD^2,X^2D)\) |
| \(s\) | \((-XY,X^2Y^2BD^2,0,X^2D)\) |
| \(t\) | \((-XY,-BC^2,X^2B^2C,0)\) |

Using both equations at \(p\) gives \(CB=Y^2D^2,\ Y^2BD=-1\). At \(q\) they give \(C=-X^2B,\ D=X^2B^3\). The two targets for the unknown phase \(C\), together with the two roots of \(-1\) giving the split evaluations, combine by CRT into one target modulo \((pq)^2\). The method only keeps targets that are squares in their original split components.

At \(r\), the relation \(d=a\) gives \(XD=-Y\), hence
\[
 r^2\mid \Re((\bar P Q\bar T)^2).
\]
Lean derives this divisibility directly from the original Gaussian words. If \(u+iv=\bar P Q\bar T\), the odd prime \(r\) cannot divide both \(u-v\) and \(u+v\), since the mixed word is primitive. Thus recover every possible \(r\) by factoring the two diagonals. Both orientations of its split generator are available. The program then solves for the remaining phase at \(p,q,r,t\) and applies the joint corner target.

A separate CRT control starts from \(P=2+i,Q=3+2i,R=4+i\). The three congruences construct \(T=3828+1165i\), then the recovered \(S\) phases construct \(S=719+174i\). All five prime norms are distinct. At the shared corner the evaluation root and phase are \(2943,654\bmod 4225\). Direct evaluation of the signed offsets gives two nonzero errors, each divisible by \((5\cdot13\cdot17)^2\). The norm of \(T\) is \(16010809\), which exceeds the necessary disk bound. This control exercises the full local construction at three prime squares.

## Recovery and real controls

For fixed \(P,Q,R\), define
\[
 A=m^2R^4,\quad B_0=r^2P^4Q^4,\quad C_0=P^4\bar Q^4R^4,\quad D_0=-\bar P^4Q^4R^4 .
\]
For \(Z=S^4,\ W=T^4,\ K=s^2,\ L=t^2\), the four signed words are
\[
 W A Z,\quad W B_0\bar Z,\quad \bar W C_0 K,\quad L D_0 Z .
\]
After fixing \(T\), the second physical equation is a homogeneous real linear equation in the coordinates of \(Z\). Its coefficients cannot both be zero. Otherwise three nonzero Gaussian rational vectors of equal lengths would sum to zero after reflecting the necessary coordinates. The angle between two vectors would then have cosine \(-1/2\) and sine \(\pm\sqrt3/2\), which is impossible for their rational normalized dot product and area. Its one projective direction determines every primitive Gaussian fourth power. Check both orientations, use the other physical equation, then check all nine squares and eight sums on the reconstructed board.

To test real branches with both directions free, use \(|Z|=1\) in the normalized chart, \(F=-\bar C_0-AZ-B_0\bar Z\), \(H=AZ-B_0\bar Z\), \(J=\Im(D_0Z)\). The first equation fixes the direction of \(W\) to \(\bar F\) up to sign. The second requires
\[
 \operatorname{Im}(\bar F H)^2-\operatorname{norm}(F)J^2=0 .
\]
Under the rational unit-circle parametrization the cleared numerator has degree eight. For each of \(R=8+3i,10+i,11+4i\) at \(P=2+i,Q=3+2i\), it is irreducible over \(\mathbb Q\) and has eight isolated real roots. The exact test reduces all zero, positivity and pairwise-collision polynomials by the irreducible factor. At the eight roots in each fibre the equations can be made to hold by the sign of \(W\), and all nine normalized entries are positive and distinct. The projective point \(Z=-1\) is separately checked. The three polynomials have modular obstructions at 31, 43 and 23, respectively. Lean checks the necessary polynomial from the physical alignment and certifies the fibre \(R=11+4i\) at 23 for all split-prime \(S\) and nonzero \(T\).

The reconstruction control takes \(G=3+2i\) and \(P=\bar G,\ Q=\bar G^3,\ R=\bar G^4,\ S=G^2,\ T=G^2\). The recovered fourth power is \(-239-28560i\). All nine entries are positive squares, with three distinct entries, and all eight sums equal \(3\cdot13^{24}\). The reduced roots are \(28321,28561,28799\). The same reduced board occurred in a four-star control; the five Gaussian words and their balanced indices here are different.

## Exhausted ranges

First fix the ordered distinct norms \(p,q\) in \(\{5,13,17,29\}\), use both orientations of each generator, and cover \(2\le\Re T\le64,\ 0<|\Im T|<\Re T\) with fresh prime norm. The diagonal inversion covers every height of \(R\), then the linear recovery covers every height of \(S\). The program examines 32,832 directed \(T\) choices and reconstructs 4,176 directed \(R\) choices. None has compatible targets at both \(p,q\).

The second construction has no independent height cutoff on any other block once \(p\) is fixed. The \(r\) diagonal gives \(r^4\le2pqt\). The \(q,s,t\) conditions give
\[
 q^4\le p^2r^3t,\quad s^4\le pqrt^2,\quad t^4\le pqrs^2 .
\]
The last pair gives \(t^2\le pqr\). Squaring the first bound on \(r\) gives \(r^7\le4(pq)^3\). Squaring the bound on \(q\) and substituting those two bounds gives \(q^4\le4p^8\). The program constructs all oriented \(Q,R\) inside these exact norm bounds. Given \(P,Q,R\), it solves the three independent \(D\) congruences at \(p,q,r\) by lifting their square roots. The lifted roots define a finite union of exact lattices for the coordinates of \(T\). The norm disk cut is complete because the determinant formulas for the basis coefficients bound their absolute values. All candidates in the disk are checked against the remaining equations before fourth-power recovery.

| \(p\) | Maximum \(q\) | Directed \(Q\) | Directed \(P,Q,R\) triples | Nonaxis \(T\) points |
| ---: | ---: | ---: | ---: | ---: |
| 5 | 35 | 6 | 0 | 0 |
| 13 | 239 | 44 | 408 | 0 |
| 17 | 408 | 74 | 1112 | 0 |
| 29 | 1189 | 186 | 5440 | 0 |

For each row of this table the respective fixed-\(p\) subfamily is exhausted at all remaining heights. Each lattice disk is intersected with the normalized chart \(0<|\Im T|<\Re T\) before the prime-norm test.

A proof of the necessary inequalities and the prime-norm argument for \(p=5\) are included in Lean. The residue and lattice enumerations for the fixed larger norms are program results. The remaining values of \(p\) and other signed profiles remain open.

~~~sh
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessFivePrimeFiveStars.py section
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessFivePrimeFiveStars.py inverse 64
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessFivePrimeFiveStars.py crt-control
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessFivePrimeFiveStars.py bounded 5 13 17 29
lake build +MagicSquareResearch.WitnessFivePrimeFiveStars
~~~
