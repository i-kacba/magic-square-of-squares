# Five split primes with three separate balanced entries

No 9/9 board was recovered. Write the centre root as \(e=pqrst\), with Gaussian generators \(P,Q,R,S,T\) of the five distinct odd split prime norms. The first signed profile, and the variant used after its exclusion, are given below. The switch affects only the second corner of the \(R\) row.

| Row | \(a\) | \(b\) | \(c=a+b\) | \(d=a-b\) |
| --- | ---: | ---: | ---: | ---: |
| \(P\) | balanced | + | + | + |
| \(Q\) | + | balanced | + | + |
| \(R\) | + | \(+\) first, \(−\) variant | balanced | + |
| \(S\) | + | + | + | − |
| \(T\) | + | + | + | + |
| Projection sign | + | + | + | − |

The variant has five distinct signatures modulo row conjugation and reduced minor \(-2\) on the last four rows. The three balanced columns and their corner/edge arrangement distinguish both profiles from the earlier five-prime one- and two-star experiments. All five generators retain their own rows.

## The first profile is impossible

Reduce the signed layout in the split component at each balanced prime square. The balanced displacement vanishes there. At \(p\), the equations give \(b=c\), and at \(q\) they give \(a=c\). At \(r\) they give \(a=-b\). Comparing the surviving conjugate Gaussian terms and cancelling the common unit gives, respectively,
\[
  p^2\mid\Im((Q\bar R)^2),\qquad
  q^2\mid\Im((R\bar P)^2),\qquad
  r^2\mid\Re((Q\bar P)^2).
\]
Each mixed Gaussian generator is primitive of odd norm, and both coordinates of its square are nonzero. The square of its norm is the sum of the squares of its squared coordinates. Thus the absolute values in the three divisibilities are strictly below \(qr,pr,pq\). This forces \(p^2<qr,\ q^2<pr,\ r^2<pq\), whose product is a contradiction. Lean derives all three divisibilities directly from the signed Gaussian words and proves the contradiction without height bounds.

## Inverting the two remaining congruences

In the variant the first divisibility becomes \(p^2\mid\Im((QR)^2)\) and the second stays \(q^2\mid\Im((R\bar P)^2)\). The edge equation at \(r\) now contains the free phase because the \(R\) row changes sign in column \(b\). For any primitive Gaussian \(x+iy\), an odd prime square divides \(2xy\) exactly when it divides \(x\) or \(y\). Lean proves this equivalence. The two congruences therefore give two explicit coordinate lines at each of the balanced corners.

The first replay fixes \(Q=5\pm4i\) of norm 41. For each oriented prime \(R\) in the normal chart \(R=x+iy,\ 2\le x\le512,\ 0<|y|<x\), factor the two coordinates of \(RQ\). Any possible \(p\) must occur to at least the second power in one of these two coordinates. Recover both ordinary conjugate generators \(P\) of every resulting split norm \(p\), with \(p\ne q,r\), and then require \(q^2\) to divide a coordinate of \(R\bar P\). The replay visits 28,642 oriented \(R\) per \(Q\), recovers 7,124 oriented \(P\) per \(Q\), and finds zero hits for the second constraint. These are program results for this box. The Lean theorem `excluded_small_41` separately excludes the entire subbox with \(P=2+i\), \(q=41\) and \(2\le\Re R\le512,\ |\Im R|<\Re R\), for all admissible \(Q,S,T\).

For a separate explicit positive-range check, fix \(P=2+i\) and \(Q=5\pm4i\), and invert both coordinate lines on \(R\). In the split components use
\[
  X=(P^+/P^-)^2,\quad Y=(Q^+/Q^-)^2,\quad Z=(R^+/R^-)^2,\quad
  U=(S^+/S^-)^4,\quad W=(T^+/T^-)^4.
\]
At \(p\) the normalized signed offsets modulo \(p^3\) are
\[
  \big(p^2\xi(Y^2 Z^2 U W-1),-YZ^2,-Z,U\big),
  \qquad \xi=(P^-)^{-4}\bmod p .
\]
They give \(a=YZ^2-Z,\ U=2YZ^2-Z\), so \(YZ=1\bmod p^2\). For \(p=5\), all nonzero fourth residues are one. This gives \(Z=1\bmod 5\) from the expression for \(U\), and the first offset vanishes modulo 125. Hence \(YZ=1\bmod 125\), strengthening the first inverse line from 25 to 125. At \(q\), the offsets are
\[
  \big(-X,q^2\zeta(X^2 U W-Z^2),-Z,U\big),
  \qquad \zeta=(Q^-)^{-4}\bmod q .
\]
They give \(b=X-Z,\ U=Z-2X\). These equations pin the fourth-power targets for \(U,W\) after taking out the indicated prime squares. The unit derivative in the scaled equation lifts the local solutions. At \(r\) the leading tuple is \((-X,X^2YU W,0,U)\), so \(U=-2X,\ W=-1/(2X^2Y)\). The replay checks both are fourth powers.

Combining the two coordinate lines by CRT for \(2\le\Re R\le4096,\ 0<|\Im R|<\Re R\), with coprime opposite-parity coordinates, gives 114 and 117 candidates for the two orientations of \(Q\). Of those, 36 and 37 have prime norm distinct from \(p,q\). Four and two survive the tests at all three fixed primes. Each of these six triples proceeds to exact two-block elimination.

The audit repeats the same coordinate box using just the two Lean prime-square congruences. For each integer \(x\) in the box it lists all \(y\) in the strict chart on the two classes \(y=-2x\) or \(y=x/2\) modulo 1681. It tests the two coordinates of \(RQ\) modulo 25 directly. Odd prime norm forces coprime coordinates of opposite parity; excluding the two fixed norms leaves 167 and 160 oriented prime \(R\) for the respective orientations of \(Q\), from 562 and 560 primitive points. The exact determinant has no rational projective root for any of the 327 triples. This gives a complete program exclusion of the whole fixed-\(P,Q\) box, regardless of the free block sizes. The audit uses neither the stronger modulus 125 nor the fourth-power residue targets.

## Rational construction and complete certificates for the selected list

Put \(Z=S^4\) and remove \(T^4\) from the signed squared words. The variant gives
\[
  (p^2Q^4R^4 Z,\ P^4q^2\bar R^4 Z,\ P^4Q^4r^2 Z,\ -P^4Q^4R^4\bar Z).
\]
With entries \(B_j\), set \(F_0=B_2-B_0-B_1,\ H_0=B_3-B_0+B_1\). The equations are \(\Im(T^4F_0)=\Im(T^4H_0)=0\), so their determinant is a homogeneous binary quadratic in the direction of \(S^4\). Include the projective axis. Recover \(T^4\) along the conjugate of the first error, whose real part is odd for an integral odd-norm fourth power. The recovery tests both orientations of each projective direction as a primitive Gaussian fourth power and checks every completed board for nine positive distinct squares and eight equal sums.

For the rational construction fix \(Q,R\), and set \(\theta=(\bar Q/Q)^2\), \(\rho=(\bar R/R)^2\), \(\eta=(\bar P/P)^2\), \(U=Z/\bar Z\). The normalized errors are
\[
 F=\rho-\eta-\theta\rho^2,\qquad H=\theta\rho^2-\eta-U^{-1}.
\]
The trial \(H=\lambda F\) gives the unit relation \(U^{-1}=V+(\lambda-1)\eta\), where \(V=(1+\lambda)\theta\rho^2-\lambda\rho\). Write \(c_0=\Re(\theta\rho)\), \(K=|V|^2=1+2(1-c_0)\lambda+2(1-c_0)\lambda^2\), \(N=1-K-(\lambda-1)^2\). The circle intersection has discriminant \(\Delta=4(\lambda-1)^2K-N^2\). The two rational seeds \(\lambda=-1,\ 2c_0-1\) come from \(\eta=\rho\). Osculation at the smooth seed leaves a single rational fourth intersection. The two circle points at each \(\lambda\) are lifted through the primitive Gaussian direction of \(P^2\). The three \((Q,R)\) pairs in the logs each yield one additional rational \(\lambda\), with no independent prime \(P\) among the resulting points.

The six selected triples have no rational determinant root. The following explicit list is certified in Lean by a nonzero leading coefficient and a nonsquare discriminant at the indicated modulus. It excludes every nonzero \(S,T\) for each row, with arbitrary heights. The exact catalogue certificates and the small subbox are checked in Lean. Enumeration of the full coordinate boxes and the 327 exact determinant tests are program results.

| \(P\) | \(Q\) | \(R\) | Modulus |
| --- | --- | --- | ---: |
| \(2+i\) | \(5+4i\) | \(1592-885i\) | 7 |
| \(2+i\) | \(5+4i\) | \(3921+1120i\) | 7 |
| \(2+i\) | \(5+4i\) | \(2885-2408i\) | 7 |
| \(2+i\) | \(5+4i\) | \(3640-2237i\) | 7 |
| \(2+i\) | \(5-4i\) | \(3032-165i\) | 23 |
| \(2+i\) | \(5-4i\) | \(1665+32i\) | 19 |

For \(R=3640-2237i\), of norm \(18253769\), both real determinant roots give nine positive distinct values. In the chart \(Z=1+iy\), the determinant is \(A+By+Cy^2\), with \(C\ne0\) and positive nonsquare discriminant. For each root, set \(W=\bar F_0\). Every signed word \(WB_j\) has the same magnitude. Its real part being nonzero forces the absolute offset to be strictly below that magnitude. Distinctness follows if all four offsets are nonzero and no two are equal up to sign. The program checks these twenty conditions by reducing the corresponding quadratic polynomials modulo \(A+By+Cy^2\) over \(\mathbb Q\). The triple survives targets at \(5,41,18253769\), but its rational lifting is impossible by the certificate at 7. The osculation for this fixed \(Q,R\) is included in the lattice log.

The positive control uses \(P=2+i,\ Q=(3-2i)^2,\ R=(3+2i)^2,\ S=3+2i,\ T=3-2i\). It recovers \(S^4=-119+120i,\ T^4=-119-120i\). Lean checks the signed offsets and all nine positive squares and all eight sums, with common sum \(1747356384186075\). It has three distinct values. The repeated numeric board agrees with the earlier one-star control because the overlapping-support Gaussian phases give the same four signed projections in both layouts.

The other signed profiles, larger coordinates, other fixed \(Q\), and further rational quartic intersections remain open.

~~~sh
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessFivePrimeThreeStars.py construct
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessFivePrimeThreeStars.py inverse 512
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessFivePrimeThreeStars.py 4096
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessFivePrimeThreeStars.py audit 4096
lake build +MagicSquareResearch.WitnessFivePrimeThreeStars
~~~
