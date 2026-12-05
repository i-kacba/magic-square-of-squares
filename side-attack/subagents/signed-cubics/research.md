# Signed cubics of a square grid

## Arithmetic rank for every rational progression

**[proved]** Let \(0<|t|<1\), and assume \(1+t\) and \(1-t\) are rational squares. On
\[
 F_t:\quad y^2=(x^2-1)(x-1-t)
\]
the points \(P=(0,\sqrt{1+t})\) and \(Q=(t,\sqrt{1-t^2})\), with positive radicals, are independent over \(\mathbb Q\). Changing either ordinate's sign preserves this conclusion. A grid therefore forces rank at least two for **each** \(t=\pm u,\pm v,\pm(u+v),\pm(u-v)\). Only one opposite pair is needed for each conclusion.

Write \(t=p/q\) in lowest terms with \(q>0\). Then \(q=e^2,\ q+p=c^2,\ q-p=b^2\) for pairwise coprime positive \(e,b,c\). Indeed \(1\pm t\) are reduced fractions of denominator \(q\). The identity \(b^2+c^2=2e^2\) and reduction modulo 8 and 3 give \(e,b,c\) odd and prime to 3, \(24\mid p\), and \(q>|p|\ge24\). Put \(A=2q,\ B=2q+p,\ D=\max(A,B),\ U=\log(D/|p|)\). The integral abscissa coordinate is \(z=q(x+1)\), with equation \(Y^2=z(z-A)(z-B)\).

**[proved]** The rational torsion is exactly the four points of order dividing two. At 3 the minimal equation has nonsplit multiplicative reduction, since the special fiber is \(Y^2=z(z-2q)^2\) and \(2q\) is a nonsquare modulo 3. Its component group has at most two rational elements, its nonsingular reduction has four, and its formal group over \(3\mathbb Z_3\) is torsion-free. Thus rational torsion has 2-power order. Only the largest real root can be halved, by the square-difference criterion for full rational 2-torsion. For \(t<0\) one required difference in normalized coordinates is 2. For \(t>0\) one is \(t\), and \(t\) cannot be a rational square by Fermat's right-triangle theorem: the legs \(\sqrt{1+t}\pm\sqrt{1-t}\) and hypotenuse 2 give area \(t\). This proves the claim. In particular every marked point of the six with nonzero ordinate has infinite order.

**[proved]** Use \(\widehat h=\frac12\lim 4^{-n}h(z(2^nR))\). For reduced \(z=N/H\), the unreduced duplication pair is
\[
 (F,G)=((N^2-ABH^2)^2,\;4NH(N-AH)(N-BH)).
\]
On the unbounded real component \(z\ge D\), the log numerator after duplication equals
\[
 4\log N+2\log(1-AB/z^2)-\log\gcd(F,G),\qquad
 -U\le\log(1-AB/z^2)\le0 .
\]
Thus if every duplication has gcd one, \(\frac12\log N-U/3\le\widehat h(R)\le\frac12\log N\). An initial gcd \(g\) with all later gcds one subtracts \(\log(g)/8\) from both endpoints. These statements also hold by continuity at infinity with homogeneous coordinates.

For \(2P,2Q\) the abscissae in reduced form are
\[
 \frac{(3q+2p)^2}{4(q+p)},\qquad
 \frac{(3q^2-p^2)^2}{4q(q^2-p^2)} .
\]
Both reduce nonsingularly at every bad prime. At odd primes dividing \(q\) or \(B\) the colliding root is zero and their numerators are units. At odd primes dividing \(p\) neither lies over the colliding root \(2q\): subtract \(2q\) times the denominators and reduce to \(q^2,q^4\), respectively. At 2 both reduce to infinity. The nonsingular subgroup is closed under doubling, and at its points \(F,G\) have no common reduction. At odd bad primes this follows from the displayed duplication forms by testing the colliding root; at 2 the singular abscissa is 0 and \(F\) is a unit whenever the reduced numerator is odd. Consequently
\[
 \widehat h(P)\ge\tfrac14\log q-U/12,\qquad
 \widehat h(Q)\ge\tfrac12\log q+\tfrac14\log2-U/12 .
\]

Addition gives the two reduced abscissae
\[
 z(P\pm Q)=q\,(2e\pm b)^2/(e\pm b)^2.
\]
Indeed their normalized slopes have absolute values \(\sqrt{1+t}/|1\pm\sqrt{1-t}|\). Coprimality follows from \(\gcd(e,b)=1\). Away from primes dividing \(q\), the original points \(P,Q\) are nonsingular at all bad primes, including 2, so the first gcd for \(P\pm Q\) is supported on \(q\). At each odd \(\ell\mid q\), their numerator has valuation \(v_\ell(q)\), denominator valuation zero, and \(v_\ell(F)=2v_\ell(q)\le v_\ell(G)\). The first gcd is therefore \(q^2\). Their doubles are nonsingular everywhere as sums of \(2P,2Q\). Both sums have nonzero ordinate: if the abscissa on the unbounded component were a root, its normalized value \(1+(\sqrt{1+t}/(1\pm\sqrt{1-t}))^2\) would force \(t>0\) to be a square.

Polarizing the two height intervals yields
\[
 |\langle P,Q\rangle|\le \tfrac14\log(3+2\sqrt2)+U/12 .
\]
Here \((2e+b)/(2e-b)<(2+\sqrt2)/(2-\sqrt2)=3+2\sqrt2\). Since \(U\le\log(q/8)\), both diagonal entries exceed the absolute off-diagonal by at least
\[
 \frac1{12}\log\frac{64q}{(3+2\sqrt2)^3}>0 .
\]
This proves independence for every admissible specialization.

## Local height bound for arbitrary rational points

**[proved]** On the same curve take
\[
 M=\operatorname{lcm}\bigl(12,\{2v_\ell(ABp):\ell\text{ odd},\ \ell\mid ABp\}\bigr).
\]
Every nontorsion \(R\in F_t(\mathbb Q)\) satisfies
\[
 \widehat h(R)\ \ge\ \frac{\log(Dp^2)}{6M^2}.
\]
The integral model is minimal. At odd bad primes \(c_4=16(A^2-AB+B^2)\) is a unit and the multiplicative fiber is \(I_{2v_\ell(ABp)}\). At 2 its valuation is 6. A smaller integral model would have \(v_2(c_4)=2\), impossible since \(c_4=b_2^2-24b_4\) and \(b_2\) is odd or divisible by 4. Reduction at 2 is additive and its Tamagawa number divides 12. Thus \(MR\) is in the nonsingular subgroup at all finite places and on the unbounded real component. Its numerator is at least \(D\); applying the preceding height inequality and dividing by \(M^2\) gives the bound. The factor \(M\) can grow.

**[proved]** For height computation even when the primitive conic conditions fail, the gcd at each step divides the homogeneous resultant \(K=256[A B(A-B)]^4\). This follows by the resultant identity on whichever of \(N,H\) is a unit locally. For any positive integer \(A\ne B>0\), after \(k\ge1\) doublings of a nontorsion point with reduced numerator \(N_k\),
\[
 \frac{\frac12\log N_k-(\log K+2\log(D/|A-B|))/6}{4^k}
 \le\widehat h(R)\le \frac{\log N_k}{2\cdot4^k}.
\]
This computes the heights of any six specified rational points with certified error. The binary mode in [heights.py](heights.py) uses integer bit lengths and rational arithmetic for outward bounds in units of \(\log 2\).

## Enumeration and the Frey check

**[proved]** For a row with middle entry \(w=m+ia\), the three differences at abscissa \(w\) on \(y^2=x(x-b)(x+b)\) are \(w,w-b,w+b\). They are all squares, so either sign of the point is a double. A nonvertical line through the three distinct row abscissae would have rational slope \(s\) with \(s^2=\sum_i(m+ia)=3e^2\), by the quadratic coefficient of the intersection cubic. This excludes every signing of such a line. The claimed numerical proximity to the congruent-number height bound is not used as a uniform assertion.

**[computed]** [census.py](census.py) and [census.tsv](census.tsv) enumerate *all abscissae of the stated matching construction*. Each signed entry is a coefficient vector \((\pm1,i,j)\). Enumerate three distinct vectors \(r_k\) from these 18. The first matching factor forces \(z\in r_1+S\), where \(S\) is the set of 18 vectors. Keep \(z\) when the other two differences are in \(S\) and their three signs multiply to the curve sign. Each nonbranch abscissa gives two ordinates; additionally there are the three branch points and infinity. Reflection \((z,r_k)\mapsto(-z,-r_k)\) exchanges the exterior signs, so it suffices to tabulate monic cubics. Under signed permutations of \(a,b\), the orbit counts for \(0,1,2,3,4,6\) abscissae are \(50,22,30,10,16,4\). The corresponding raw monic counts are \(324,114,216,42,96,24\), totaling \(\binom{18}3=816\). Some distinct orbits become isomorphic by translation.

**[proved]** Translating each of the four maximal representatives in the census and dividing the coordinates by \(m=e^2,e^3\) gives \(F_t\) for \(t=\pm u,\pm v\). The six abscissae are \(0,t,s,-s,t+s,t-s\), where \(s\) is the other axis. In the ordering \(x-1,x+1,x-1-t\), the Kummer class is always \((-1,1,-1)\), so differences are doubles. The ordinate at \(x=s\) squares to \((1-s)(1+s)(1+t-s)\).

For every other cubic an exact parameterization is obtained by translating \(r_1\) to zero. Write \(h=r_2-r_1,\ \lambda=(r_3-r_1)/h\); the curve is the \(h\)-twist of the Legendre curve with parameter \(\lambda\), after square normalization by \(m\). If the roots have the same sign, \(\lambda\) depends on \(a/b\) and is constant precisely for collinear roots. These collinear triples are arithmetic progressions with nonsquare generic step \(d\), giving the twist \(y^2=x^3-d^2x\). The line \(d=0\) is generically unramified in the square-root cover. For mixed signs choose the same-sign pair for \(r_1,r_2\). If the offset parts of \(r_1-r_3,r_2-r_3\) are proportional, the normalized coefficients depend on one linear form in \(u,v\); otherwise they require both parameters in this presentation. The TSV records the dependence for each representative. A four-root signed quartic cannot have constant generic \(j\): a constant cross-ratio of four distinct linear forms forces the four coefficient vectors collinear by unique factorization, and no such line contains four signed entries.

For the Frey model with distinct nonzero absolute offsets \(d,d'\), put \(V_d=\sqrt{m^2-d^2}=x_{+d}x_{-d}\). At \(Z=m^2\) all three root differences are squares, hence the point is a double. One choice of half, with compatible ordinate signs, has
\[
 Z_{\rm half}=(m+V_d)(m+V_{d'})
 =\left(\frac{(x_{+d}+x_{-d})(x_{+d'}+x_{-d'})}{2}\right)^2.
\]
Rescaling this particular Frey curve by \(d^2,d^3\) leaves only \(d'/d\).

## Generic independence and the exact conic rank

**[proved]** Over the generic normalized surface field adjoin the square roots of the eight distinct nonconstant forms \(1+iu+jv\) to \(\mathbb Q(u,v)\). Their simple zero divisors give independent squareclasses. The six marked ordinates have distinct sign characters. Writing \([i,j]\) for a radical, their supports are respectively
\[
 \{[1,0]\},\ \{[-1,0],[1,0]\},\
 \{[0,-1],[0,1],[1,-1]\},\ \{[0,-1],[0,1],[1,1]\},
\]
\[
 \{[-1,-1],[1,1],[0,-1]\},\
 \{[-1,1],[1,-1],[0,1]\}.
\]
Use \(u=t,\ v=ht+k\) with independent constants \(h,k\) and \(\deg(t)=1\). The normalized geometric height Gram is \(\operatorname{diag}(1/4,1/2,1/2,1/2,1/2,1/2)\). Indeed in duplication use \(A=2,B=2+t,z=1+x\). At the two finite bad values \(0,-2\) every marked point avoids the colliding root, so no finite cancellation occurs initially or subsequently. For \(x=0\) the first doubled numerator has degree 2; for each other marked \(x\) it has degree 4. In all cases the new numerator degree exceeds the denominator degree by at least one, so thereafter its degree quadruples. The invariant height pairing vanishes between distinct sign characters. Consequently there is no nonzero integral combination of these six equal to torsion. The marked subgroup together with the three rational branch points is \(\mathbb Z^6\oplus(\mathbb Z/2)^2\); the only branch-point relation beyond order two is the sum of all three being zero.

**[proved]** Over \(K=\mathbb Q(t)(\sqrt{1+t},\sqrt{1-t})\), the arithmetic generic rank of \(F_t\) is **exactly two**. Decompose the rational Mordell–Weil representation into the four twists \(1,1+t,1-t,1-t^2\). For the untwisted surface the fibers are \(I_2,I_2,I_2^*\) at \(0,-2,\infty\). The rational elliptic surface has geometric rank zero by Shioda–Tate. For either linear twist they are \(I_2\) at \(0,-2,\infty\) and \(I_0^*\) at the simple zero of the twist. Again the surface has \(\chi=1\) and Picard rank 10, giving geometric rank one. On the \(1+t\) character the section at zero realizes that rank. For the \(1-t\) character the section at \(x=2\) has \(y=\sqrt{3}\sqrt{1-t}\). It has positive degree height by the same duplication argument as the section at zero. Conjugation of \(\sqrt3\) negates it, so this one-dimensional character space on the twist has arithmetic rank zero.

For the last twist put \(d=1-t^2\), with roots \(0,2d,(2+t)d\). Full 2-descent embeds \(E/\!2E\) in triples of squareclasses of product one. In the UFD \(\mathbb Z[t]\), an odd valuation in coordinate \(i\) must divide some difference \(e_i-e_j\). Negative valuations away from these differences occur equally in all three coordinates and thus are even. Encode the factors \((-1,2,t-1,t+1,t,t+2)\) by bit masks. The first coordinate excludes \(t\), the second excludes \(t+2\), and the third excludes 2. Initially there are 512 possible triples. At \(t=\pm1\), over the local Laurent-series field the Kummer image consists of the four torsion classes. Indeed, if \(z\) has nonpositive valuation the three leading terms agree and are squares. If \(v(z)>0\), the three roots have distinct linear coefficients. The odd-parity condition forces \(z\) to agree to first order with one root; the other two differences then have the same local squareclasses as at that root, determining the third. [descent.py](descent.py) checks exact leading coefficients over \(\mathbb Q\). The first fiber leaves 32 candidates and the second leaves eight, exactly the four torsion classes and their translates by the point at \(x=t\) in the normalized model. Hence this twist has rank one. The independent computation [conic_rank.py](conic_rank.py) yields \(L(T)=1-2T+50T^3-625T^4\) for this last twist over \(\mathbb F_5(t)\), with a simple zero at \(T=1/5\); the characteristic-zero proof uses only the 2-descent above.

## Specialization and the obstruction

**[computed]** For Bremner's given signs \(a=-41496,b=138600\), four marked abscissae \(0,b,-b,a+b\) in the original coordinates survive on \(F_{a/m}\). Their respective canonical heights lie in \((3.113,3.139),(4.597,4.623),(5.098,5.124),(4.529,4.556)\). The exact rational lower bound on the Gram diagonal-dominance margin is \((1127/1024)\log 2\). The four siblings in the order \(a,-a,b,-b\) have respectively \(4,2,2,3\) independent surviving points via the same test. The \(a\)-parameters are outside the rational conic since \(m-a\) is nonsquare. The \(b\)-parameters are admissible, so \(F_{-b/m}\) gives a genuine arithmetic rank jump on the conic.

**[proved, computed]** A finite congruence condition on a full grid forces **all four ranks at least six**, a jump of at least four on every conic family. [rank_sieve.tsv](rank_sieve.tsv) specifies residues of \(u,v\) and of one consistent signing of the nine normalized roots at ten primes. On each sibling and at each of its six selected primes \(\ell\), [rank_sieve.py](rank_sieve.py) reduces the marked points, multiplies by \(\#F_t(\mathbb F_\ell)/3\), and encodes the resulting \(0,T,-T\) as \(0,1,2\). The six rows are independent over \(\mathbb F_3\). Consequently the six global classes are independent modulo 3; rational 3-torsion is absent. Negating individual global radicals merely negates some marked points and preserves independence. The specified local residue conditions admit smooth local lifts by Hensel at each prime, since the radicands are nonzero. The calculation asserts no global grid satisfying them.

**[proved]** The generic descent bounds use the four specified divisors of the parameter line. In a rational specialization their integer values can have varying prime supports. The point construction supplies lower bounds; a parity constraint together with such bounds supplies no contradiction or rank ceiling. A root-number argument would in particular need to distinguish the \(2^\infty\)-Selmer parity from a Mordell–Weil parity assertion. No uniform upper bound for the specialized ranks, required congruence condition for all grids, or nonexistence proof was obtained.

The standard reduction, halving, and height facts used above are treated in Silverman's *The Arithmetic of Elliptic Curves* and *Advanced Topics in the Arithmetic of Elliptic Curves*. The rational elliptic surface rank calculation uses the Shioda–Tate formula. [Arithmetic](https://doi.org/10.1007/978-0-387-09494-6) · [Advanced Topics](https://doi.org/10.1007/978-1-4612-0851-8) · [Shioda, On the Mordell-Weil lattices](https://doi.org/10.5047/AGTMP.1990.07.0211)
