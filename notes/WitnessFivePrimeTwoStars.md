# Five squarefree primes with a balanced corner and edge

No 9/9 board was recovered. Take a centre root \(e=pqrst\) with five distinct odd split primes and Gaussian generators \(P,Q,R,S,T\). The signed layout in physical order \((a,b,c,d)=(a,b,a+b,a-b)\) is

| Generator | \(a\) | \(b\) | \(c\) | \(d\) |
| --- | ---: | ---: | ---: | ---: |
| \(P\) | balanced | + | + | + |
| \(Q\) | + | + | balanced | + |
| \(R\) | + | + | + | − |
| \(S\) | + | − | + | + |
| \(T\) | + | + | + | + |
| Projection sign | + | + | + | − |

The rows other than \(P\) give a reduced minor of determinant \(-4\), and all five signatures are distinct modulo sign. Lean verifies these finite facts. The previous all-extreme five-prime experiment groups equal rows. The previous five-prime one-star experiment has one balanced entry. The count of balanced entries and their physical corner or edge positions are invariant under the allowed switches and relabeling.

## Both sources of congruences

The balanced columns give \(p^2\mid a\), \(q^2\mid c\). For the split evaluations at \(p\) or \(q\), use the plus root of \(-1\) that kills the corresponding balanced generator modulo its own prime. Write \(U=(S^+/S^-)^4\), \(W=(T^+/T^-)^4\), \(K=(R^+/R^-)^4\) in the respective local component.

At \(p\), set \(X=(Q^+/Q^-)^2\). Removing a common unit gives normalized signed offsets \((0,-U,-X,K)\bmod p^2\). Hence \(U=X=K\bmod p^2\). Lean expresses the condition on fixed blocks as \(p^2\mid\Im(R^4\bar Q^2)\). The primitive Gaussian integer \(R^2\bar Q=x+iy\) has coprime nonzero coordinates and norm \(r^2q\). Since \(p^2\mid2xy\), one coordinate is divisible by \(p^2\), giving the analytic bound \(p^4<r^2q\). Modulo \(p^3\), put \(\tau_p=(K-X)/p^2\bmod p\) and \(\xi=(P^-)^{-4}\bmod p\). The corner now has \(a=p^2\xi(X^2KUW-1)\) after normalization. The required targets are
\[
  U=(K+X)/2\bmod p^3,\qquad
  W=(1+\tau_p/(2\xi))/X^4\bmod p.
\]
At \(p=5\), all nonzero fourth residues are 1, so \(K=X\bmod125\) is necessary.

At \(q\), set \(Y=(P^+/P^-)^2\). The normalized offsets modulo \(q^2\) are \((-Y,-U,0,K)\), forcing \(U=-Y,\ K=-2Y\bmod q^2\). In particular \(K=2U\), so 2 must be a fourth power modulo \(q\). Lean derives both phase identities at \(q^2\) from the physical layout and exhausts the split primes \(q<73\), excluding this entire range. For \(\tau_q=(K+2Y)/q^2\bmod q\) and \(\zeta=(Q^-)^{-4}\bmod q\), the edge is \(c=q^2\zeta(Y^2KUW-1)\bmod q^3\). The targets are
\[
 U=Y+K\bmod q^3,\qquad W=(1-\tau_q/\zeta)/(Y^2 K U)\bmod q.
\]
Both systems have unit Jacobian after the known powers of the balanced prime are removed. A nonzero fourth-power target modulo the odd prime lifts to a fourth-power unit. At \(r\), set \(Y=(P^+/P^-)^2,\ X=(Q^+/Q^-)^2\) in the component killing \(R\). The replay tests \(U=X-Y,\ W=(Y-U)/(Y^2X^2U)\bmod r\).

## Constructive intersection and exact lifting

Put \(Z=S^4\) and remove \(T^4\) from the signed squared words. The resulting strip is
\[
 (p^2Q^4R^4 Z,\ P^4Q^4R^4\bar Z,\ P^4q^2R^4 Z,\
    -P^4Q^4\bar R^4 Z).
\]
Call its entries \(B_j\). With \(F_0=B_2-B_0-B_1,\ H_0=B_3-B_0+B_1\) the equations are
\(\Im(T^4F_0)=\Im(T^4H_0)=0\).
The determinant is a homogeneous quadratic in the direction of \(Z\). Each rational root fixes a Gaussian primitive direction. The line for \(T^4\) is the conjugate of the first error, which is nonzero because its real part is odd at an odd-norm integral fourth power. The recovery tests both signs of each primitive direction and extracts exact Gaussian fourth roots, with no free-norm limit. A completed grid is tested for nine positive distinct squares and all eight sums.

Divide the strip by \(P^4Q^4R^4\bar Z\). Use \(U=Z/\bar Z\), \(\eta=(\bar P/P)^2\), \(\theta=(\bar Q/Q)^2\), \(\nu=-(\bar R/R)^4\). Then \(F=(\theta-\eta)U-1\) and \(H=(\nu-\eta)U+1\). Neither error vanishes at rational unit phases, since a rational unit complex number cannot have real part \(1/2\). Writing \(H=\lambda F\) gives
\[
 |\nu-\eta-\lambda(\theta-\eta)|^2=(1+\lambda)^2,\qquad |\nu|=1.
\]
After rotation by \(\bar\eta\), this has the quartic circle discriminant proved in WitnessFivePrimeGrouped. The new relative phase is \(n=\theta/\eta=((\bar Q/Q)(P/\bar P))^2\). Its chord length \(|1-n|\) is rational. The tangent at \(\lambda=1\) yields \(\nu=-\theta\). The rotated phase values \(1,n\) give four more rational seeds. For each fixed pair the replay uses four quadratic osculations and four two-seed intersections, giving eight further rational parameters and 25 rational circle points counted at their parameters. All points from these constructions fail the fourth-power norm test for \(R\) at the three fixed pairs.

The positive control uses \(P=2+i,\ Q=(3+2i)^2,\ R=S=3+2i,\ T=(3-2i)^4\). The line construction recovers \(S^4=-119+120i,\ T^4=-815616479-13651680i\) exactly. Lean verifies the tangent identity, all nine positive squares and all eight sums. The common sum is \(49906245688738488075\). The control shares prime support among four blocks and has three distinct values.

## Both congruences in the search

The fixed pairs are \((2+i,8+5i)\), \((2+i,8-5i)\), and \((6+i,8+3i)\), of norm pairs \((5,89),(5,89),(37,73)\). Each first passes the necessary fourth-power tests at the fixed primes. Use the fixed target for the fourth power of \(R^+/R^-\) at \(p^3\) for \(p=5\), at \(p^2\) for \(p=37\), and at \(q^2\) in all cases. Lift the four distinct unit roots at each prime to the indicated modulus. If \(R=x+iy\), a root \(u\) is equivalent to
\[
 (u-1)x=i_0(u+1)y,
\]
where \(i_0\) is the chosen modular root of \(-1\). Lean verifies the algebraic equivalence. The program uses a direct or reciprocal chart according to which coefficient is a unit. It combines the two prime-power linear relations by CRT before testing \(R\) or its norm.

The coordinate range is \(2\le x\le8192,\ 0<|y|<x\), coprime opposite-parity coordinates, with both signs of \(y\). The selected norm must be prime and distinct from \(p,q\). The counts are exact program results.

| Fixed pair by norms and sign of \(Q\) | Primitive CRT directions | Prime norms | Survive \(p^3,q^3\) | Also survive at \(r\) |
| --- | ---: | ---: | ---: | ---: |
| \((5,89),+\) | 370 | 102 | 28 | 2 |
| \((5,89),-\) | 325 | 82 | 22 | 1 |
| \((37,73),+\) | 65 | 13 | 2 | 0 |

All three final triples were tested by exact determinant recovery and none has a rational direction. The kernel checks a nonsquare discriminant and a nonzero leading coefficient for each member of this complete explicit list. This excludes every nonzero \(S,T\) for the list without a height limit. The completeness of the CRT box and the survivor counts are program results.

| \(P\) | \(Q\) | \(R\) | Certificate modulus |
| --- | --- | --- | ---: |
| \(2+i\) | \(8+5i\) | \(7747-4540i\) | 47 |
| \(2+i\) | \(8+5i\) | \(7531+116i\) | 11 |
| \(2+i\) | \(8-5i\) | \(7741-2926i\) | 7 |

All three listed triples have two real, positive, noncolliding directions according to exact polynomial reduction modulo the irreducible real determinant quadratic. Each fails at least one of the tested external moduli. For \(R=7747-4540i\), the program finds simultaneous fourth-power directions at \(256,3,13,17,19\), and rejects them at 7 and several further moduli. Its certificate at 47 excludes even a rational direction. The real and residue tests are recorded in the search log.

Other signed profiles, fixed primes outside the three pairs, coordinates outside the CRT box, and additional rational quartic intersections remain open.

~~~sh
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessFivePrimeTwoStars.py construct
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessFivePrimeTwoStars.py 8192
lake build +MagicSquareResearch.WitnessFivePrimeTwoStars
~~~
