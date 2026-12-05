# Six independent split primes with both corners doubled

Write the centre root as \(e=pqrstu\), with six distinct split prime norms. The physical directions are \(a,b,c=a+b,d=a-b\), and the projection signs are \((+,+,+,-)\). Put \(P,Q\) in the \(a\) column, \(R,S\) in the \(b\) column, \(T\) in \(c\), and \(U\) in \(d\). The balanced multiplicities \((2,2,1,1)\) distinguish the family from the five-row records independent of physical symmetry and conjugation.

## The all-positive cycle and a different orientation

Let \(m=pq,n=rs\). When all extreme signs are positive, the two \(a\)-corner congruences both test the imaginary coordinate of \((T\overline{RS})^2\). Their combined modulus is \(m^2\), giving \(m^2<nt\). The other corner similarly gives \(n^2<mt\). At the \(c\) edge, the relation \(a=-b\) makes \(t^2\) divide the real coordinate of \((PQ\overline{RS})^2\), which gives \(t^2<mn\). These strict bounds follow from the nonzero coordinates of the primitive mixed words. Multiplying the first two gives the opposite inequality. Lean checks the arithmetic contradiction.

The construction uses the following signed profile.

| Row | \(a\) | \(b\) | \(c\) | \(d\) |
| --- | ---: | ---: | ---: | ---: |
| \(P\) | balanced | + | − | + |
| \(Q\) | balanced | + | − | − |
| \(R\) | + | balanced | − | + |
| \(S\) | + | balanced | − | − |
| \(T\) | + | − | balanced | + |
| \(U\) | + | + | + | balanced |

All six signatures are distinct modulo conjugation. The minor on \(P,Q,R,U\) is \(6\). The vector \((241,257,233,269,61409,61417)\) of distinct split primes satisfies the 35 tested norm inequalities. These inequalities come from the physical comparisons, their pairwise monomial eliminations within a row, and intersections of identical congruences within each doubled corner. This provides a concrete check that this set of inequalities leaves the orientation open.

A combined modulus must keep track of the possible distribution of the prime squares. If \(m=pq\) and \(m^2\) divides an imaginary coordinate \(2xy\) of a squared primitive mixed word, then \(m^2\le |2xy|\). One may strengthen this to \(m^4\le x^2+y^2\) when the two prime squares divide the same coordinate of the mixed word. The coprime coordinates \(25,338\) give a kernel-checked example of the split-coordinate case for \(m=65\). The previous five-star report now states its stronger exclusion only for the same-coordinate branches.

## Two corner modules and finite recovery

In the chosen split component modulo the balanced prime square, write \(X,Y,Z,W,E,F\) for the phase ratios \((P^+/P^-)^2\) through \((U^+/U^-)^2\). Put \(\alpha=XY,\ \beta=ZW\). Remove the common unit in the four offsets. At the doubled corners the tuples are

| Prime | Signed offsets \((a,b,c,d)\) |
| --- | --- |
| \(p\) | \((0,-\beta E^2,EF^2,Y^2W^2F)\) |
| \(q\) | \((0,-\beta E^2,EF^2,-X^2Z^2E^2F)\) |
| \(r\) | \((-\alpha,0,EF^2,Y^2W^2F)\) |
| \(s\) | \((-\alpha,0,EF^2,-X^2Z^2E^2F)\) |

Thus the first corner has \(F^2=-\beta E\) at both primes. At \(p\) the second equation gives \(F^3=\beta Y^2W^2\), while at \(q\) it gives \(F=-\beta/(X^2Z^2)\). The second corner has \(EF^2=-\alpha\). At \(r\) it gives \(F=-\alpha/(Y^2W^2)\), and at \(s\) it gives \(F^3=\alpha X^2Z^2\). Lean checks the two cubic eliminations from the normalized equations.

Solve the unit equation in each row and lift every simple root to the prime square. The cube derivative is a unit at every split prime. Keep both phases \(E,F\) only when each is itself a square in the split component. The pair \(p,q\) then yields evaluation and phase targets modulo \(m^2\), and \(r,s\) yields independent targets modulo \(n^2\). Taking the two square roots of each prescribed phase gives linear coordinate forms for \(T,U\). The lattice procedure intersects all forms from both corner modules, including independent sign choices at the underlying primes.

At \(t\), the \(a,b\) comparison is \(\alpha\beta F^2=1\). At \(u\) it is \(\alpha=\beta E^2\). From the signed words Lean derives the imaginary-coordinate divisibilities on the squares of \(P Q R S U^2\) and \(P Q\bar R\bar S\bar T^2\). In the prime-norm family these mixed words are primitive, by coprimality of the five Gaussian prime-power factors' norms. The odd prime square therefore divides one coordinate of the mixed word, giving
\[
 t^4\le mnu^2,\qquad u^4\le mnt^2 .
\]
Taking the larger squared norm on the left gives \(t^2,u^2\le mn\). The two lattice disks can therefore be exhausted without a height cutoff on \(T,U\). A basis determinant bounds both coordinates of the coefficient vector, and the program checks the exact norm inside that coefficient box.

For all ordered choices of four distinct norms in \(\{5,13,17,29,37\}\), with both normalized orientations of every generator, the program visits all 1920 fixed quadruples. It finds 992 with all four prime-square systems solvable, giving 2016 joint branches of the two corner modules. Neither disk has a nonaxis point in any of these branches. This is a finite program exclusion covering arbitrary heights of the last two blocks for that set of fixed norms.

For a separate local control, fix \(P=2+i,Q=3+2i,R=4+i,S=5+2i\). From the modules construct \(T=100421-14070i,\ U=97961+49836i\), with distinct prime norms \(10282342141,\ 12079984417\). The modulus, split root and two phase targets are \((4225,2943,311,974)\) and \((243049,161513,74186,177852)\). Lean checks that both physical offset errors are nonzero and divisible by the product of those moduli. Both blocks exceed the necessary disk limits.

## Exact simultaneous recovery on the rational section

After fixing the first four blocks let \(A=m^2R^4S^4,\ B=n^2P^4Q^4,\ C=(\overline{PQRS})^4,\ D=-P^4\bar Q^4R^4\bar S^4\). In the normalized \(T,U\) chart \(z,w\) on the unit circle, the offsets are imaginary parts of \(Azw,\ B\bar z w,\ Cw,\ Dz\). Put \(F_0=C-Az-B\bar z,\ H=Az-B\bar z,\ J=\Im(Dz)\). The first equation makes \(w\) parallel to \(\bar F_0\). For rational phases \(F_0\) is nonzero. Its vanishing would make three equal-length Gaussian rational vectors sum to zero and force a nonrational normalized area. The second equation gives
\[
 \operatorname{Im}(\bar F_0H)^2-\operatorname{norm}(F_0)J^2=0 .
\]
Lean checks the necessary homogeneous equation from the signed alignment. The unit-circle parameter \(z=(1-v^2+2iv)/(1+v^2)\) gives a polynomial of degree at most eight. Exact factorization supplies every rational finite parameter of a nonzero polynomial, and the reconstruction includes the missing point \(z=-1\). Recover a primitive Gaussian fourth power \(T^4\), taking the correct orientation of the projective phase. Recover both signs of the fourth power \(U^4\) from \(\bar F_0\), then check both original equations, each of the nine integer square roots and all eight sums.

Three sections with \(P=2+i,Q=3+2i,R=4+i\) and \(S=5+2i,\ 5-2i,\ 6+i\) have irreducible degree-eight polynomials and eight distinct real noncolliding points each. Exact root isolation and polynomial remainders certify positivity and absence of collisions for those real normalized entries. The sign of \(w\) enforces the second equation. There is no rational phase in any of the three sections. The program finds modular obstructions at 19, 79 and 59, respectively. Lean checks the certificate modulo 19 for the first quadruple for arbitrary split-prime \(T\) and nonzero \(U\).

The exact reconstruction control uses \(G=3+2i\) and its powers with signed exponents \((-1,2,-1,1,2,-2)\), where a negative exponent means the corresponding conjugate power. It recovers \(T^4=-239-28560i\) and \(U^4=-239+28560i\). The board has nine positive squares, with three distinct root values, and all eight sums equal \(3\cdot13^{18}\). The reduced roots are \(1207,2197,2863\). The overlapping prime support makes this a reconstruction control.

~~~sh
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessSixPrimeDoubledCorners.py section
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessSixPrimeDoubledCorners.py crt
lake build +MagicSquareResearch.WitnessSixPrimeDoubledCorners
~~~
