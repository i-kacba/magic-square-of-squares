# Five squarefree primes with two grouped rows

No 9/9 board was recovered. Write the centre root as \(e=pqrst\). The two equal extreme rows at \(p,q\) give a single Gaussian block \(A=P Q\) of norm \(pq\). When the rows are global complements, conjugate the generator of one before multiplication. The column factor obeys \((PQ)^2=P^2Q^2\) and its conjugate obeys the corresponding identity, so expanding the composite block recovers the original five-factor words. Distinct odd prime norms make the product primitive.

The selected grouped profile is rank four and belongs to class 0 of the all-unit catalogue. The physical displacements are \((a,b,c,d)=(a,b,a+b,a-b)\).

| Row | \(a\) | \(b\) | \(c\) | \(d\) |
| --- | ---: | ---: | ---: | ---: |
| \(A=PQ\) | + | + | + | − |
| \(B\) | + | + | − | + |
| \(C\) | + | − | + | + |
| \(D\) | + | + | + | + |
| Projection sign | + | + | + | − |

The three column differences have determinant of magnitude 8. The earlier all-unit catalogue and fixed-prime arguments give this switching class. The composite searches in WitnessResidualFourBlock and BinaryLastComposite concern balanced columns or fewer independent rows. The single-star rank-four replay fixes prime norm blocks. This replay treats one signed all-extreme class with a double-prime primitive norm.

## Grouped-prime obstruction and surviving support

Reduce in a split component at \(p\mid\operatorname{norm}(A)\) killing \(A\). Let \(V=(B^+/B^-)^4,\ U=(C^+/C^-)^4,\ W=(D^+/D^-)^4\). The four normalized signed offsets, after a common unit is removed, are
\[
 (-1,-U,-V,-VUW)\pmod p.
\]
Thus \(V=1+U\) and \(VUW=1-U\). At \(p=5,13,17\) none of the nonzero fourth residues has its successor also a nonzero fourth residue. Lean derives the first relation from the original Gaussian words and checks all residues for these three primes in the kernel. The theorem covers either grouped prime, all heights and all free norms subject to the stated distinct prime hypotheses. In particular it excludes both initial norms 65 and 221 for this signed profile.

The selection moved to \(p=29,q=61\), with \(A=37\pm20i\) or \(40\pm13i\). These are both nonassociate primitive decompositions and their conjugates. The initial charts at 65 and 221 have absolute coordinate pairs \((7,4),(8,1)\) and \((11,10),(14,5)\) respectively. Lean checks the normalized charts. The first-block test at each grouped prime uses the pinned \(V\) and the targets \(U=V-1,\ W=(1-U)/(VU)\). At the prime norm \(r\) of \(B\), evaluate in the component killing \(B\) and set \(X=(A^+/A^-)^4\). The normalized offsets are \((-1,-U,XUW,X)\), so \(U=X+1\) and \(W=-(1+U)/(XU)\). Both systems have unit Jacobian on the nonzero targets. Hensel lifts the targets and their fourth roots at each fixed prime.

For example, \(A=40-13i\) and \(B=44+19i\), of norm 2297, have targets
\[
 (p,V,U,W)=(29,24,23,7),\quad (61,16,15,34),
 \qquad (r,X,U,W)=(2297,2142,2143,896).
\]
Their real determinant section has positive distinct values. The separate example \(A=37-20i,\ B=90+19i\) of norm 8461 also has a noncolliding real section and survives at the three fixed primes. Its coefficients modulo 43 are \((12,12,33)\), with a nonsquare discriminant. These statements about real sections follow from the exact program test of zeros and equality of signed offsets at the two irreducible real roots.

## Constructive quartic

Fix \(A\). Put \(Z=C^4\) and remove \(D^4\) from the four signed squared words. The remaining Gaussian words are
\[
 (A^4B^4Z,\ A^4B^4\bar Z,\ A^4\bar B^4Z,\ -\bar A^4B^4Z).
\]
Divide by \(A^4B^4\bar Z\), and set \(U=Z/\bar Z\), \(\mu=(\bar B/B)^4\), \(\nu=-(\bar A/A)^4\). The normalized error words are \(F=(\mu-1)U-1\) and \(H=(\nu-1)U+1\). Their alignment, when \(H\ne0\), is \(F=\lambda H\) for rational \(\lambda\). Eliminating the unit \(U\) gives
\[
 |\mu-K|^2=(1+\lambda)^2,\qquad K=1+\lambda(\nu-1),\qquad |\mu|=1.
\]
A rational alignment cannot have \(H=0\), because then the rational norm-one phase \(\nu\) would have real part \(1/2\). The chart used in the replay has \(K\ne0\), since \(\nu\) is nonreal for the chosen primitive blocks. If \(\lambda=-1\), the two circles would require \(\mu=2-\nu\) and hence \(\nu=1\), which is outside the chosen chart. Thus the unit \(U\) is determined whenever the two circles meet in this chart.

Write \(\delta=1-\Re\nu,\ k=|K|^2=1-2\delta\lambda+2\delta\lambda^2\), and \(N=1+k-(1+\lambda)^2\). The two circle intersections are
\[
 \mu=\frac{K(N\pm i\sqrt{\Delta})}{2k},\qquad
 \Delta=4k-N^2
  =(1-\lambda)(1-(2\delta-1)\lambda)
    (3+(4+2\delta)\lambda+(1-2\delta)\lambda^2).
\]
The seed \(\lambda=1\) is tangent and gives \(\mu=-\nu\), corresponding to \(B=A\). The choices \(\mu=1\) and \(\mu=\nu\) give four more rational seeds, since \(|1-\nu|=2|\Re((\bar A/A)^2)|\) is rational. The former gives a trivial block phase. The latter is a rational circle point whose sign obstructs a fourth-power phase on this support.

At a smooth seed match the local square root of the quartic through quadratic order. With local variable \(t\), interpolating polynomial \(v+at+bt^2\) and quartic coefficients \(f_j\), the residual is
\[
 t^3\big((2ab-f_3)+(b^2-f_4)t\big).
\]
This gives a rational fourth intersection when the linear coefficient is nonzero. Lean proves the factorization and intersection formula. The replay also matches order 1 at one seed and order 2 at another for both relative square-root signs. It then tries both circle intersections and lifts \(\mu\) to the primitive direction of \(\bar B^4\). It tests its fourth-power norm, both signed Gaussian fourth roots and the required prime norm of \(B\).

For each of the 12 oriented grouped generators at norms 65, 221 and 1769, four osculations and four two-seed intersections each give one new rational \(\lambda\). Each orientation gives 25 circle points counted with their \(\lambda\) values. None of the tested points gives \(B\) of suitable prime norm. These are exact outcomes of the listed constructions. Other rational points on the quartic remain open.

## Exact recovery and scope

With \(A,B\) fixed, eliminating \(D^4\) gives a homogeneous binary quadratic for the direction of \(Z\), including the projective axis. The first edge error has odd real part at a candidate Gaussian fourth power of odd norm. The unique line for \(D^4\) is the conjugate of this error. The replay tests both signs for each primitive direction and extracts exact Gaussian fourth roots, with no bound on either free norm. A recovered board is checked for all nine positive square entries, pairwise distinctness and all eight sums. A target board must have five distinct prime norms after \(A\) is expanded.

The positive control is \(A=B=C=8+i\) and \(D=(8-i)^3\). The recovered fourth powers are \(3713+2016i\) and \(5917040513-75186419616i\). The nine entries are positive squares with three distinct values. All eight sums equal \(17064027189317138671875\). Lean checks the physical offset identities, all nine square roots and all eight sums. The control deliberately shares the prime support 5 and 13.

The supplementary replay fixes \(A=37\pm20i\) or \(40\pm13i\). For each orientation, \(B=x+iy\) runs through \(2\le x\le192,\ 0<|y|<x\), coprime opposite-parity coordinates, and prime norm outside \(\{29,61\}\). It visits 4,822 generators per orientation, with respective prime-local survivor counts \(2,2,3,3\). The ten surviving pairs give no rational direction in the program.

The following five rows and their simultaneous conjugates are the complete ten-element list certified in Lean. The modular certificate makes the integral quadratic discriminant a nonsquare. The projective axis is handled by the nonzero leading coefficient. This excludes every nonzero free \(C,D\) on the list, without requiring primality or coprimality for that exclusion.

| \(A\) | \(B\) | Modulus |
| --- | --- | ---: |
| \(37-20i\) | \(90+19i\) | 43 |
| \(37-20i\) | \(109-54i\) | 19 |
| \(40-13i\) | \(44+19i\) | 31 |
| \(40-13i\) | \(71-36i\) | 31 |
| \(40-13i\) | \(154+141i\) | 31 |

The connection between the coordinate box and this survivor list is a program result. The kernel handles the whole explicit list and the unconditional small-grouped-prime obstruction. The Lean proof also covers the normal forms of the grouped generators and the exact recovery control.

The remaining signed layouts, other grouped norms, larger \(B\), and quartic points outside the tested intersections remain open. The sources and logs are replayable.

~~~sh
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessFivePrimeGrouped.py construct
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessFivePrimeGrouped.py 192
lake build +MagicSquareResearch.WitnessFivePrimeGrouped
~~~
