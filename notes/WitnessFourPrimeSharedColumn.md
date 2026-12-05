# Shared odd-interior corner at four split primes

No 9/9 board was recovered. The search covers a single signed rank-four profile with centre root \(e=p^2q^2rs\) and two odd interiors at the first corner. The four physical columns, in order, carry the displacements \(a,b,c=a+b,d=a-b\).

| Gaussian generator | \(a\) | \(b\) | \(c\) | \(d\) |
| --- | ---: | ---: | ---: | ---: |
| \(P\), norm \(p\) | 3 | 0 | 0 | 4 |
| \(Q\), norm \(q\) | 3 | 0 | 0 | 0 |
| \(R\), norm \(r\) | 2 | 2 | 0 | 2 |
| \(S\), norm \(s\) | 2 | 2 | 2 | 2 |

The projection signs are \((+,+,+,+)\). Subtracting the first column from the last three gives a reduced determinant of 24 in the index/sign convention of the search. Row conjugation replaces indices by complements, and column conjugation complements every index in its column. Neither operation changes the equality of the two interior positions. The profile therefore lies outside the distinct-column experiment in WitnessFourPrimeTwoSquared. WitnessSharedInteriorSurface has a shared column at three primes. This profile retains four independent rows and has no pair of rows that can be grouped into a Gaussian generator with a single common exponent. A common scalar in an intermediate projective direction is removed before fourth-root recovery.

## Divisibility and size

The block \(P^j\bar P^{4-j}\) contains \(p\) at either \(j=1\) or \(j=3\). Likewise for \(Q\), so the offset of a shared column is divisible by \((pq)^2\) in every layout with these interiors. In the signed profile above, modulo each of \(p^2,q^2\) the corner vanishes and the edge equation gives \(b=c\). In the split component killing the interior generator, cancellation of the unit factor of the last three words gives \((pq)^2\mid \Im(R^4)\). For \(R=x+iy\), the nonzero imaginary part is \(4xy(x-y)(x+y)\). Each odd prime dividing it can divide at most one of the four factors of this product, since \(x,y\) are coprime. Consequently \(r>\max(p,q)^4/2\): the factor divisible by \(p^2\) or \(q^2\) has absolute value strictly below \(\sqrt{2r}\) for odd \(r\).

The retained three words have primitive common divisor \(\bar Q^4 S^2\) of norm \(q^4s^2\). The three-word bound with the first corner removed gives \(q^2s<\sqrt 2\,p^2r\). Here the norm of every raw word is \(e^2\). Primitivity of the divisor follows from the distinct split prime norms. These bounds leave the free norms unbounded.

At \(q\), the equation \(d=-b\bmod q^2\) gives \(q^2\mid\Re(P^8)\). The real and imaginary parts of \(P^8\) are both nonzero, and \(|\Re(P^8)|<p^4\), so \(q<p^2\). Write \(P^\pm,Q^\pm\) for the two split evaluations with \(Q^+\equiv0\bmod q\), \(M=P^+/P^-\), \(U=(R^+/R^-)^4\) and \(V=(S^+/S^-)^4\). Then \(M^8=-1\bmod q^2\), so \(M\) has order 16 modulo \(q\) and \(q\equiv1\bmod16\).

At \(p\), use the component with \(P^+\equiv0\bmod p\) and set \(L=Q^+/Q^-\). The equations give \(U=1,\ V=L^8\bmod p^2\). The linearization in \(U,V\) at their unit residues is invertible, and both are local fourth powers. At \(q\), set \(k=(Q^-)^{-4}M^2\bmod q\), \(\tau=(M^8+1)/q^2\bmod q\). Modulo \(q^3\), after division by a common unit, the tuple is \((-q^2k,UV,V,M^8UV)\). With \(U=1+q^2u\), the residual system has \(uV=k\) and \(\tau V=-k\). Thus \(\tau\ne 0\) and \(V=-k/\tau\) must be a fourth power modulo \(q\). After removing the known powers of \(q\), the determinant of the Jacobian is \(-V\tau\) for the ordering \(c-a-b,\ d-a+b\). It is a unit, so Hensel lifts the two local unit fourth powers.

The Lean theorems `shared_offset_dvd`, `shared_q_real_dvd`, `shared_r_im_dvd`, `q_lt_p_sq_of_real_dvd` and `retained_common_size` encode the common rational divisor, the two signed-layout divisibilities and the two norm bounds used above. The stronger lower bound on \(r\) follows by the elementary factorization given above. The local lift analysis above gives the filters used by the search.

## Exact elimination and control

For fixed \(P,Q\), put \(Z=R^4\) and \(W=S^4\). Set
\[
  (A_0,A_1,A_2,A_3)=
  ((P^3\bar P Q^3\bar Q)^2,\ \bar P^8\bar Q^8,\ \bar P^8\bar Q^8,\ P^8\bar Q^8),
  \qquad B=(A_0Z,A_1Z,A_2\bar Z,A_3Z).
\]
The two linear equations for \(W\) are \(\Im(WF)=\Im(WH)=0\), where \(F=B_2-B_0-B_1\) and \(H=B_3-B_0+B_1\). Their determinant is a homogeneous binary quadratic in \(\Re Z,\Im Z\). The search tests each primitive projective direction, including the direction with zero real part. If the determinant is the zero polynomial the code reorients the columns at \(R\) to eliminate the other block first. Neither orientation switch nor two successive fourth-root tests imposes a free-norm limit. For genuine split prime norms the Gaussian fourth powers are primitive. Their primitive direction fixes the norm, and both signs are tried. When \(F\ne0\), \(W\) must align with \(\bar F\). With prime norms and an integral fourth-power direction the real part of \(F\) is odd, since it is a signed sum of three odd real parts.

The recovery control uses \(A=2+i\), \(P=A^3,\ Q=\bar A,\ R=\bar A^6,\ S=A^4\), with signs \((+,+,-,+)\). Both fourth powers were recovered exactly, \(R^4=32125393+242017776i\) and \(S^4=164833+354144i\). All nine returned entries are positive squares, and all eight sums equal \(3e^2\). The control has just three distinct entries, and all four norms use the prime 5. The square roots and board are in the search log.

A second recovery control uses the exact search signs. Take \(A=2+i,\ P=A^3,\ Q=A,\ R=\bar A^6,\ S=A^{14}\). In this fibre \(B_0=B_2=B_3=A^{24}\bar A^{32}\), \(B_1=\bar A^{56}\), and \(W=A^{56}\). Thus the displacement \(b\) vanishes while the other three agree. The two recovered fourth powers are \(32125393+242017776i\) and \(25099133049739999633+27528390816262670544i\). The replay verifies nine positive squares, three distinct entries, and all eight sums. The common support is again the prime 5. The displayed equality of the Gaussian words supplies a rational direction of the same eliminant at this overlapping-support control.

## Noncolliding real section and finite certificate

\(P=715-422i,\ Q=4+i\) have norms \(689309,17\). Both interior primes have local fourth-power lifts. At \(q\) the sample is \((\tau,k,V)=(8,2,4)\). The program also finds simultaneous fourth-power directions at \(256,3,5,7,11,13,19,23,29,31\).

The determinant is an irreducible real-split quadratic over \(\mathbb Q\) for this sample. Its two real roots give two real directions \(Z\), and choosing \(W\) along \(\bar F\) gives an aligned board. After normalizing the two phases, each product has unit modulus. The program verifies exactly that neither root zeros a real part (which would zero a board entry), an imaginary part, or a sum or difference of two imaginary parts. For each of these tests the polynomial has degree at most two, and a common root would force proportionality to the irreducible quadratic. Both real sections therefore have nine positive distinct entries.

The discriminant is a nonsquare modulo 83. Lean reduces the determinant coefficients for all \(P\equiv715-422i,\ Q\equiv4+i\bmod83\) to the same quadratic, exhausts the 83 possible affine square roots in the kernel, and handles the projective point at infinity by the nonzero leading coefficient. The theorem `excluded_mod83` applies to every \(S\ne0\) and \(R\) of norm nonzero modulo 83. The latter holds for every split prime norm because \(83\equiv3\bmod4\). This is a complete residue exclusion for the displayed profile. In particular it excludes both real directions of the sample from rational lifting.

## Program range and remaining cases

The empirical sweep takes \(Q\) from \(4\pm i,9\pm4i,8\pm7i,12\pm7i\). For \(P=x+iy\) it takes \(2\le x\le1024,\ 0<|y|<x\), coprime opposite-parity coordinates, and a prime norm distinct from \(q\). This is a generator chart modulo Gaussian units with both conjugations included. The slope test follows from \(M=(1+it)/(1-it)\) with \(t=y/x\bmod q^2\). Both coordinates must be units mod \(q\) because an axis would give \(M=\pm1\), and \(P^\pm\) are units since \(p\ne q\). The eight roots of \(M^8+1\) modulo each selected \(q\) lift uniquely to \(q^2\), and the program enumerates each of the corresponding slope classes. For \(q=17\), `slopes17_normalize` proves the normalization on the chart with \(x\) a unit. The kernel exhausts all 289 affine residues and certifies the eight listed slopes.

There were 6,500 ordered generator pairs passing \(q^2\), and 1,572 passing the \(q^3\) unit fourth-power conditions. Every one of the latter reached exact determinant testing. None gave a rational \(R^4\) direction. Those counts and the generator-box coverage are program results. The kernel certificate covers the single displayed pair of mod-83 classes. The other signed profiles and interior positions, larger generator heights, and other norms of \(Q\) remain open.

`WitnessFourPrimeSharedColumn.py 1024` reproduces the sweep with the existing Python environment. Run `WitnessFourPrimeSharedColumnControl.py` to replay the same-sign fibre. The search, control and Lean logs are stored beside the sources.
