# Mordell--Weil rank and bitangent descent for the A(+++) quotient

Let \(C\) be the smooth plane quartic of [EFECoordinateQuotient](EFECoordinateQuotient.md) and \(J=\operatorname{Jac}(C)\). The exact local bitangent computation proves \(\operatorname{rank}J(\mathbb Q)\ge3\). The rational logarithms also span \(\operatorname{Lie}(J)(\mathbb Q_7)\), so there is no nonzero annihilating differential at \(7\). The physical lift problem remains open.

## Three independent rational classes modulo two

Take \(P_0=[0:0:1]\), \(P_1=[0:1:0]\), \(P_2=[0:1:1]\), \(P_3=[1:-1:1]\) on \(C\). In the bitangent field \(L\) with the generic line \(\ell=X-sY-tZ\), their evaluation ratios relative to \(P_0\) are
\[
d_1=\frac{-s}{-t},\qquad d_2=\frac{-s-t}{-t},\qquad
d_3=\frac{1+s-t}{-t}.
\]
All line evaluations are nonzero. The bitangent evaluation on degree-zero divisors is a homomorphism
\[
J(\mathbb Q)/2J(\mathbb Q)\ \longrightarrow\ 
L^\times/(L^{\times2}\mathbb Q^\times)
\]
taking \([P_i-P_0]\) to \(d_i\), as in Bruin–Poonen–Stoll, §12.6.7. Choosing a common reference line to define the rational functions \(\ell/h\) changes the values only by rational scalars. A homomorphism suffices for the lower bound.

Each of the seven nonempty products of \(d_1,d_2,d_3\) has an explicit local obstruction:
\[
\begin{array}{c|c}
\text{product}&\text{obstructing rational prime}\\\hline
d_1,\ d_2,\ d_3,\ d_1d_2d_3 &3\\
d_1d_2,\ d_1d_3,\ d_2d_3&2
\end{array}
\] Localize at \(p\in\{2,3,5,599699\}\) and test the same scalar class simultaneously at all prime ideals of \(L\) above \(p\). For odd \(p\), the scalar representatives are \(1,g,p,pg\) with \(g\) a nonsquare unit. The test at each prime ideal divides out the local uniformizer to test the parity of the valuation and the quadratic character of the unit part in the residue field. For \(p=2\), the scalar representatives are \(1,-1,2,-2,5,-5,10,-10\), and PARI tests squareness in each completion exactly. This computation uses no class or unit group approximation. The three images are independent, so the three classes are independent modulo \(2J(\mathbb Q)\). Since \(J(\mathbb Q)[2]=0\), this proves the rank is at least three. In particular \(\dim\mathrm{Sel}^{(2)}(J/\mathbb Q)\ge3\).

The fixed certificate also checks that the two finite-field eliminant factorizations force irreducibility, that the reduced generator satisfies the original polynomial, and that the recovered generic line cuts the quartic in a scalar square.

[Fixed certificate](../evidence/EFECoordinateRankCertificate.py) · [Seven local witnesses](../evidence/logs/EFECoordinateRankCertificate.log) · [Initial local test](../evidence/logs/EFECoordinateRankLocal.log) · [Bruin–Poonen–Stoll, §12.6.7](https://math.mit.edu/~poonen/papers/genus3.pdf)

## Full logarithmic rank at seven

The following three rational divisor classes have independent \(7\)-adic logarithms:
\[
\begin{aligned}
D_1&=[(0:0:1)-(7:0:-6)],\\
D_2&=[(0:1:0)-(21:-31:-49)],\\
D_3&=[P+4Q+R+S+T-2K_C],
\end{aligned}
\]
where \(P=[0:1:0]\), \(Q=[15:5:3]\), \(R=[0:1:1]\), \(S=[1:-1:1]\), \(T=[3:-2:0]\), and \(K_C\) is the class of a line section. Here and below a difference of displayed points means the difference of the corresponding divisors.

Use the rational conic through \(P\) with contact order at least four at \(Q\), normalized to coefficient one for \(YZ\). It has coefficient zero for \(Y^2\). Its remaining four coefficients, in order \(X^2,Z^2,XY,XZ\), are determined by the four jets at \(Q\). In the \(Z=1\) chart set \(X=5+h\). The quartic has implicit jet
\[
Y=18+34h+44h^2+37h^3\pmod{(49,h^4)}.
\]
Indeed \(F_Y(5,5/3,1)=6\bmod7\), and substitution gives zero modulo \((49,h^4)\). The four linear jet equations on the remaining coefficients have matrix modulo \(7\)
\[
\begin{pmatrix}
4&1&6&5\\3&0&6&1\\1&0&2&0\\0&0&5&0
\end{pmatrix},
\qquad \det=2\bmod7.
\]
Thus they determine a unique rational conic with \(7\)-integral coefficients, and its equation modulo \(49\) is
\[
H=24X^2+41Z^2+36XY+14XZ+YZ=0.
\]
The three other intersection points \(R',S',T'\) are defined over \(\mathbb Q_7\) by Hensel lifting the transverse intersections at the reductions of \(R,S,T\). In the charts \(Z=1,Z=1,Y=1\) their lifts modulo \(49\) are \((0,8,1),(43,20,1),(23,1,0)\), respectively. The two-by-two Jacobian determinants of \(F,H\), in affine coordinates \((X,Y),(X,Y),(X,Z)\), are \(5,1,1\) modulo \(7\). Bézout's theorem gives the conic section \(P+4Q+R'+S'+T'\), which has degree eight. Consequently \(D_3=[R-R'+S-S'+T-T']\) in \(J(\mathbb Q_7)\), so its logarithms are sums of tiny integrals.

Use the regular differentials corresponding by adjunction to the three linear forms \(X,Y,Z\) in that order. In chart \(Z=1\) the differential corresponding to \(L\) is \(L\,dX/F_Y=-L\,dY/F_X\). In chart \(Y=1\) it is \(L\,dZ/F_X=-L\,dX/F_Z\). A tiny integral divided by \(7\) reduces to the value of the differential on the displacement divided by \(7\). The two double-disk differences \(D_1,D_2\) give the rows \((0,0,4),(0,4,0)\). For \(D_3\) the contributions of \(R-R',S-S',T-T'\) are \((0,3,3),(1,-1,1),(0,0,0)\) modulo \(7\). Thus the three reduced rows have determinant
\[
\det\begin{pmatrix}0&0&4\\0&4&0\\1&2&4\end{pmatrix}=5\bmod7.
\]
This proves full logarithmic rank already at precision \(7^2\) for the individual integrals. The independent computation through precision \(7^6\) gives determinant \(13720\bmod7^6\), of valuation three. A regular differential annihilating \(J(\mathbb Q)\) would annihilate these three classes, so it must vanish. In fact the closure of \(J(\mathbb Q)\) equals \(J(\mathbb Q_7)\). The formal logarithm identifies the kernel of reduction with \(7\operatorname{Lie}(J)(\mathbb Z_7)\). The three normalized rows form an integral basis, so their classes topologically generate this kernel. The Frobenius polynomial gives \(\#J(\mathbb F_7)=593\), a prime, and the difference \([(0:1:0)-(0:0:1)]\) has nonzero reduction by the Abel–Jacobi embedding. Its reduction generates the finite quotient. Thus the obstruction applies even to the closure of the Mordell–Weil group at this prime.

[Conic computation](../evidence/EFECoordinateRankConicLogs.py) · [Conic logarithm audit](../evidence/logs/EFECoordinateRankConicLogs.log) · [Fixed modular arithmetic](../lean/MagicSquareResearch/EFECoordinateRankLog.lean)

## Other direct tests of the rank

The thirteen known rational points are closed under taking the rational residual intersections of their pairwise secants and individual tangents. The exact calculation factors each line restriction over \(\mathbb Q\), including the point at infinity in the line parameter. It repeats no height search. No new residue disk was found. The nine complete rational line sections yield eight independent degree-zero divisor relations, so the group generated by differences of the thirteen points has rank at most four. This is a bound on that subgroup.

The three double disks at \(7\) furnish only two potentially independent tiny logarithms. For the three pairs \((P,Q),(R,S),(T,U)\) in the earlier note, the two line sections \(Q+S+2T\) and \(P+R+T+U\) give the identity
\[
[Q-P]+[S-R]=[U-T]
\]
in \(J(\mathbb Q)\). Their logarithms satisfy this equality exactly, at every precision.

A second direct rank test uses the local Kummer pairings at good odd primes. For a Frobenius-stable set \(B\) of an even number \(d\) of bitangent lines, choose the product \(g_B\) of their linear forms over \(\mathbb F_\ell\). Its section divisor on \(C_{\mathbb F_\ell}\) is \(2D_B\). For any reference line \(h\) the function \(g_B/h^d\) has divisor twice a rational degree-zero divisor. Its evaluation on a difference of rational points is therefore a character of \(J(\mathbb F_\ell)/2J(\mathbb F_\ell)\), by Weil reciprocity. At points where \(g_B\) is nonzero, its value modulo squares is just
\[
g_B(P)/g_B(P_0).
\]
The even degree cancels the ambiguity of each projective representative. The tests use pairs of rational bitangents, and also individual even-length Frobenius orbits and unions of two odd-length orbits. The product at a point of the line forms in one orbit is computed by a finite-field norm, via its eliminant factor. Linear independence of three evaluation rows across primes would prove rank at least three, since \(J(\mathbb Q)[2]=0\).

The evaluation sweep at good auxiliary primes up to \(151\) did not find three independent rows. The pairwise rational-bitangent sweep up to \(83\) also did not. These are lower-bound tests for Mordell--Weil rank. Missing a row gives no upper bound, since the subgroup under test might be unsaturated and the local characters need not separate all its classes. Tiny integrals using split transverse line sections at the tested primes from \(7\) to \(97\) also gave no independent triple modulo \(p^6\). At \(7\), the additional line-section logarithm equals one of the double-disk logarithms. [Tiny line-section integrals](../evidence/logs/EFECoordinateRankCanonical.log)

[Secants and tangent sections](../evidence/logs/EFECoordinateRankSecants.log) · [Rational bitangent pairing](../evidence/logs/EFECoordinateRankBitangents.log) · [Orbit pairing](../evidence/logs/EFECoordinateRankElimination.log)

## Actual Galois action on two-torsion

At the good prime \(7\), the verified Frobenius polynomial of \(J\) reduces modulo \(2\) to \(T^6+T^3+1=\Phi_9(T)\), irreducible over \(\mathbb F_2\). The action on \(V=J[2](\overline{\mathbb Q})\) has order nine and neither it nor its cube has a nonzero fixed vector. In particular \(J(\mathbb Q)[2]=0\), and \(V\) has no nonzero proper Galois-stable subspace.

Theta characteristics form a torsor under \(V\). For either Frobenius or its cube, the difference between the linear part and the identity is invertible, giving a unique fixed theta characteristic. Frobenius to the ninth power fixes that point and has trivial linear part, hence acts trivially on the torsor. There are no cycles of length three. The \(28\) odd theta characteristics, corresponding to the bitangents of this nonhyperelliptic curve, thus have cycle lengths \(1,9,9,9\). An invariant four-element subset would have to be a union of those cycles. This excludes every rational unordered tetrad of bitangents, including an azygetic tetrad. An invariant Aronhold set is likewise excluded.

The calculation at the good prime \(13\) finds no rational bitangent. Odd theta characteristics specialize equivariantly at good odd primes. Thus there is no rational individual bitangent. The bitangent algebra has one field factor over \(\mathbb Q\). The action is also primitive. In a block system the unique block containing the fixed point of Frobenius at \(7\) would be stable under that Frobenius, so its size is \(1\bmod9\) and divides \(28\). The only such sizes are \(1,28\). Hence the degree-28 field has no proper intermediate field.

At the rational prime \(2\) the measured prime decomposition in the bitangent field is a single place with \(e=4,f=7\). The actual local Galois action on the bitangents is therefore transitive on \(28\) points. It contains an element of order \(7\). The identification of theta characteristics with quadratic refinements of the Weil pairing is equivariant, so this action factors faithfully through the action on \(V\). An order-\(7\) element in \(\operatorname{Sp}_6(\mathbb F_2)\) has no fixed vectors: the nontrivial seventh roots have two irreducible cubic factors reciprocal to each other, and symplectic eigenvalues occur in reciprocal pairs. Those factors already fill dimension six. It follows that \(J(\mathbb Q_2)[2]=0\), so the local Kummer group \(J(\mathbb Q_2)/2J(\mathbb Q_2)\) has dimension three by the formal group index. The full global image is \(\operatorname{Sp}_6(\mathbb F_2)\). Indeed, at \(7,13,53\) the cycle lengths on the bitangents are \((1,9,9,9)\), \((3,5,5,15)\) and \((7,7,7,7)\), so the image contains elements of orders \(9,15,7\). In the ATLAS list of maximal subgroups, the only one with order divisible by both \(5\) and \(7\) is \(S_8\), which has no element of order \(9\). The cycle lengths are from the complete fibers of the eliminant at good odd primes. [ATLAS maximal subgroup list](https://brauer.maths.qmul.ac.uk/Atlas/v3/clas/S62/#maxes)

## Exact bitangent algebra

Use the chart \(X=sY+tZ\), dehomogenized at \(Z=1\). Write the restricted quartic in \(Y\) as
\[
aY^4+bY^3+cY^2+dY+e.
\]
At \(a\ne0\) it is a scalar square if and only if
\[
8a^2d=b(4ac-b^2),\qquad 64a^3e=(4ac-b^2)^2.
\]
Indeed the monic quadratic inside the square must have coefficients \(b/(2a)\) and \((4ac-b^2)/(8a^2)\). The calculation saturates by \(a\) with the equation \(La-1=0\). A zero-dimensional standard basis followed by FGLM gives a squarefree eliminant in \(t\) of degree \(28\) and degree-\(27\) recovery of \(s\) and \(L\). Its irreducibility over \(\mathbb Q\) has an independent small-prime certificate. At \(7\) the factor degrees are \(1,9,9,9\), whereas at \(53\) they are \(7,7,7,7\). The only common subset degrees are \(0,28\). The reductions preserve degree and are squarefree. This already accounts for all \(28\) distinct geometric bitangents of a smooth plane quartic, including the convention that a hyperflex counts as one bitangent. Hence no additional bitangent from a missing chart is needed. The coefficient list and recovery are in the exact log.

The field has signature \((4,12)\) and discriminant \(2^{42}3^6\,599699^6\). The ideal decompositions, given as pairs \((e,f)\), are
\[
\begin{array}{c|l}
2 &(4,7)\\
3 &(1,1),(2,1),(1,5),(1,5),(2,5),(1,5)\\
599699 &(2,1),(1,1),(1,5),(1,5),(1,5),(2,5).
\end{array}
\]
PARI's initial class computation returned trivial class group under its default conditional guarantee. Both certification attempts exhausted their short budgets. This is not a certified class group or unit result. The discriminant of the bitangent field controls its ramification, whereas including all bad places of the quartic and \(2\) gives a sufficient prime set for the Selmer calculation. This distinction matters here because the displayed quartic has bad reduction at \(5\), which is unramified in the bitangent field. The checked bad reduction set for the displayed plane model is exactly \(\{2,3,5,599699\}\). In each projective chart the calculation verifies an exact characteristic-zero Bézout identity for \(F\) and its three derivatives. Clearing denominators bounds the exceptional primes. Over each candidate residue field a standard basis tests whether the chart singularity ideal is the unit ideal. The nonunit cases are precisely those four primes. [Bad-place audit](../evidence/logs/EFECoordinateRankBadPlaces.log)

## Implications for further descent

The global cohomology injection below supports future upper bounds on the actual rank. An upper bound of two is ruled out by the rational divisor classes above.

For an implementation using the bitangent algebra \(L\), the functions \(\ell/h\) have divisor \(2\beta-H\), with \(H\) canonical and \(\beta\) the bitangent contact divisor. Their evaluation on degree-zero divisors leads to the square-class space over \(L\) modulo rational scalars. At the Galois-module level, the pairing with differences of odd theta characteristics gives
\[
J[2]\longrightarrow \mathbb F_2^{\Theta_{\rm odd}}/\mathbb F_2\,\mathbf 1 .
\]
Choosing an odd theta characteristic to express the differences over a closure adds only a constant to the vector, so the map is equivariant. Write \(P=\mathbb F_2^{\Theta_{\rm odd}}\), \(M=P/\mathbb F_2\,\mathbf 1\) and \(N=M/J[2]\). The cohomology kernel is the image of \(N^{G_{\mathbb Q}}\) under the connecting homomorphism. The preceding full-image computation and Lemma 12.4 of Bruin–Poonen–Stoll show that \(N^{G_{\mathbb Q}}=0\): the preimage in \(P\) of an invariant line in \(N\) would be an eight-dimensional invariant subspace, and the dimensions in that lemma are \(0,1,7,21,27,28\). Therefore \(H^1(\mathbb Q,J[2])\to H^1(\mathbb Q,M)\) is injective. For the bitangent descent the rational point \([0:0:1]\) supplies a divisor of degree one. The local Kummer images in the fake target come from square classes via \(H^1(k_v,P)\), as in §§9–10 of the same reference. A global Selmer class has the same property by the local-global injectivity of \(H^2(\mathbb Q,\mu_2)\). Hence the true Selmer group injects into the fake Selmer space of \(L^\times/L^{\times2}\mathbb Q^\times\). An upper bound for a containing space of fake classes suffices. [Bruin–Poonen–Stoll, *Generalized explicit descent*](https://math.mit.edu/~poonen/papers/genus3.pdf)

For \(\mathcal S=\{2,3,5,599699,\infty\}\), the Selmer image is contained in the image of \(L(2,\mathcal S)\) and has square norm by §12.6 of that reference. Here \(L(2,\mathcal S)\) consists of classes of elements having even valuations away from \(\mathcal S\). It fits into the exact sequence with \(S\)-units modulo squares and \(\mathrm{Cl}(\mathcal O_{L,\mathcal S})[2]\). Good odd primes with bitangent cycle types \((1,9,9,9)\) and \((7,7,7,7)\) give especially inexpensive constraints: \(J(\mathbb Q_p)[2]=0\), so \(J(\mathbb Q_p)/2J(\mathbb Q_p)=0\), and every Selmer image must be locally a scalar modulo squares. On \(S\)-units this means all residue quadratic characters above \(p\) must agree, since the four residue degrees are odd. On the candidate \(S\)-unit space from PARI, the norm constraints and the good-prime tests through \(1999\) reduce dimension \(33\) to \(11\), or \(6\) modulo the five independent rational scalar classes. Together with the cohomology injection, this gives a conditional upper bound of six under GRH for the field computation. The unconditional issue for this calculation is the possible \(2\)-part of the \(S\)-class group. Even within the candidate space, more local conditions are needed for an upper bound of three. [Candidate-space calculation](../evidence/logs/EFECoordinateRankSelmer.log) An upper bound of three by itself would no longer give the classical Chabauty exclusion of physical lifts.

[Elimination and coefficient data](../evidence/logs/EFECoordinateRankElimination.log) · [Number-field calculation](../evidence/logs/EFECoordinateRankField.log) · [Algebra and Frobenius kernel checks](../lean/MagicSquareResearch/EFECoordinateRank.lean)

