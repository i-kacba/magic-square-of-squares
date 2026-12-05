# Recovering the full prime in the four residual EFE frames

Let \(e=p^2qr\) be the center root. In each of the four EFE matrices, the exponent of the Gaussian prime of norm \(q\) is extreme in all four offset columns. For fixed Gaussian generators \(a,c\) of norms \(p,r\), each matrix gives at most four candidates for \(q^4\). The signed determinant and one alignment test then decide the two layout equations for a given generator \(b\) of norm \(q\). These statements concern the four offset equations. The official goal requires nine distinct positive squares. [Layout theorem and cardinal bound](../lean/MagicSquareResearch/EFEFullPrime.lean) · [Axiom audit](../evidence/logs/EFEFullPrime.log)

## Reconstruction

For a Gaussian integer \(w\), put \(n(w)=N(w)/\gcd(\Re w,\Im w)^2\) when \(w\ne0\). Write \(F_j\) for the product of the factors contributed by \(a,c\) in column \(j\). Set \(z_j=F_j^2\) for negative \(q\)-weight and \(z_j=\overline{F_j^2}\) for positive weight. After orienting each offset, its value is \(\Im(\bar b^4 z_j)\). This uses the common projection from the earlier rotation argument. [Rotation](WitnessRotation.md) · [Prime recovery](../lean/MagicSquareResearch/ExtremePrimeRecovery.lean) · [Projection identities](../lean/MagicSquareResearch/ExtremePrimeFrame.lean)

Choose signs \(s,t,v\in\{1,-1\}\) and put
\[
 S=z_0+s z_1-t z_2,\qquad T=z_0-s z_1-v z_3 .
\]
Their real parts are odd when \(N(a),N(c)\) are odd. For \(N(b)=q\) an odd prime, the coordinates of \(b^4\) are coprime. An integral vector aligned with \(b^4\) is an integral multiple, so a nonzero aligned vector has primitive norm \(q^4\). The actual unsigned layout holds exactly when some signs satisfy
\[
 \Im(\bar S T)=0,\qquad n(S)=n(T)=q^4,\qquad \Im(\bar b^4 S)=0 .
\]
For sufficiency, \(S\ne0\) and the two alignments imply the second layout equation. Only the four pairs \((s,t)\) enter \(S\). This proves the cardinal bound at every height. [Primitive direction](../evidence/logs/ExtremePrimeRecovery.log) · [Equivalence](../evidence/logs/ExtremePrimeFrame.log)

The matrices A, B, C and D have rows for \(q,r\) respectively given by \(\mathtt{0011/01*0}\), \(\mathtt{0011/010*}\), \(\mathtt{0101/00*1}\) and \(\mathtt{0101/01*0}\) in Schwarz's convention. All have \(p\)-weights \((-2,-2,-1,-2)\). The relative corner signs in the exceptional-prime calculation are \(s\) for A and B and \(-s\) for C and D. [Signed component table](EFEExceptional.md)

## Four excluded sign choices

No A frame has \((s,t,v)=(s,-s,s)\), and no C frame has \((s,t,v)=(s,1,-1)\), for either \(s\). Here \(p,r\) range over distinct odd prime norms, with no bound on their size. The theorem removing these choices is an equivalence with the two layout equations. [Factorization and equivalence](../lean/MagicSquareResearch/EFEDyadicFactor.lean) · [Kernel](../evidence/logs/EFEDyadicFactor.log)

Write \(A=a^2,\ U=\bar a^2,\ C=c^2,\ V=\bar c^2\). For these signs the Gaussian determinant \(\bar S T-S\bar T\) factors as \(-s(AC-UV)Q\). At the split component modulo \(p^2\) killing \(a^2\), the image of \(AC\) is zero and that of \(UV\) is a unit. Thus the first factor is nonzero. The cofactor \(Q\) is bihomogeneous of degree \((7,3)\). Since \(A-U\) and \(C-V\) are divisible by 4, its reduction modulo 4 equals \(K U^7 V^3\), with \(K=14+4s\) for A and \(K=10-4s\) for C. Each \(K\) is 2 modulo 4. If this residue vanished, 16 would divide \(K^2 N(U)^7N(V)^3\), an integer congruent to 4 modulo 8. This excludes every one of the four sign choices.

## Finite projective checks

For the fixed representatives of \(p=17,41,73,89,97,113,137,193\), the replay specializes each determinant to a binary integer form in \(\Re c,\Im c\). Where the symbolic determinant splits, the replay divides exactly by the appropriate real or imaginary coordinate of \((ac)^2\); a component at \(p\) rules out either coordinate being zero at distinct prime norms. It then divides by the integer content and tests the resulting homogeneous form at infinity and each affine point modulo an auxiliary prime. Every one of the 128 A/C inputs had a prime with an empty projective zero set. The lines of the output give the auxiliary primes, in lexicographic sign order with \(+1\) preceding \(-1\). Lean has verified all 128 content factorizations and projective tests. The resulting exclusion covers every Gaussian generator of each of the eight listed norms. [All orientations and certificates](EFESaturatedCertificate.md) [Axial factors](../lean/MagicSquareResearch/EFESaturatedAxes.lean) · [Kernel](../evidence/logs/EFESaturatedAxes.log) · [Replay](../evidence/EFESaturatedSieve.py) · [Table](../evidence/logs/EFESaturatedSieve.log) · [Symbolic factor check](../evidence/logs/EFEFullPrimeFactors.log)

