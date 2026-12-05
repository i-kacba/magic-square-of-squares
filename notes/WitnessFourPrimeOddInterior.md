# A rank-four odd interior at a squared center factor

Consider a primitive center root \(e=p^2qrs\) for four distinct odd split primes. The \(p\) row has exactly one index in \(\{1,3\}\) and three indices in \(\{0,4\}\). The \(q,r,s\) rows consist of extreme indices. This is disjoint from the [squarefree balanced position](WitnessOneStarRankFour.md) and [quartic three-prime position](WitnessQuarticOddInterior.md).

## Layouts and independence

Order the opposite-pair offsets as \((a,b,c,d)=(a,b,a+b,a-b)\), with \(a,b\) at the corners. The row at \(p\) uses the centered index \(i=j-2\). Encode a simple-row index by its centered sign \(\pm1\). Conjugate individual columns to make the row at \(s\) all \(+1\), absorbing the reversal of its imaginary projection in its projection sign. Conjugate \(P\) to choose centered interior \(+1\). Conjugate \(Q,R\) so their first signs are \(+1\). Central inversion gives first projection sign \(+1\).

Rank is unchanged by diagonal column sign switches, row conjugation and permutation. Subtract the first column from the other three and compute the three-by-three determinant of their first three coordinates. Reject proportional simple rows, then reject all remaining rank-deficient cases. Two proportional simple rows, including a match obtained after switching, would act as one Gaussian block. Rank four also precludes proportional columns and hence equal or opposite index columns. Gaussian unit associates preserve the squared words. Primitive prime factors and an extreme index at each prime exclude a common rational integer factor of the nine roots. The census uses the physical reflections \((a,b,c,d)\mapsto(b,a,c,-d)\) and \((a,-b,d,c)\), and permutes the simple rows. To study fixed \(Q\), it also records the finer orbit partition that preserves the distinguished \(q\) row and permits the exchange of \(r,s\). [Replay](../evidence/WitnessFourPrimeOddInterior.py)

## Elimination at fixed \(P,Q\)

Let \(P,Q,R,S\in\mathbb Z[i]\) have norms \(p,q,r,s\). For the signed and oriented columns write \(L_k=P^{2j_k}\bar P^{8-2j_k}\operatorname{side}(Q^4,q_k)\) with \(j_k=i_k+2\), and \(\operatorname{side}(Z,+1)=Z,\ \operatorname{side}(Z,-1)=\bar Z\). Let \(V_k(Z)=\epsilon_k L_k\operatorname{side}(Z,r_k)\), \(Z=R^4,\ W=S^4\). Then
\[
 F=V_2-V_0-V_1,\qquad H=V_3-V_0+V_1,\qquad
 \operatorname{Im}(WF)=\operatorname{Im}(WH)=0 .
\]
Thus \(D=\operatorname{area}(F,H)=0\), a homogeneous quadratic in \(\operatorname{Re}Z,\operatorname{Im}Z\). The replay handles constant, linear and quadratic affine equations including the projective axis. At a root both errors have odd real parts since they each sum three signed odd real coordinates. The remaining direction is the line of \(\bar F\), giving exact recovery of \(W\). For each projective line, a primitive Gaussian fourth power of odd norm must be one of the two signs of the primitive integer representative. The existing recovery takes two Gaussian square roots and checks this condition without a height bound. Every completion is reconstructed as nine integers and checked for squares, all eight sums, positivity and distinctness. [Fourth-power arithmetic](../lean/MagicSquareResearch/WitnessResidualFourBlock.lean)

If the first quadratic is identically zero, exchange \(R,S\) by conjugating the negative \(r\) columns and reversing their projection signs. A double identity is impossible at distinct fixed prime norms. To see this, write \(F=A_+ Z+A_-\bar Z\), \(H=B_+ Z+B_-\bar Z\). The first and switched determinants, evaluated at \(1,i,1+i\), imply \(\operatorname{area}(A_+,B_+)=\operatorname{area}(A_-,B_-)=0\) and \(A_+B_-=A_-B_+\). Hence the two real equations on the pair \((WZ,W\bar Z)\) are proportional. In either \(r\) sign group, distinct columns have distinct pairs \((j_k,q_k)\) by full rank. The corresponding \(L_k\) have a common magnitude and are pairwise nonparallel, since their Gaussian valuations at the primes over \(p,q\) differ. If the \(r\) groups have sizes two and two, the two distinct columns of either group have linearly independent error-coefficient columns in the physical equations. For a three-plus-one split, eliminate the singleton. A singleton edge leaves a signed sum of three odd real coordinates. A singleton corner leaves absolute weights \(2,1,1\), which would force parallelism by equality in the triangle inequality. These contradictions exclude proportionality. [Double identity algebra](WitnessCubedTwoFree.md)

## Local restrictions without height bounds

The interior edge requires \(2\) or \(-2\) to be a fourth power modulo \(p\). The [edge proof at the interior prime](WitnessQuarticOddInterior.md) applies with three simple primes: at \(p\) the mixed column vanishes, and each extreme offset is a unit common to those columns times a signed fourth power of a product of simple Gaussian generators. The nonzero edge must be twice one of the corners. The same argument applies modulo \(p^2\), using the two Hensel lifts of \(i\) modulo \(p^2\). In particular all \(p\equiv5\bmod8\) are excluded for edge placement.

For a corner placement, orient each extreme column toward the same \(p\) extreme for this argument. Its three remaining signs lie at a vertex of the sign cube. The three extreme columns give distinct vertices by rank. All three extreme offsets agree up to sign modulo \(p^2\). If two vertices differ on the subset \(J\) of simple rows, let \(U\) be the product of those Gaussian generators with conjugations chosen according to the direction of their sign changes. The congruence gives \((U^+/U^-)^4=\pm1\bmod p^2\), where \(U^\pm\) are its two Gaussian evaluations. Thus \(p^2\) divides \(\operatorname{Re}(U^4)\) or \(\operatorname{Im}(U^4)\). These coordinates are nonzero and both have magnitude less than \(N(U)^2\). The distinct split prime norms ensure their Gaussian valuations rule out a real or purely imaginary fourth power. Hence \(\prod_{j\in J}p_j>p\). For \(p\equiv5\bmod8\), only the plus sign is possible. The identity \(\operatorname{Im}(U^4)=4xy(x-y)(x+y)\) with \(U=x+iy\) and coprime \(x,y\) then forces \(\prod_{j\in J}p_j>p^4/2\). Among three different cube vertices there are at least two pairs at Hamming distance at most two, giving these bounds on products of at most two distinct simple primes.

## Discriminant sections

At fixed \(P\), write \(Q^4\) projectively as \(1+it\). The determinant in \(Z=(X,Y)\) has coefficients of degree at most two in \(t\). After removing their gcd, its square-value discriminant has degree at most four. The replay factors the discriminant and counts the branch points of its squarefree core on \(\mathbb P^1_t\), including infinity when its degree is odd. The map \(v\mapsto t=4v(1-v^2)/(1-6v^2+v^4)\) implements the \(Q^4\) condition. The Cayley map conjugates it to the fourth-power map. It has ramification of index four over \(t=\pm i\), so a discriminant branch at either value disappears on pullback. Every other branch has four preimages. This gives the genera before and after the \(Q^4\) lift. The two remaining physical fourth-power conditions are applied during recovery.

To certify a real point on a section at a prescribed \(P,Q\) we use a positive nonsquare discriminant with nonzero quadratic coefficient. Write \(Z=(1,v)\), \(W=\bar F\) and reduce the projected signed offsets modulo the irreducible quadratic in \(v\). The two real conjugates have no zero offset, no pair of equal absolute offsets, and no zero real component of a scaled Gaussian word. Thus they yield nine distinct positive real values after normalization. The real fourth-root phases exist, and the rational search tests the stronger exact Gaussian conditions.


## Exact computation and the control

The program enumerates 16,384 initially normalized signed layouts. It discards 5,632 with proportional simple rows and 2,304 further rank-deficient layouts. The remaining 8,448 layouts give 352 orbits of size 24, or 1,056 of size eight with \(Q\) distinguished. Representatives suffice here because the search includes both conjugations of every fixed generator and both free rows are unrestricted.

| Fixed \(P\) | Placement and layout range | Range for \(Q=x+iy\), \(x>|y|>0\) | Fixed fibers |
| --- | --- | --- | ---: |
| \(7\pm2i\), \(8\pm3i\) | All marked representatives surviving the signed fourth-residue test at \(p\) | \(2\le x\le16\) | 196,416 |
| \(7-2i\) | Marked representative 224 in orbit 104 | \(17\le x\le512\) | 28,580 |

Each range uses both signs of \(y\), odd prime norm and \(\mathrm N(Q)\ne\mathrm N(P)\). Neither range gave a vanishing determinant polynomial or a rational direction. The shallow program classified 3,168 sections after the test at \(p\), counting the two conjugations separately. All had genus one before the \(Q^4\) lift and genus seven after it. These are exact program results. [Search and census audit](../evidence/WitnessFourPrimeOddInteriorSearch.log)

The control uses \(P=S=2+i\), \(Q=R=2-i\), the \(p\) row \((3,0,0,4)\), \(q\) signs \((+,+,-,+)\), \(r\) signs \((+,-,+,+)\) and positive projection signs. Its row determinant is \(-4\). The first quadratic has projective directions \((7:24)\) and \((336:527)\). The former gives \(R^4=-7-24i\) and \(S^4=-7+24i\). Both recovery steps and all nine squares are checked, with roots \(625,3125,4375\) and eight sums of \(29{,}296{,}875\). All four norms equal five and the resulting grid has three different values. The control exercises the signed word orientation and the unrestricted fourth-power recovery at both steps. [Control output](../evidence/WitnessFourPrimeOddInteriorSearch.log)

## Selected corner quotient

For marked representative 224 the centered rows are \((-2,1,-2,-2)\), \((+,-,-,-)\), \((+,-,-,+)\), \((+,+,+,+)\) with projection signs \((+,-,-,-)\). At \(P=7-2i\) the discriminant core is
\[
 472249342275907145041\,t^4+
 10654494139287823310302\,t^2+
 12147280414038820783825.
\]
It is even, so \(T=t^2\) gives a genus-zero conic. The reciprocal chart \(S=1/T\) has a rational point at \(S=0\) with ordinate \(21{,}731{,}298{,}679\). That suggests rational lifting in the circle direction.

The corner sign check rules out this particular projection-sign choice at \(p=53\), independently of the size of \(Q,R,S\). The extreme columns at positions 0 and 3 have equal \(p,r,s\) signs and opposite \(q\) signs. Their signed offsets must agree modulo \(p\) because the corner at position 1 vanishes there. The projection signs \(+,-\) would make the quotient of their Gaussian evaluations a fourth root of \(-1\) modulo 53, which is impossible since \(53\equiv5mod8\). The deeper search at this original representative is an exact program cross-check of a subrange of this exclusion.

The companion search uses the same rows with projection signs \((+,-,+,+)\). Its extreme signs now agree, and the corner congruence with \(J=\{q\}\) forces \(53^2\mid\operatorname{Im}(Q^4)\). Comparing positions 2 and 3 likewise forces \(53^2\mid\operatorname{Im}(R^4)\). These necessary congruences are locally consistent since all three extreme values agree whenever the two simple Gaussian phases have fourth powers with real residues. In particular \(q,r>53^4/2\), so the small box alone cannot reach a permissible \(Q\). The targeted replay generates \(Q=x+iy\) with \(2809\) dividing \(x,y,x-y\), or \(x+y\). Coprimality entails that this list is exhaustive for the congruence in any coordinate window. Each surviving prime norm is checked with exact recovery of the two remaining generators. The replay also tries finite rational anchors and osculating parabolas on the quartic and secants of its conic quotient when it is even. Each putative lift is tested for the actual Gaussian fourth power of \(Q\) before trying the two free generators. [Quotient and congruence replay](../evidence/WitnessFourPrimeOddInteriorLift.py)

For the sign-compatible neighbor the genus-zero quotient has a direct formula for any \(P\) of odd split prime norm. Put \(C=\bar P^8\), \(\kappa=P^6\bar P^2/C\), \(U=Q^4/\bar Q^4\), \(V=R^4/\bar R^4\), and \(c=\operatorname{Re}\kappa\). Divide \(F,H\) by \(C\bar Q^4\bar R^4\). They become \(\kappa+1-UV\) and \((1-U)V-\kappa\). Eliminating their relative phase gives
\[
  \operatorname{Im}\left(\big((2U-1)/\kappa+U-1\big)V\right)=\operatorname{Im}(U-\kappa).
\]
For \(t=\operatorname{Im}(Q^4)/\operatorname{Re}(Q^4)\), the squared length of the projection complement, multiplied by \((1+t^2)^2\), is
\[
 (c^2+12c+12)t^4+(2c^2+12c+8)t^2+c^2.
\]
To see this, use \(|\kappa|=|U|=1\) and \(\operatorname{Re}U=(1-t^2)/(1+t^2)\), \(\operatorname{Im}U=2t/(1+t^2)\). The terms linear in \(\operatorname{Im}U\) cancel in the difference of the two squared lengths. At \(T=t^2=0\) the resulting conic has ordinate \(c\), and at \(T=-1\) it has ordinate 2. A rational conic point lifts to the discriminant curve when \(T\) is a square. The actual \(Q^4,R^4,S^4\) conditions further restrict those points.


At \(P=7-2i\) the program computes the sign-compatible core
\[
 587431972674421217641\,t^4-
 905354302076576255882\,t^2+
 472249342275907145041.
\]
At rational coordinate height 64 the quartic and its reciprocal chart yielded just \(t=0\) in the finite \(t\) chart. The replay tried three osculations from each applicable anchor and conic secants of slope height at most 128. The conic lists had 20,090 direct and 20,089 reciprocal directions, with \(t=0\) the only rational lift found. There the Gaussian norm test accepts only the unit case, so it supplies no split prime.

The congruence-guided batch checks both signs of \(y\) for \(2\le x\le8192\), \(0<|y|<x\). It visits 18,219 primitive opposite-parity magnitudes satisfying one of the four congruences, yielding 6,338 signed generators of prime norm and no rational \(R^4\) direction. The two free primes have no height limits in this replay. \(Q=1410-1399i\), of norm \(3{,}945{,}301\), is a concrete admissible sample for the \(Q\) congruence with an exactly verified real branch having nine distinct positive values. Its determinant directions are irrational. [Lift and guided audit](../evidence/WitnessFourPrimeOddInteriorLift.log)


A sharper local filter on the same sign-compatible section uses the evaluations at the two roots of \(-1\) in \(\mathbb Z_{53}\). Choose the plus root so that \(P^+\) has valuation one and \(P^-\) is a unit. In the following formulas \(U=(Q^+/Q^-)^4\), \(V=(R^+/R^-)^4\), and \(\kappa=(P^+/P^-)^6\). Multiplying the phase equation by \(\kappa\) gives \((2U-1)V=1\bmod53^6\). Since \(U,V=1\bmod53^2\), the plus coordinate of \(F\) then satisfies
\[
 F^+\equiv (P^-)^8(Q^-)^4(R^-)^4(U-1)\pmod{53^3}.
\]
The minus coordinate of \(F\) has valuation exactly two because its interior term is the only term of valuation below eight, and
\[
 F^-/53^2\equiv (P^-)^4(Q^+)^4(R^+)^4\pmod{53}.
\]
The equality \(W^+F^+=W^-F^-\), with \(W^\pm\) fourth powers of units, now requires \((U-1)/53^2\) to be a nonzero fourth power modulo \(53\). It also gives \((V-1)/53^2\equiv -2(U-1)/53^2\bmod53\). This exact necessary condition keeps the above real sample \(Q=1410-1399i\): at the plus lift \(i=27590\bmod53^3\) one obtains \((U-1)/53^2\equiv36\equiv10^4\bmod53\). The replay used the weaker \(53^2\) congruence, so its counts include this stronger condition's entire support.


The neighbor has a smooth genus-one discriminant curve for every split prime \(P\). The leading coefficient \(c^2+12c+12\) has irrational roots. The constant term can vanish only at \(c=0\), which would make \(\kappa=\pm i\). The discriminant of the quadratic in \(T\) is \(64(c+1)(2c+1)\). The value \(c=-1\) would make \(\kappa=-1\), and \(c=-1/2\) would require a primitive cubic root of unity in \(\mathbb Q(i)\). In each unit case the differing valuations of \(P\) and \(\bar P\) exclude it. At \(t=\pm i\) the quartic equals \(4\), so the \(Q^4\) map yields genus seven at every such \(P\) on this section. The genus-zero quotient above remains available for rational-point search.


## Kernel scope and reproduction

The Lean certificate concerns \(p=73\) and an interior edge. It starts with the original Gaussian index word, transforms each column according to the final simple row, and proves preservation of absolute projection and edge placement. The coordinate bound \([-8,8]\) for a generator of norm 73 reduces its squared words to the two conjugate standard generators. The certificate checks all coordinates in that box, all five possible indices, both placements of the interior edge, and the complete residue table at seven. For the other three generators it requires their norms to be nonzero modulo seven, as holds for split primes. The theorem covers all choices of their signs and heights and includes all ranks. This is the kernel-certified subrange. The rank-four orbit census, discriminant classifications, fixed fibers and rational-point counts above come from exact Python arithmetic. [Lean code](../lean/MagicSquareResearch/WitnessFourPrimeOddInterior.lean) · [Lean audit](../evidence/WitnessFourPrimeOddInteriorLean.log)

The unresolved range includes corners at \(p=73\), other split-prime choices of \(P\), and the sign-compatible corner at \(p=53\) beyond the replayed \(Q\) range and secant samples. The local sign, phase and congruence restrictions continue to apply there.

in the workshop, run these.

```sh
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessFourPrimeOddInterior.py 16 512 > WitnessFourPrimeOddInteriorSearch.log
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessFourPrimeOddInteriorLift.py 64 128 8192
lake build +MagicSquareResearch.WitnessFourPrimeOddInterior
```

The control supplies a physical check of both recoveries. A sign reversal at either stripping stage would lose the displayed positive square board or violate an edge equation.
