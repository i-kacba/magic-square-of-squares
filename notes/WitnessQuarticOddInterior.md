# An odd interior index at a quartic center factor

Consider a primitive center root \(e=p^4qr\) for distinct odd split primes. The \(q,r\) rows are fully extreme. The \(p\) row has exactly one index in \(\{1,3,5,7\}\) and three indices in \(\{0,8\}\). The exponent profile is disjoint from the [cubed](WitnessCubedTwoFree.md), [two squared](WitnessDisjointInteriorSurface.md), and [squarefree](WitnessOneStarRankFour.md) profiles. Also, the cubed experiment has discriminant core degrees at most 24 in the same \(P^2\) chart. The present core degrees are 28, 30 and 32. The discriminant double covers therefore have different genera.

## Physical words and the two free directions

Write \(P,Q,R\in\mathbb Z[i]\) for the corresponding prime generators. The opposite pair of roots \(x,y\) with \(x^2+y^2=2e^2\) is represented by \(x+iy\), a unit times \( (1+i)\) times the Gaussian index word of norm \(e^2\). Squaring the word and taking the signed imaginary part gives the offset \(x^2-e^2\). Write \(C_j=P^{2j}\bar P^{16-2j}\), \(Z=Q^4\), \(W=R^4\). Conjugating a whole squared word reverses its offset sign and complements its indices. This orients every \(r\)-column to \(W\).

Order the offsets as \((a,b,c,d)=(a,b,a+b,a-b)\). Each signed stripped column is \(V_k=\epsilon_k C_{j_k}Z\) or \(\epsilon_k C_{j_k}\bar Z\), with the choice recorded by a mask \(m_k=+1\) or \(-1\). Put
\[
 F=V_2-V_0-V_1,\qquad H=V_3-V_0+V_1.
\]
The two edge equations are \(\operatorname{Im}(WF)=\operatorname{Im}(WH)=0\). Their determinant is \(\operatorname{area}(F,H)=0\), a homogeneous quadratic \(AX^2+BXY+CY^2\) in \(Z=X+iY\). The odd real parts of the three signed words forming \(F\) imply that \(\operatorname{Re}F\) is odd. The direction of \(W\) is therefore exactly the line of \(\bar F\) whenever the determinant vanishes.

The two physical reflections act on the signed offsets by \((a,b,c,d)\mapsto(b,a,c,-d)\) and \((a,-b,d,c)\). On exchanging \(q,r\), conjugate the negative mask columns, multiply their projection signs by \(-1\), and retain the same mask. Complementing the entire \(p\) row and replacing \(P\) by \(\bar P\) sets its interior index to 5 or 7. Conjugation of \(Q\) sets \(m_0=1\). Central inversion sets \(\epsilon_0=1\). Two identical pairs \((j_k,m_k)\) force equal absolute offsets. After pruning them the remaining 1,536 normalized layouts split into 192 orbits of size eight under the two reflections and the free-prime swap. [Symbolic replay](../evidence/WitnessQuarticOddInterior.py)

For recovery, use the exact homogeneous quadratic formula, including the projective point at infinity on a degree drop. For each primitive integer direction, test its two signs by taking two successive exact Gaussian square roots. An odd primitive generator has primitive fourth power, so the two signs suffice. Repeat at the direction of \(\bar F\) for \(W\). For any completion use the four displacements to reconstruct the nine integers, check every integer square root and every line sum separately, then check positivity and distinctness. [Fourth-power primitivity](../lean/MagicSquareResearch/WitnessResidualFourBlock.lean) · [Point and recovery replay](../evidence/WitnessQuarticOddInteriorSearch.py)

## Discriminant and exceptional fibers

In the chart \(P^2=(\operatorname{Re}P^2)(1+iu)\), the \(p\)-coefficients are
\[
 (1+iu)^j(1-iu)^{8-j}
\]
up to a common nonzero real scale. The quadratic coefficients are polynomials in \(u\). Remove their gcd and factor \(\Delta=B^2-4AC\). A physical generator \(P=x+iy\) has opposite coordinate parity and neither coordinate zero. Its slope \(u=2xy/(x^2-y^2)\) is finite and differs from \(0,\pm1\). Factorization over \(\mathbb Z\) and exact rational-root extraction give \(u=0\) as the sole rational content root, \(u=\pm1\) as the only rational discriminant zeros after removing content, and \(u=0,\pm1\) as the union of possible rational leading coefficient zeros. Thus there are no physical identity, degree-drop or double-root fibers. In particular all possible physical \(Z\) directions are accounted for by testing the square class of \(\Delta\) and then applying the quadratic formula.

| Interior | Distance from 4 | Core degree 28 | Core degree 30 | Core degree 32 |
| --- | ---: | ---: | ---: | ---: |
| Corner | 1 | 28 | 4 | 16 |
| Corner | 3 | 36 | 4 | 8 |
| Edge | 1 | 8 | 8 | 32 |
| Edge | 3 | 12 | 8 | 28 |

The primitive discriminants have squarefree cores of degrees 28, 30 and 32 in \(u\). Substitute \(u=2v/(1-v^2)\), \(v=y/x\), and factor the homogenized polynomial once more. The resulting core degrees are respectively 56, 60 and 64, so the square-value curves for \(P\) have genera 27, 29 and 31. These curves encode the rational direction of \(Z\). Fourth-power recovery of \(Z,W\) imposes the remaining conditions. [Factorization and exceptions](../evidence/WitnessQuarticOddInteriorFactor.log)

## Height-free obstruction at the interior prime

An interior edge is impossible whenever \(2\) and \(-2\) are both non-fourth-powers modulo \(p\). This includes every \(p\equiv5\bmod8\), since \(2\) is a quadratic nonresidue and \(-1\) a quadratic residue. For \(p\equiv1\bmod8\) it excludes precisely the \(p\) for which \(2^{(p-1)/4}\not\equiv1\bmod p\) as far as this test alone is concerned.

Here is the reduction, also valid modulo \(p^{2h}\) where \(h=\min(j,8-j)\) for the interior index. Choose a root \(i_0\) of \(-1\) modulo \(p^{2h}\) so that \(P^+\) vanishes modulo \(p\), where \(A^+,A^-\) denote evaluation of a Gaussian word at \(i=i_0,-i_0\). The root lifts since \(p\) is odd. \(P^-\) is a unit, and \(P^+P^-=p\) gives the needed divisibility of \(P^+\). The interior word vanishes in both evaluations modulo \(p^{2h}\). At an extreme column one evaluation vanishes, and the other is a unit of the form \((P^-)^{16}(Q^\eta R^\theta)^4\) for \(\eta,\theta\in\{+,-\}\). Applying \(\operatorname{Im} A=(A^+-A^-)/(2i_0)\) shows that the three extreme offsets have a common unit scale times signed fourth powers. If one edge offset is zero, the other is twice the first corner. Dividing the two expressions shows \(2=\pm z^4\) for a unit \(z\). The field implication is checked by Lean. [Lean statement](../lean/MagicSquareResearch/WitnessQuarticOddInterior.lean) · [Kernel audit](../evidence/WitnessQuarticOddInteriorLean.log)

For an interior corner, the three extreme offsets agree up to sign modulo \(p^{2h}\). In a layout without repeated offsets their three evaluation pairs \((\eta,\theta)\) are distinct. In fact \(\theta\) determines the extreme \(p\)-index and \(\eta\) then determines the \(q\)-mask. Any three different vertices of the two-by-two array contain a pair differing only in \(\eta\) and a pair differing only in \(\theta\). Thus \((Q^+/Q^-)^4\) and \((R^+/R^-)^4\) must both equal \(\pm1\) modulo \(p^{2h}\). Equivalently, both \(\operatorname{Im}(Q^8)\) and \(\operatorname{Im}(R^8)\) vanish modulo \(p^{2h}\). For \(p\equiv5\bmod8\), the minus sign is impossible modulo \(p\), so already \(\operatorname{Im}(Q^4)\) and \(\operatorname{Im}(R^4)\) vanish modulo \(p^{2h}\).


The corner congruences give size restrictions on both free primes. If the sign of \((Q^+/Q^-)^4\) is plus, \(p^{2h}\mid \operatorname{Im}(Q^4)\). With the minus sign, \(p^{2h}\mid \operatorname{Re}(Q^4)\). Both coordinates are nonzero and have magnitude strictly less than \(q^2\). The same reasoning at \(R\) gives \(q,r>p^h\). For \(p\equiv5\bmod8\), write \(Q=x+iy\) and factor \(\operatorname{Im}(Q^4)=4xy(x-y)(x+y)\). An odd \(p\ne q\) divides at most one of the four factors since \(x,y\) are coprime. One factor has magnitude at least \(p^{2h}\), and every factor has magnitude less than \(\sqrt{2q}\). Consequently \(q,r>p^{4h}/2\) in this residue class, with no restriction on the sizes of the three primes in the argument.


## Exact search and the positive recovery control

The census has 72 distinct square cores, shared by two or four orbits each. The replay evaluates the homogeneous core exactly after substituting \((x^2-y^2,2xy)\). It tests residues first and an integer square second. For each square it can recover the unbounded \(Q,R\) directions with the two exact fourth-power checks. Normalize \(P=x+iy\) by a Gaussian unit so that \(x>|y|>0\). Both signs of \(y\) are included for coprime coordinates of opposite parity with prime norm.

| Orbits | Range of \(x\) | Signed generators | Orbit and generator tests | Survived residues | Square discriminant |
| --- | ---: | ---: | ---: | ---: | ---: |
| All 192 | \(2\le x\le256\) | 8,138 | 1,562,496 | 151,508 | 0 |
| Orbit 9 | \(257\le x\le1{,}536\) | 208,562 | 208,562 | 16,476 | 0 |

Orbit 9 is the first orbit attaining the minimum genus whose origin branch separates all four offset magnitudes at first order. Its \(Q^4,R^4\) slopes start with \(-13u,11u\). The normalized offsets start with \((-10,-16,-26,6)u\), so positivity and distinctness both hold at sufficiently small nonzero real \(u\). The finite search excludes any completion in the stated ranges, with both free prime heights unrestricted. [Search audit](../evidence/WitnessQuarticOddInteriorSearch.log)

The full recovery control uses \(P=Q=2+i\), \(R=P^4\), \(p\)-indices \((1,0,0,0)\), \(q\)-mask \((-,+,+,-)\) and four positive projection signs. From the homogeneous direction \((7:-24)\), the replay recovers \(Q^4=-7+24i\) and then \(R^4=164833+354144i\). It verifies all nine roots and eight sums. The three different roots are 390,625, 1,953,125 and 2,734,375, and every line of squares sums to 11,444,091,796,875. The repeated offset magnitudes and shared prime support make this a control for the recovery and grid checks. [Control audit](../evidence/WitnessQuarticOddInteriorControl.log)


## A genus-three quotient for the corner branch

Orbit 188 has indices \((7,8,0,8)\), mask \((+,+,-,-)\) and projection signs \((+,-,-,-)\). Its \(Q^4,R^4\) slopes start with \(-13u,-3u\), giving normalized offset slopes \((-10,8,-2,-18)\). This branch has nine distinct positive real fields for sufficiently small nonzero \(u\). Its even reciprocal square core \(G\) has degree 28 and satisfies \(G(u)=u^{14}H(u^2+u^{-2})\), where
\[
H(t)=t^7-50t^6+4436t^5-103912t^4+1079856t^3-5339488t^2+12325312t-10653568.
\]
The replay verifies the identity and squarefreeness of \(H\), so the quotient \(Y^2=H(t)\) has genus three. At a hypothetical finite point with \(t\ge2\), use \(u^2=(t\pm\sqrt{t^2-4})/2\), both signs of \(u\), and the Gaussian square condition \(1+u^2\in\mathbb Q^{\times 2}\). These steps recover the possible \(P\) chart before the two fourth-power checks. Orbits 189–191 have the same square core. [Quotient and lift replay](../evidence/WitnessQuarticOddInteriorQuotient.py)

There are 2,550,010 reduced fractions \(t=a/b\) with \(1\le b\), \(2b\le a\le4{,}096\). The exact residue sieve leaves 184 fractions. Each fails the integer square test for \(b^8H(a/b)\). This excludes all lifts from these fractions on the four orbits sharing the core. The finite searches leave larger \(P\) generators in the other ranges and quotient points at larger rational height open, subject to the proven local restrictions. [Quotient audit](../evidence/WitnessQuarticOddInteriorQuotient.log)

## Reproduction

Run these in the workshop.

```sh
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessQuarticOddInteriorSearch.py control
lake build +MagicSquareResearch.WitnessQuarticOddInterior
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessQuarticOddInteriorSearch.py search 256 1536
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessQuarticOddInteriorQuotient.py 4096
```

The Lean audit checks the field implication used in the height-free edge argument. The Gaussian evaluation argument is written above. The polynomial factorization and finite ranges are exact Python computations.
