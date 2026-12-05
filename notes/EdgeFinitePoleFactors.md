# Upper-cover factors at finite poles

Let \(R=A/D\), \(S=B/D\), \(U=C/D\) be reduced, with the common positive denominator from [EdgeCoupledQuartics](../lean/MagicSquareResearch/EdgeCoupledQuartics.lean). If a prime divides one numerator, it cannot divide \(D\). The four factor equations from [AffineCover](../lean/MagicSquareResearch/EdgeTwoGlobalLift.lean) have coefficients \(935,238,22,35\), in the order \(5049-t,t+2499,t+99,t-49\).

For each factor \(f\) with coefficient \(a\), \(aD^4f(t)\) is an integer square. Reduce it modulo \(p\) and cancel the nonzero square \(D^4\). The resulting raw statement is \(\operatorname{IsSquare}(a f(t_0))\) in \(\mathbf F_p\), including at coefficient primes. The three centers follow from \(tD^4=1309A^4\), \((t+51)D^4=85B^4\), and \((t+4851)D^4=385C^4\).

| Vanishing numerator | \(t_0\) | Square classes of the four factors divided by their coefficients | Square multipliers in the raw products |
|---|---:|---|---|
| \(A\) | \(0\) | \(15,\ 42,\ 2,\ -35\) | \(561,\ 119,\ 33,\ 7\) |
| \(B\) | \(-51\) | \(165,\ 14,\ 66,\ -35\) | \(170,\ 204,\ 4,\ 10\) |
| \(C\) | \(-4851\) | \(85,\ -714,\ -6,\ -35\) | \(330,\ 28,\ 132,\ 70\) |

Each raw product equals the indicated class times the square of the indicated multiplier. The normalized table is valid for \(p\nmid39270=6\cdot6545\). For \(p\equiv1\bmod8\), the additional condition is \(p\nmid6545\). See [EdgeFinitePoleFactors](../lean/MagicSquareResearch/EdgeFinitePoleFactors.lean).

Given the two fourth-power conditions and \(p\equiv1\bmod8\), the four cover classes impose no additional condition on \(A\), just \(\operatorname{IsSquare}(7)\) on \(B\), and just \(\operatorname{IsSquare}(3)\) on \(C\). In the group of square classes, the quartics give \([3]=[5]=[7]\) on \(A\), \([5]=0,\ [3]=[7]+[11]\) on \(B\), and \([7]=[17],\ [3]=[5]+[7]\) on \(C\). Substituting these identities into the table gives the stated simplifications.

## Coefficient primes

The coupled equations exclude all numerator disks at 5, 7 and 11. At 5 the \(A\) equation fails modulo 5. On the other two disks \(77C^4=17B^4+960D^4\) forces both \(B,C\) to vanish modulo 5 and then contradicts \(960D^4\not\equiv0\bmod25\). At 7 the \(B\) equation fails modulo 7. The second quartic links \(A,C\) modulo 7 and then contradicts \(63D^4\not\equiv0\bmod49\). At 11 the fourth-power conditions for each disk already fail. At 17 the existing numerator bounds exclude \(B,C\). See [EdgeFinitePoleFactorsBad](../lean/MagicSquareResearch/EdgeFinitePoleFactorsBad.lean) and [EdgePoleNumeratorPrimes](../lean/MagicSquareResearch/EdgePoleNumeratorPrimes.lean).

The \(A\) disk at 17 survives the coupled quartics and the four cover factors. If \(x=R\in17\mathbf Z_{17}\), write the first two equations as \(55r_0^2=297-77x^4\), \(14r_1^2=147+77x^4\), by cancelling 17. The last two retain coefficients 22 and 35. The cover root residues are \(6,6,8,6\), and the quartic root residues for \(S,U\) are \(6,2\). All six roots are simple. This is a local statement about the cover equations. The separate first physical test rules out this disk, with unit class \(-189/5\equiv3\bmod17\).

## Local lifting at good primes

Use the vanishing coordinate \(x\) as the disk parameter. In order \(A,B,C\), the two equations to lift are
\[
(5b^4,5c^4)=(77x^4+3,17x^4+63), \qquad
(77b^4,77c^4)=(5x^4-3,17x^4+960), \qquad
(17b^4,17c^4)=(5x^4-63,77x^4-960).
\]
Here \(b,c\) are the remaining coordinates in their original order. Simple roots of the fourth-power equations and the four factor equations lift independently throughout each disk. The formal lifting statements are in [EdgeFinitePoleFactorsPadic](../lean/MagicSquareResearch/EdgeFinitePoleFactorsPadic.lean).

For \(x\ne0\), set \(y=x^2Y\), \(Y=\pm6545(bc)^2\); the cubic equation follows from the three chart identities. Choose \(v=6545r_0r_1r_2r_3/y\) for the four factor roots \(r_i\). Their coefficients multiply to \(13090^2\), giving the quartic equation of the affine cover over \(\mathbf Q_p\).

The remaining argument for the signed physical tests is external to Lean. Multiply each test by \((g_iYx)^2\), with \(g=(1,2,2)\). The reduced value is \(g_i\sigma \overline Y\, N_i(t_0)\), where the \(N_i\) are the three numerators in [signedEdgeTest](../lean/MagicSquareResearch/EdgeDenominatorTestsPadic.lean). Each \(N_i(t_0)\) equals, up to sign, \(247401\), \(244800\), or \(23284800\), according to the disk. Since \(-1\) and \(2\) are squares for \(p\equiv1\bmod8\), all six signed tests are units after scaling and share one class per disk:
\[
6545\cdot247401\sim105,\qquad
6545\cdot244800\sim385,\qquad
6545\cdot23284800\sim1785.
\]
Thus the additional residue class, if square, gives actual roots of both signs by unit Hensel lifting. If it is nonsquare, no choice of signs or nonzero \(x\in p\mathbf Z_p\) can repair it. The chart excludes the singular endpoint \(x=0\) from this signed-test statement.

The explicit controls for \(p=3049,19441,12289\) on \(A,B,C\), respectively, use \(x=p\) and check the quartics, cubic, all four cover factors and all six scaled signed tests modulo \(p^5\). The coordinates and roots are in [EdgeFinitePoleFactorsControls.log](../evidence/EdgeFinitePoleFactorsControls.log).
