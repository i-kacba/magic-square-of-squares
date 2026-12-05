# Recovered square tests at denominator primes of the edge 24/25

## The first test over the rationals

Use the upper cover from [EdgeTwoGlobalLift.lean](../lean/MagicSquareResearch/EdgeTwoGlobalLift.lean) and the coupled quartics from [EdgeCoupledQuartics.lean](../lean/MagicSquareResearch/EdgeCoupledQuartics.lean). Write \(R=A/D\), \(S=B/D\), \(U=C/D\) in lowest terms, \(m=1309A^4\), and \(N=6545(ABC)^2\). The cubic identity gives \(|y|D^6=N\).

The product of \(50+(t^2-247401)/|y|\) and \(50-(t^2-247401)/|y|\) is \((2v)^2\). The first recovered test asserts that the larger of the two is square and this value is positive, so their product makes the other one square. Multiplication by \((DN)^2\) therefore gives the integer square
\[
  N(50ND^2+m^2-247401D^8).
\]
At a prime \(p\mid D\) its reduction is \(Nm^2\), with \(A,B,C,6545,m\) units. Thus 6545 is a square unit.

The two fourth-power residues make 1309 square because \(1309=77\cdot17\). Dividing 6545 by this unit gives the square class of 5. The ratio \(17/5\) then makes 17 square. The factor at 49 has class 35, so reducing \(35(m-49D^4)\) gives the square \(35\cdot1309 A^4\) and makes 7 square. The unit 11 is also square, since \(77/5\) is a fourth power and \(77=7\cdot11\). [Kernel theorem and exact hypotheses](../lean/MagicSquareResearch/EdgeDenominatorTests.lean)

## The completed local branch

Set \(z=1/R\), \(b=S/R\), \(c=U/R\), \(Y=z^6y\), \(V=z^2v\). In the pole disk \(z\in p\mathbb Z_p\), the equations become
\[
 5b^4=77+3z^4,\qquad 5c^4=17+63z^4,\qquad
 Y=\pm6545(bc)^2,\qquad (2YV)^2=\prod_{j=0}^3 F_j(z),
\]
where the four factors are \(5049z^4-1309,\ 1309+2499z^4,\ 1309+99z^4,\ 1309-49z^4\), in the classes \(935,238,22,35\), respectively. The real inequalities of the rational edge cover are separate from this p-adic disk.

For either sign \(\epsilon=\pm1\), multiply each signed recovered test by the square of \(zY\) for the first test or \(2zY\) for the other two. Its reduction at \(z=0\) is respectively
\[
  \epsilon\,1309^2\overline Y,\quad
  2\epsilon\,1309^2\overline Y,\quad
  2\epsilon\,1309^2\overline Y.
\]
At the denominator primes, \(-1\) and 2 are nonzero squares. The normalized quantities are units. Hensel lifting gives the same necessary and sufficient condition for all three tests on the whole punctured disk, namely that \(\overline Y\) be square. In particular the other two tests add no independent local square class and no higher residue obstruction there. The unscaled tests have valuation \(-2v_p(z)\). [Hensel equivalence in the p-adic field](../lean/MagicSquareResearch/EdgeDenominatorTestsPadic.lean)

For odd \(p\nmid6545\), the disk occurs over precisely the primes with the two fourth-power ratios and with \(-1,2,5,7,11,17\) square. To see the residue conditions explicitly, the quartics give \([77]=[17]=[5]\) and \([1309]=1\). The four factor equations at zero then require the classes of \(-935,238,22,35\) to be square. The last forces \([7]=[5]\), so \([11]=1\), and the first two force \([-1]=[2]=1\). The tests supply \([6545]=1\), hence \([5]=[7]=[17]=1\). Conversely, these classes make all four leading factor quotients squares. In this direction the respective quotients are \(-7/5,11/2,119/2,187/5\).

Each choice of nonzero fourth roots for \(b,c\) in the residue field lifts uniquely for each \(z\in p\mathbb Z_p\), because the derivatives \(20b^3,20c^3\) are units. Either sign of \(Y\) is then available. The square roots for the upper-cover factors and the two choices of \(V\) lift by the same unit-root criterion. This gives sixteen choices of the quartic roots and two signs each for \(Y\) and \(V\), without counting the auxiliary square roots of the factors and tests. The Lean lifting theorem takes the leading factor roots as residue data. `pole_factor_residue_roots` supplies those roots from the six listed square classes. [Kernel residue and lifting statements](../lean/MagicSquareResearch/EdgeDenominatorTestsBranch.lean)

There is also a simple description of the image in \(v\). Choose \(V_0\) with \(V_0^2=-1309/4\). Then the image of the punctured disk consists of \(v\) with \(v_p(v)<0\) and \(v/V_0\) square in \(\mathbb Q_p\). The sign of \(V_0\) leaves this set unchanged. For the forward direction \(V/V_0\) is a square unit, since its reduction is \(1\) or \(-1\). For the converse write \(X=z^4\), \(H(X)=1309(1309+51X)(1309+4851X)\), and let \(W(X)\) be the displayed quartic product in \(X\). The equation \(4XH(X)=v^{-2}W(X)\) has a unique small root by Hensel, with derivative \(4H(0)\) a unit. The quotient \(X/(V_0/v)^2\) is a unit reducing to 1, hence is a fourth power. Thus \(X=z^4\) for some \(z\in p\mathbb Z_p\), and one chooses \(V=vz^2\). This projection description uses Hensel in prose. It concerns a local disk and gives no rational-point conclusion.

## Controls

- At 97 the old leading conditions hold. The fourth-power roots are 21 and 3, and the four factor equations have nonzero residue roots. The value 6545 is a nonsquare. [Finite residue calculation](../evidence/logs/EdgeDenominatorTestsResidues.log)
- At 1409 the roots 55 and 43 and the listed square classes admit the completed disk. For \(z=1409\), all the normalized equations and three square roots are certified modulo \(1409^5\). The generic Hensel theorem supplies actual p-adic lifts. The 352nd powers of the reductions of 6545 and of the second and third normalized tests are all \(-1\bmod1409\). Fermat's little theorem therefore rules out fourth powers for these three accepted units. The unscaled tests at this parameter have valuation \(-2\). [Finite control and lifting statements](../lean/MagicSquareResearch/EdgeDenominatorTestsBranch.lean)

The rational-point question for \(D>1\) remains open.

## Kernel audit

The three Lean modules were checked with Lean 4.33.1 on the verification machine. The `#print axioms` output uses only `propext`, `Classical.choice`, and `Quot.sound`. The source files and logs have identical SHA-256 hashes on both machines.

- [Version](../evidence/logs/EdgeDenominatorTestsVersion.log)
- [Rational theorem](../evidence/logs/EdgeDenominatorTests.log)
- [p-adic equivalence](../evidence/logs/EdgeDenominatorTestsPadic.log)
- [Leading roots, lifting, and finite controls](../evidence/logs/EdgeDenominatorTestsBranch.log)
