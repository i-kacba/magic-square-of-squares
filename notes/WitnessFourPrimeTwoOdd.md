# Two odd interior indices in a squared center row

Every one of the six placements of the two odd indices in the \(p\) row of a primitive center \(e=p^2qrs\) is excluded. The argument includes every orientation, every choice of index \(1\) or \(3\) within each marked column, and every remaining row rank.

For \(N(P)=p\), the Gaussian factor at index \(j\) in the depth-two word is \(P^j\bar P^{4-j}\). At either \(j=1\) or \(j=3\) it contains \(P\bar P=p\). Its squared word has an imaginary component divisible by \(p^2\). The absolute-value identification with the physical displacement preserves this divisibility.

The four displacements have the eight-line normal form \(a,b,a+b,a-b\). The determinants of any two of their coefficient vectors are \(\pm1\) or \(\pm2\). Thus any two vanish modulo the odd prime \(p\) only if both \(a,b\) vanish. Since \(p\mid e\), all nine cells are divisible by \(p\), contradicting primitivity. In a square-valued grid the prime would also divide all nine roots. This argument uses the existing complete four-direction lemma. [Lean proof](../lean/MagicSquareResearch/WitnessFourPrimeTwoOdd.lean) · [Kernel audit](../evidence/WitnessFourPrimeTwoOddLean.log)

The disjoint cubed-center experiment continues the witness search at \(e=p^3qrs\). [Cubed-center report](WitnessFourPrimeCubedOdd.md)

