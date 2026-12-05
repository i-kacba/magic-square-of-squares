# Prime divisors of the center with four unit offsets

Fix a center entry $e^2$ and the four signed offsets $a,b,a+b,a-b$. Suppose each offset is coprime to $e$. For $e>1$ there is a positive, primitive integer magic grid with this center, nine distinct entries, and all entries square in every $\mathbb Z_p$ for $p\mid 2e$ if and only if every prime divisor of $e$ is $1\pmod4$ and at least 29. The construction uses the same integer entries at all these places. Squarehood in $\mathbb Z$ is still open.

## Counting the directions

Let $p\mid e$. The noncentral entries modulo $p$ are the four offsets and their negatives. For odd $p$, division of opposite square units forces $-1$ to be a square, so $p\equiv1\pmod4$. At $p=2$ the three values $a,b,a+b$ cannot all be units. For a split prime write $\chi$ for its quadratic character, extended by zero at zero. Choose any square unit $a$ and put $t=b/a$. Then the four offsets are square units precisely when $\chi(t)=\chi(t-1)=\chi(t+1)=1$.

Let $N_p$ count these ratios and $S_p=\sum_t\chi(t(t-1)(t+1))$. Expansion of $\prod_{h=-1}^{1}(1+\chi(t+h))$ and summation over $t$ gives $p-3+S_p$. Each of the three single-character sums vanishes and each pair sum equals $-1$. The terms at $t=0,1,-1$ contribute $4,2(1+\chi(2)),2(1+\chi(2))$ respectively. All other terms contribute eight or zero. Hence

$$8N_p=p-11-4\chi(2)+S_p.$$

For a quartic character $\psi$, substitution of $u=t^2$ expresses $S_p$ as $J+\overline J$ with $J=J(\psi,\chi)$ a Jacobi sum of norm $p$. In particular $S_p^2\le4p$. This proves $N_p>0$ for $p\ge29$. A finite check excludes the three smaller split primes $5,13,17$. [Jacobi sum proof](../lean/MagicSquareResearch/CenterPrimeTrace.lean) · [Count and bound](../lean/MagicSquareResearch/CenterPrimeDirections.lean)

Pairwise distinctness can already be arranged over the residue field. For a unit direction the only additional ratios giving a collision are $\pm2,\pm1/2$. For $p\ge65$ the count gives $N_p>4$. Direct finite proofs cover the five split primes from 29 through 64. The kernel checks the nine entries in the order of the magic grid. [Separated directions](../lean/MagicSquareResearch/CenterPrimeSeparated.lean) · [Nine distinct residues](../lean/MagicSquareResearch/CenterPrimeGrid.lean)

## One grid for all center primes

Take $a=16$ and $b=16B$. For each $p\mid e$, select a unit direction $t_p$. The Chinese remainder theorem produces $3\le B\le e+2$ with $B=t_p\pmod p$ for every such $p$. This bound gives positive entries since $e\ge29$. The coefficients $1,B,1+B,1-B$ give distinct nonzero absolute offsets over the integers. Any common prime factor of the entries would divide both $e$ and 16. At an odd center prime every noncentral entry lifts by Hensel from a square unit, and the central entry is $e^2$. At 2 all entries have the form $e^2+16u$ with $e$ odd. This proves the claimed simultaneous existence. The converse for arbitrary integer offsets uses only their coprimality with $e$ and squarehood of the entries modulo each $p\mid e$. [CRT and Hensel proof](../lean/MagicSquareResearch/CenterPrimeLocal.lean) · [Construction](../lean/MagicSquareResearch/CenterPrimeLocalAll.lean) · [Exact criterion](../lean/MagicSquareResearch/CenterPrimeLocalCriterion.lean)

Distinct residues are certified by a separate finite-field theorem. The simultaneous construction asserts distinctness of the integer entries and squarehood at the specified places. A global witness also requires nine integer square roots. [Kernel audit](../evidence/logs/CenterPrimeLocalCriterion.log)
