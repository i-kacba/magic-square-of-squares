# Hadamard class of the four all-unit prime rows

The class with index 4 in [FourPrimeAllUnit.md](FourPrimeAllUnit.md) admits two integer square conditions, one for each complementary pair of prime rows. It also satisfies a center-prime congruence involving the product of the three fourth-power ratios. That congruence excludes class 4 at any center divisible by 401, 433, or 641, with arbitrary other prime factors and no height bound.

## Two square discriminants

After a legal row and column switch write the four generator fourth powers as $A,B,C,D$ and put

$$
P=AB,\quad Q=A\bar B,\qquad R=CD,\quad S=C\bar D .
$$

These pairs correspond to the angles $U,W,V,Z$ in the order $P,Q,R,S$. The four projections are the imaginary parts of $PR,P\bar R,QS,Q\bar S$. Write $a=P_iR_r$, $b=P_rR_i$, $t=Q_iS_r$, and $u=Q_rS_i$.

The corner projections are $a+b,a-b$ and the edge projections are $t+u,t-u$. The two board equations, with the original absolute values, imply

$$
t^2+u^2=2(a^2+b^2),\qquad (t^2-u^2)^2=16a^2b^2 .
$$

Thus $(t^2,u^2)=((a+b)^2,(a-b)^2)$ or the reversed assignment. Both relative signs and all independent projection sign choices are covered. For $(r,s)=(R_r,R_i)$, $(v,w)=(S_r,S_i)$, and $N=r^2+s^2=v^2+w^2$, the equality of the norms of $P$ and $Q$ gives the binary quadratic form with coefficients

$$
A_0=r^2N-v^2w^2,\quad B_0=rs(w^2-v^2),\quad C_0=s^2N-v^2w^2 .
$$

Changing the relative sign negates $B_0$. Its discriminant, with the factor four removed, is

$$
B_0^2-A_0C_0=v^2w^2\left((r^2-s^2)^2-(vw)^2\right).
$$

A nonzero rational solution makes the expression in parentheses an integer square. Interchanging the two equal-norm pairs gives the second condition. The cases with $vw=0$ give a square directly. [Algebra](../lean/MagicSquareResearch/FourPrimeHadamard.lean) · [Physical switching and original-board corollary](../lean/MagicSquareResearch/FourPrimeHadamardPhysical.lean)

## Congruence at a center prime

For $p=16m+1$ select a split evaluation with $\iota^2=-1$ in $\mathbf F_p$. At the row with norm $p$, one of the two conjugate factors evaluates to zero. Consequently each projection, after scaling by $2\iota$, is a signed fourth power. Across the four surviving monomials the live factor in this row occurs four times. Each other row contributes its two conjugate factors twice each. The scaled product of all four projections is therefore an eighth power. The relevant exponents are even, so the projection signs drop out.

Using the two board equations, the ratio $z=y/x$ in a switched layout must satisfy

$$
z^{4m}=(1+z)^{4m}=(1-z)^{4m}=1,\qquad
\big(z(1-z^2)\big)^{2m}=1 .
$$

The three fourth-power equations have solutions at 401, 433, and 641. The last equation eliminates every one of them. The original-board theorem applies to a primitive distinct positive-square grid with the all-unit hypothesis and any of these three primes among the four factors of its center root. [Split proof and kernel certificates](../lean/MagicSquareResearch/FourPrimeHadamardResidues.lean)

## Controls and what remains

- The primitive equal-norm coordinates $(559,456)$, $(721,24)$ give the nonzero square $103103^2$ in the discriminant. Equal norms and primitive coordinates alone do not rule out the condition.
- For generator norms 29 and 37, the choice $5+2i,1-6i$ gives a common divisor 31 of $P_r^2-P_i^2$ and $Q_rQ_i$. It also gives a negative discriminant. Thus even distinct prime norms with product 1 modulo 8 do not justify splitting the discriminant into coprime factors.
- The fourth-power tests have a survivor $z=178$ at 401. The full local test has a survivor $z=15$ at 113. These are residue controls, with no claim that they lift to a grid.
- The exact integer sample with 300 prime generators and 44,850 pairs found no square discriminant in either orientation. Its finite extent gives no bound on the problem. [Lean controls](../lean/MagicSquareResearch/FourPrimeHadamardControls.lean) · [Exploratory computations](../evidence/FourPrimeHadamardControl.py) · [Output](../evidence/logs/FourPrimeHadamardControl.log)

Each fixed equal-norm pair gives a binary quadratic condition on the other pair. An unrestricted exclusion or a reduction to a single fixed curve remains open here.

