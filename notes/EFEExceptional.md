# Exceptional-prime reductions for the four EFE matrices

Let the center root be $e=p^2qr$, with distinct split primes $p,q,r$. This note covers the four residual EFE classes for the primitive nine-distinct-positive-squares problem. The exceptional components at $p$ and $r$ exclude one relative corner sign for the first three classes. The first exclusion uses a congruence certificate for a norm quotient. The third uses the workshop's primitive center balance. Attribution is Kacper / i-kacba for `MagicSquares.exists_magic_square_squares`. [Class table at the source pin](https://github.com/uwe-schwarz/magic-squares-of-squares/blob/d35c18fd28ed6606e3d0c26c833c2fc2f8c73491/research/coupled-p2qr-scan/class_table.h) · [Local inequalities](https://github.com/uwe-schwarz/magic-squares-of-squares/blob/d35c18fd28ed6606e3d0c26c833c2fc2f8c73491/research/prime-support/three-block-p2qr.md)

## Signed local layout

The columns are the two corners followed by the two edges. In each class the weights in the $p$ row are $(-2,-2,-1,-2)$. In the two remaining rows, `0` means −1, `1` means +1 and `*` means 0. `EFEExceptionalAudit.py` reads the pinned source table and derives the signed component columns by testing the exponents of the killed Gaussian generator. The table contains 134 entries, 16 residual entries and these four residual EFE entries. [Canonical table](https://github.com/uwe-schwarz/magic-squares-of-squares/blob/d35c18fd28ed6606e3d0c26c833c2fc2f8c73491/research/coupled-p2qr-scan/class_table.h) · [Audit output](../evidence/logs/EFEExceptionalAudit.log)

Take Gaussian generators $a,b,c$ of norms $p,q,r$. The Gaussian column $w_j$ is the product of factors $z^{k+m}\bar z^{k-m}$ over the three rows, with block exponent $k$ and weight $m$. Let $d_j=\operatorname{Im}(w_j^2)$. Both corner orders and both edge orders are expressed by the signed layout, for some $\epsilon,\eta,\delta\in\{1,-1\}$,

$$
d_2=\epsilon(d_0+\delta d_1),\qquad
d_3=\eta(d_0-\delta d_1).
$$

Indeed the independent signs of the two corners can be factored out as the common sign of the first corner and the relative sign $\delta$. Interchanging the physical edge order reverses the relative sign used in the representation, and interchanging the corners changes the allowed sign of the difference. The theorem `signed_layout` obtains the signs over the integers and `signed_diff` reduces the same signs at both places.

In the split evaluation $f_s$ at $s^2$, choose the component in which the square of the generator of norm $s$ vanishes and its conjugate is a unit. The images of all Gaussian generators of the other prime norms and their conjugates are units. Put $D_j=f_s(w_j)^2-f_s(\bar w_j)^2=2 f_s(i)d_j$. The normalized vector in the next table is $(D_0,D_1,D_2,D_3)/D_0$. In these components $D_0=f_s(\bar a)^8 f_s(\bar b)^4 f_s(\bar c)^4$ is a unit. The letters $U,X,Y$ are the respective images of $a/\bar a,b/\bar b,c/\bar c$ at the indicated place, used only when their denominators are units.

| Matrix | Modulo $p^2$ | Modulo $r^2$ |
|---|---|---|
| A `I2:0000/0011/01*0` | $(1,Y^4,0,X^4)$ | $(1,-U^8X^4,0,X^4)$ |
| B `I2:0000/0011/010*` | $(1,Y^4,0,X^4Y^2)$ | $(1,-U^8X^4,U^2X^4,0)$ |
| C `I2:0000/0101/00*1` | $(1,X^4,0,X^4Y^4)$ | $(1,X^4,0,-U^8)$ |
| D `I2:0000/0101/01*0` | $(1,X^4Y^4,0,X^4)$ | $(1,-U^8,0,X^4)$ |

At a vanishing column 2, the normalized corner 1 equals $-\delta$ and edge 3 equals $2\eta$. At a vanishing column 3, corner 1 equals $\delta$ and edge 2 equals $2\epsilon$. Dividing or cancelling only units gives both requirements at each place.

| Matrix | Modulo $p^2$ | Modulo $r^2$ |
|---|---|---|
| A | $Y^4=-\delta,\quad X^4=2\eta$ | $X^4=2\eta,\quad 2U^8=\delta\eta$ |
| B | $Y^4=-\delta,\quad X^4Y^2=2\eta$ | $U^2X^4=2\epsilon,\quad 2U^6=-\delta\epsilon$ |
| C | $X^4=-\delta,\quad Y^4=-2\delta\eta$ | $X^4=-\delta,\quad U^8=-2\eta$ |
| D | $2Y^4=-\delta\eta,\quad X^4=2\eta$ | $U^8=\delta,\quad X^4=2\eta$ |

The full-prime projection convention uses signs $(s,t,v)$ in $P_0+sP_1=tP_2$ and $P_0-sP_1=vP_3$. The relation is $d_j=P_j$ when the $q$-weight is negative and $d_j=-P_j$ when it is positive. Consequently $(\delta,\epsilon,\eta)=(s,-t,-v)$ for A and B, and $(\delta,\epsilon,\eta)=(-s,t,-v)$ for C and D. [Full-prime frame](../lean/MagicSquareResearch/ExtremePrimeFrame.lean)

## Consequences

If a Gaussian generator $z=x+iy$ of norm $t$ satisfies $(z/\bar z)^4=1$ in a component modulo an odd prime square $s^2$, then $(z/\bar z)^2=\pm1$ in that component. The product of its differences from $1$ and $-1$ vanishes, and one factor is a unit because their difference is $2$. Thus $s^2$ divides one of $x,y,x-y,x+y$. These integers are nonzero for a generator of an odd split prime, and the square of each is at most $2t$. This yields $s^4\le 2t$.

- **A, $\delta=-1$.** The $p$ component gives $Y^4=1$ and $p^4\le2r$. At $r$, put $Z=2a^8+\eta\bar a^8$. Its split image is zero, so $K=N(Z)/r^2$ is a positive integer at most $36$. If $a^8=x+iy$, then $N(Z)$ is $x^2+9y^2$ or $9x^2+y^2$. Each norm is congruent to $p^8$ modulo $8$. The two odd prime powers $p^8$ and $r^2$ are both $1$ modulo $8$, so $K$ is one of $1,9,17,25,33$. Modulo $9$ the norm is a square and $r$ is a unit. The products $17r^2$ and $33r^2$ are nonsquares in this ring. Modulo $5$, a zero norm would give $x^2=y^2$, hence $p^8=2x^2$, impossible because $p^8$ is a nonzero square. The doubled equation $X^4=2\eta$ at $p$ already excluded $p=5$.

  With $K=1$ or $9$, write $F=Z\bar c^2$. Both $F$ and $\bar F$ vanish in the chosen component at $r^2$, so both integer coordinates of $F$ are divisible by $r^2$. The quotient has norm $K$. Every Gaussian integer of norm $1$ or $9$ lies on an axis, so $Z\bar c^2=\pm\bar Z c^2$. At $p^2$, cancelling the surviving units gives $\eta=\pm2Y^2$. Squaring and using $Y^4=1$ yields $1=4$ modulo $p^2$, a contradiction.
- **B, $\delta=-1$.** Again $p^4\le2r$. The level-six skew gives $r^2\mid N(2a^6-\epsilon\bar a^6)$ and $0<N\le9p^6$, so $r\le3p^3$ and $p\le6$. The split-prime condition leaves $p=5$. The doubled edge equation $X^4Y^2=2\eta$ would then make $2$ or $-2$ a square modulo $5$.
- **C, $\delta=-1$.** The matching fourth powers give $p^4,r^4\le2q$. For $M=\max(p,r)$ this implies $M^8\le4q^2$. The primitive center balance gives $q^2<3(p^2r)^2\le3M^6$. Then $M^2<12$, whereas a split prime is at least $5$. [Primitive center balance](../lean/MagicSquareResearch/Balance.lean)

For C at either relative sign, the two axis congruences make both $p^2$ and $r^2$ divide the same coordinate of $b^4$. It is the imaginary coordinate for $\delta=-1$ and the real coordinate for $\delta=1$. Both coordinates are nonzero by reduction at the Gaussian prime of norm $q$. The product $(pr)^2$ therefore divides a nonzero integer of absolute value at most $q^2$, giving $pr\le q$.

For A and D the shared doubled sign makes $(pr)^2$ divide $N(b^4-2\eta\bar b^4)$. This norm is nonzero and at most $9q^4$, so $pr\le3q^2$. The two-place argument gives relative bounds and sign exclusions. It leaves the positive relative sign in A, B and C, both signs in D and an absolute bound on the center open.

## Exact hypotheses

The exceptional-component statements use the three Gaussian norms $N(a)=p$, $N(b)=q$, $N(c)=r$ and an integer orientation of the displayed canonical columns. The prime variables are pairwise distinct and prime. The mathematical signs are $(\delta,\epsilon,\eta)$ in the displayed order.

- A excludes $\delta=-1$ under $p,r\equiv1\bmod4$. The proof derives $p\ne5$ from the doubled equation. The condition $r\equiv1\bmod4$ supplies oddness and $r\ne3$ for the quotient certificate.
- B excludes $\delta=-1$ under $p\equiv1\bmod4$ and odd $r$.
- C excludes $\delta=-1$ for odd $p,q,r$, $p\ge5$ and $q^2<3(p^2r)^2$. For a primitive grid of nine distinct positive squares with center root $p^2qr$, `third_negative_grid` supplies these inequalities and parity from the grid itself.
- The joint upper bound $pr\le q$ on C uses odd $p,q,r$. The bound $pr\le3q^2$ on A and D uses odd $p,r$. Both involve the same orientation at the two places.

The four dyadic exclusions require distinct odd primes $p,r$, $N(a)=p$, $N(c)=r$, the same signed layout, and $b^4\ne0$. At an actual center the condition $b^4\ne0$ follows from $N(b)=q>0$. The excluded triples in the physical sign convention are $(+,+,-)$ and $(-,-,+)$ in A, and $(+,+,+)$ and $(-,+,+)$ in C. The first pair is $\epsilon=\delta,\eta=-\delta$ and is covered by `first_dyadic_signs_excluded`. The second is $\epsilon=\eta=1$ and is covered by `third_dyadic_signs_excluded`. Both theorems use `signed_avoids_dyadic` to select the determinant for the given orientation. [Sign bridge](../lean/MagicSquareResearch/EFEExceptionalFrame.lean) · [Dyadic exclusion lemma](../lean/MagicSquareResearch/EFEDyadicFactor.lean)

## Reproduction

`EFEExceptionalPhase.lean` verifies the two signed reductions. `EFEExceptionalWeights.lean` connects the explicit columns with the canonical weights and unordered physical pairs. `EFEExceptionalBounds.lean` and `EFEExceptionalGrid.lean` give the local sign restrictions for B and C. `EFEExceptionalSmallQuotient.lean` and `EFEExceptionalFirst.lean` exclude the negative sign in A and `EFEExceptionalJoint.lean` proves both joint bounds. `EFEExceptionalFrame.lean` transports the same signed orientation to the full-prime determinant and calls the existing dyadic lemma.

Build `EFEExceptionalPhase` before `EFEExceptionalWeights` and `EFEExceptionalBounds`. `EFEExceptionalGrid` and `EFEExceptionalJoint` depend on `EFEExceptionalBounds`. `EFEExceptionalFirst` depends on `EFEExceptionalJoint` and `EFEExceptionalSmallQuotient`. `EFEExceptionalFrame` depends on `EFEExceptionalWeights`, `EFEExceptionalJoint` and `EFEDyadicFactor`. Each module was checked with Lean on the verification machine. [Source audit](../evidence/logs/EFEExceptionalAudit.log) · [File digests](../evidence/logs/EFEExceptionalSHA256.txt)
