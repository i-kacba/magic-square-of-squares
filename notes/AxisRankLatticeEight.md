# The conditional eight-times-minimum bound on the good-19 axis

Let $m=e^2$, let $D$ be the parallel step and $S$ the transverse step on a primitive board, and suppose $19\mid S$ and $19\nmid D$. The physical points $P_i$ on $E_D:y^2=x^3-D^2x$ have abscissae $m+iS$, for $i=-1,0,1$. They are doubles. Let $v_i$ be their halves modulo torsion and $Q$ the squared canonical-height norm, with $Q(v)\ge L$ for nonzero vectors.

If the marked span has rank two and $Q(v_i)<8L$ on all three lines, then $v_3(S)=1$. Its primitive relation has one of the following patterns.

| Coefficient magnitudes | Magnitude at the physical midpoint $m$ | $v_2(S)$ |
| --- | --- | --- |
| $8,3,1$ | $3$ | $3$ |
| $5,4,1$ | $1$ | $4$ |
| $5,3,2$ | $2$ | $4$ |
| $5,3,2$ | $3$ or $5$ | $3$ |

In every surviving case $v_{19}(S)=v_{19}(B(5P_0))$, where $B$ is the square root of the reduced abscissa denominator. Thus $9\mid S$ or $32\mid S$ raises the good-19 threshold to exponent eight, with either the common bound $2e^2\le K_n^8$ or the separate bounds on the three largest reduced squares. Here the manuscript's height estimates give the strict inequalities $Q(v_i)<8L$. The local models below attain norm seven and show why the congruences alone leave the unconditional exponent open. [Manuscript](../paper/Manuscript.tex#L805)

For magnitudes $1,3,8$ the order $1,3,8$ up to reversal now holds at every height. At five a middle coefficient of magnitude one forces root content one. If $5\nmid e$, the smooth cusp modulo 25 excludes the resulting endpoint difference divisible by five. If $5\mid e$, translating by $(0,0)$ and using the formal logarithm gives the same contradiction at greater endpoint depth, while unequal leading square classes exclude smaller depth. Equal depth violates the square condition modulo five. The tables at 19 and 43 then give $19\mid S$, $19\nmid D$, $43\mid D$ and $S/e^2\equiv-20\bmod43$ in this order. The gcd of the two steps is $120$ if $5\nmid e$ and $24$ otherwise. The separate local models later in this note use only 2, 3 and 19. [Proof and tables, §3](../paper/Manuscript.pdf)

All three residual patterns satisfy $|S|\mid 7B(2P_0)B(120P_0)$. The extra factor seven can occur only for $2,3,5$ with three in the middle. Thus $43\mid S$ also gives exponent eight. Equal characters of the three line contents give exponent eight when $43\nmid D$. [Fixed-denominator corollary, §3](../paper/Manuscript.pdf)

## The primitive relation below squared norm eight

Scale $L$ to one. Orient the physical points to agree in reduction at 19, where their common image has order five. A dependent pair has distinct absolute indices on its primitive line, since equal absolute indices give equal physical abscissae after doubling. The length bound allows only indices one and two. The resulting signed relation is impossible on reduction to a common image of order five.

Let $\Lambda$ be the rank-two lattice and let $c=(c_-,c_0,c_+)$ be a primitive generator of the relation kernel, with $C=\sum_i c_i$. The nonzero signed minors in any lattice basis form a relation, and dividing their gcd gives $c$ up to sign. Doubling a lift of the relation on the halves yields $\sum_i c_iP_i=O$ because rational torsion is killed by two. Reduction at 19 and dyadic parity give $10\mid C$. In particular, if two coefficients are divisible by a prime $p$, then the third is a unit modulo $p$ by primitivity, so its vector lies in $p\Lambda$ and has squared norm at least $p^2$.

In a Gauss-reduced basis write $Q(x,y)=Ax^2+Bxy+Ey^2$ with $E\ge A\ge1$ and $0\le B\le A$. Then $x^2-|xy|+y^2\le 7$ for all three marked vectors. Each absolute coordinate is at most 3. A coordinate of magnitude 3 requires the other to be nonzero, and they cannot both have magnitude 3. If $xy\ge0$, the absolute coordinates sum to at most 3, with each axis vector having an absolute coordinate at most 2. Hence every pair determinant has magnitude at most 8. For two vectors with $xy<0$, choose positive first coordinates. Their determinant is a difference of two products in $[1,9]$. If one has $xy\ge0$, the determinant has magnitude at most 9, with equality requiring two nonzero coordinates on that vector and both absolute coordinates of the other vector equal to 3. Consequently $|c_i|\le8$.

When $C=0$, the first secant digits at 19 give $19\mid c_+-c_-$. The difference has absolute value at most 16, so $c_+=c_-$, giving the excluded signed group progression. Up to overall sign, $C$ is 10 or 20. [Secant congruence and group-progression obstruction](../paper/Manuscript.tex#L823)

### A coefficient of magnitude five

Orient the relation to make that coefficient $+5$ and call the opposite vectors $V,W$. Their coefficients sum to zero modulo 5 and are units by primitivity, so $V-W\in5\Lambda$. The vector $z=(V-W)/5$ is nonzero and primitive since $Q(z)<32/25$. Extend $z$ to a basis. The common second coordinate of $V,W$ has absolute value one, since its magnitude times five is their pair determinant. Choose it positive and adjust the second basis vector by a multiple of $z$ so that $|B|\le A=Q(z)$ in the new basis. Here $E\ge1$. Writing $V=(j+5,1)$, $W=(j,1)$ and completing squares gives
\[
 |j+B/(2A)|,\ |j+5+B/(2A)| < \sqrt{29/4},
\]
since $(8-E)/A+B^2/(4A^2)\le29/4$. Thus $j=-3$ or $-2$. Swap $V,W$ and negate $z$ if necessary to arrange $V=(2,1)$ and $W=(-3,1)$. Now $Q(W)<8$ gives $B>0$.

Writing $5U+aV+(C-5-a)W=0$ gives $U=(3(C/5-1)-a,1-C/5)$. When $C=10$, the first coordinate of $-U$ is $a-3$, which must lie between $-3$ and $2$ by $B>0$, $|B|\le A$, $A,E\ge1$. The endpoints $a=0,5$ would give a zero coefficient, leaving magnitudes $(5,4,1)$ and $(5,3,2)$. When $C=20$ or $-10$, the sign of $U$ can be chosen with second coordinate 3. Its first coordinate must then be $-1$ or $-2$. Indeed for $x\ge0$ one has $Q(x,3)\ge9$, and for $x\le-3$ the bound $Q(x,3)\ge A(x^2-3|x|)+9$ excludes it. The resulting endpoint coefficient magnitudes are 7 and 8. When $C=-20$, the second coordinate is 5, which is impossible since $Q(x,5)\ge25(E-B^2/(4A))>17$. The three possibilities containing 5 are $(5,4,1),(5,3,2),(5,7,8)$.

### The other coefficients

Without 5, a positive sum 20 requires all coefficients positive. The possibilities are $(4,8,8),(6,6,8),(6,7,7)$. The first two are imprimitive. The third would put a nonzero vector in $7\Lambda$.

For $C=10$ a coefficient of magnitude 8 must be $+8$. Its other two coefficients sum to 2, yielding $(8,1,1)$ or $(8,3,-1)$ after excluding magnitude 5 and all-even triples. The first is impossible by the triangle inequality. If there is a 7 and no 8, the coefficient is $+7$. The other two sum to 3, so after excluding zero, magnitude 5, two multiples of 3 or two multiples of 7, only $(7,1,2)$ and $(7,-1,4)$ remain. If all magnitudes are at most 6 and there is no 5, exactly two coefficients are odd by parity and primitivity. Their magnitudes are at most 3. The only sums of 10 are $(4,3,3)$ and $(6,3,1)$, both ruled out by the vector of squared norm at least 9 forced modulo 3.

## The local restrictions

Choose signs anew at each prime, comparing the ordinates with the central ordinate. Write $C_p$ for the resulting coefficient sum, $\Delta_p=c_{+,p}-c_{-,p}$, and $U_p=c_{+,p}+c_{-,p}$. The central sign can be fixed throughout. Overall reversal of the oriented relation has no effect on the arguments.

### At three

The cell values are units and $3\mid D,S$. On the smooth cusp modulo 9 the additive parameter $t=-x/y$ satisfies $t_i/t_0\equiv(1+iS/m)^{-1/2}\pmod9$ on the matching branches. Hence
\[
 C_3-\Delta_3 S/(2m)\equiv0\pmod9 .
\]
For $(7,1,2),(7,1,4),(5,7,8)$ the only signed triple with $3\mid C_3$, up to overall sign and order, is respectively $(7,1,-2),(7,1,4),(5,-7,8)$. Each sum has valuation one and each triple has equal residues modulo 3. The correction thus vanishes modulo 9 in every ordering, giving a contradiction.

For $(8,3,1)$, the only nonzero sums divisible by three have absolute value 6 or 12, and zero is impossible. The congruence forces $v_3(S)=1$. For $(5,3,2)$, with 5 positive the signed sums are $10,6,4,0$. The cases divisible by three are $(5,3,-2)$ and $(5,-3,-2)$. Both have distinct residues modulo three. If $C_3=0$, the secant divisibility $3^{v_3(S)}\mid\Delta_3$ rules it out. Otherwise $C_3=\pm6$ forces $v_3(S)=1$. [Cusp reduction and first secant digits](../paper/Manuscript.tex#L694)

For $(5,4,1)$ the only triple with $3\mid C_3$, up to overall sign and order, is $(5,-4,-1)$. It has $C_3=0$ and $U_3$ a unit. Put $\tau=S/m$, $r=D^2/m^2$ and $\alpha=(3-r)/(1-r)$. The normalized logarithm $F_3(\tau)=(2y_0/m)\ell(P(m(1+\tau))-P_0)$ vanishes at zero and, by the invariant differential, has derivative
\[
 F_3'(\tau)=\left(1+\alpha\tau+\frac{3\tau^2}{1-r}
                       +\frac{\tau^3}{1-r}\right)^{-1/2}.
\]
The derivative series is integral at 3 and $v_3(\alpha)=1$. In the logarithm the leading odd and even terms are $\tau$ and $-\alpha\tau^2/4$. The degree-$j$ term has valuation at least $js-v_3(j)$ for $s=v_3(S)\ge1$. This is strictly greater than $s$ for odd $j\ge3$, and strictly greater than $1+2s$ for even $j\ge4$. Hence the odd and even parts have valuations $s$ and $1+2s$. Their linear combination with coefficients $\Delta_3,U_3$ vanishes, forcing $v_3(\Delta_3)=1+s$. The possible absolute endpoint differences are 3, 6 and 9. Only 9 works, giving $s=1$ and midpoint magnitude 1.

### At two

Let $k=S/(8m)$ and $h=v_2(k)$. On the branches with $y_i/y_0\equiv1\bmod4$, the dyadic normalized logarithm gives
\[
 0=C_2-4\Delta_2 k+24U_2k^2-160\Delta_2 k^3
              +1120U_2k^4+128kJ(k),
\]
with integral convergent coefficients for $J$. If $\Delta_2$ is odd, the valuation of the whole nonconstant part is $2+h$, from the linear term alone. [Dyadic logarithm](../paper/Manuscript.tex#L753)

For $(8,3,1)$ the sums divisible by 4, with 8 positive, are 4 and 12. Reducing modulo 8 forces $h=0$ and $\Delta_2$ odd, so 8 lies at an endpoint. For $(5,4,1)$, the midpoint is 1 by the calculation at three, so $\Delta_2$ is odd. With 4 positive the sums divisible by four are 0 and 8. The nonconstant part is nonzero, so $C_2=8$ and $h=1$.

For $(5,3,2)$, fix the coefficient 2 positive. The sign choices $(+5,+3),(+5,-3),(-5,+3),(-5,-3)$ give $C_2=10,4,0,-6$. Only 4 and 0 pass modulo four. If magnitude 2 is at an endpoint then $\Delta_2$ is odd, so $C_2=4$ and $h=0$. If 2 is the midpoint, the possible ordered relations up to endpoint exchange are $(5,2,-3)$ with $(C_2,\Delta_2,U_2)=(4,-8,2)$ and $(-5,2,3)$ with $(C_2,\Delta_2,U_2)=(0,8,-2)$. In both cases the nonconstant terms are divisible by 16, so $C_2=4$ is impossible. For $C_2=0$ the linear and quadratic terms have valuations $5+h$ and $4+2h$, with each later term strictly higher than their minimum. They must tie, so $h=1$.

### At nineteen

Return to the matching orientations at 19. All surviving patterns have three distinct coefficient magnitudes and hence $0<|\Delta_{19}|<19$. The log of the endpoint difference combination has valuation $v_{19}(S)$ by the first secant digits. The log of $CP_0$ has valuation $v_{19}(B(5P_0))$, since $C/5$ is a 19-adic unit. Their cancellation forces the two depths to agree. [Physical secants](AxisRankPhysicalSecant.md) · [Central depth](../paper/Manuscript.tex#L982)

## Exact local models at the norm-seven boundary

In the hexagonal lattice $Q(x,y)=x^2+xy+y^2$, the ordered vectors $(-3,1),(-1,3),(1,0)$ have norms $(7,7,1)$ and primitive relation $(3,-1,8)$. The ordered vectors $(-1,-1),(-3,1),(2,1)$ have norms $(3,7,7)$ and primitive relation $(5,1,4)$. Each triple generates the lattice since its endpoint pair has determinant of magnitude one. In both models the order is $(m-S,m,m+S)$.

For the local physical models use $m=1,D=72$. On the discs $S\in8\mathbb Z_2$, $S\in3\mathbb Z_3$, and $S\in19\mathbb Z_{19}$, all nine cell values are nonzero local squares. Their residues are respectively $1\bmod8$, $1\bmod3$, and $1,5,16\bmod19$. The branches in each disc are oriented using the central ordinate. All three physical points are doubles by the split-square criterion.

- **At 2 for $(3,-1,8)$.** Take the oriented relation $(3,1,8)$. Divide the dyadic logarithmic equation by 4. Modulo 2 the resulting analytic equation is $1-k=0$, with unit derivative. The lift has $k$ odd and $v_2(S)=3$.
- **At 2 for $(5,1,4)$.** Take $(5,-1,4)$, set $k=2z$ and divide the same log equation by 8. The result is $1+z=0\bmod2$, with unit derivative. The lift has $z$ odd and $v_2(S)=4$.

For these dyadic lifts the formal log is injective on the chart with parameter in $2\mathbb Z_2$. Its linear term has strictly smaller valuation than the others in the displayed expansion in the manuscript. Thus vanishing kills twice the relation. The relation is itself a double, and $2E_{72}(\mathbb Q_2)\cap E_{72}(\mathbb Q_2)[2]=0$. The nonzero two-torsion points fail the split-square criterion at 2 because $v_2(D)=3$.

- **At 3 for $(3,-1,8)$.** Take $(3,1,8)$ and set $S=3z$. The log of the relation divided by 3 reduces to $-4m/y_0+5z/(2y_0)=0\bmod3$. The constant comes from $t(12P_0)\equiv12t(P_0)\pmod9$ on the cusp, and the linear coefficient comes from the secants. The derivative is a unit, giving $z\equiv1\bmod3$ at the root.
- **At 3 for $(5,1,4)$.** Take $(5,-1,-4)$, so $C_3=0$, $\Delta_3=-9$ and $U_3=1$. Divide $\Delta_3 F_{3,\mathrm{odd}}(\tau)+U_3 F_{3,\mathrm{even}}(\tau)$ by $9\tau$ and substitute $\tau=3z$. This extends analytically at zero. The reduction is $-1-z/4=0\bmod3$ since $\alpha/3\equiv1\bmod3$. The derivative and the root are units. Both lifts give $v_3(S)=1$ and exact relations by injectivity of the formal logarithm on $3\mathbb Z_3$.

At 19 use the marked relations $(3,-1,8)$ and $(5,1,4)$ directly, with $C=10$ and endpoint differences 5 and $-1$. The common reduced point has order five. The central depth is one since $r=72^2\equiv130\bmod361$ and the manuscript's duplication polynomial has $F(r)\equiv76\bmod361$. With $S=19z$, the log equation divided by 19 has a unit constant and linear coefficient $\Delta_{19}/(2y_0)$ modulo 19. Thus in both cases the unique lifted root is a unit and gives an exact relation with $v_{19}(S)=1$. [Central depth computation](../paper/Manuscript.tex#L982)

To match the first marked relation at 2 and 3 while keeping the central sign fixed, negate both endpoints on the matching branches. For the second, negate both endpoints at 2 and only the lower endpoint at 3. In each case the coefficients then agree with the 19-adic marked relation up to overall sign. Scaling the abstract norm by a factor arbitrarily close to one places these examples under any strict norm cutoff greater than seven.

The local parameters $S$ here are chosen separately in the three completions. A rational board realizing the marked relation together with the required canonical heights remains open.
