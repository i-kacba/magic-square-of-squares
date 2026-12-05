# Integral content of the exact 24/25 edge center

Let $A,B,C,D$ be natural numbers with $D$ odd and each of $A,B,C$ coprime
to $D$. Suppose
$$
77A^4+3D^4=5B^4,\qquad 17A^4+63D^4=5C^4.
$$
Write $N=1309A^8-189D^8$. The content is
$$
\gcd(|N|,\ 10(DABC)^2)=160.
$$

Both equations modulo 16 force $A$ odd and $B,C$ even. The difference
$17B^4+960D^4=77C^4$, divided by 16 and reduced modulo 16, forces
$B/2,C/2$ odd. If a prime divides both $A,B$, both $A,C$, or both
$B,C$, its fourth power divides $3,63,$ or $960$, respectively.
The last coefficient only permits the prime 2. Thus $D,A,B/2,C/2$ are
pairwise coprime.

Every prime of $D$ avoids $5\cdot77\cdot17=6545$, by reducing the
quartics modulo that prime and using primitivity. In particular it cannot
divide $N$. If a prime outside $D$ divides $N$ and divides one of
$A,B,C$, the respective coefficient it must divide is $189,14400,$
or $302400$. The last two constants follow from
$$
\begin{aligned}
77N&=17(77A^4-3D^4)(77A^4+3D^4)-14400D^8,\\
17N&=77(17A^4-63D^4)(17A^4+63D^4)+302400D^8.
\end{aligned}
$$
Their prime divisors are among $2,3,5,7$. The normalized blocks are odd.
A factor 3 of $N$ would force 3 to divide $A$, hence $B$, contrary
to their coprimality. A factor 5 of $A$ would force 5 to divide $D$.
A factor 5 of either $B$ or $C$ would force it to divide both,
contrary to $5^4\nmid960$. A factor 7 of $B$ would force 7 to divide $D$.
A factor 7 of either $A$ or $C$ would force it to divide both.

Let $M=DA(B/2)(C/2)$. It follows that $\gcd(|N|,M)=1$ and
$10(DABC)^2=160M^2$. The odd eighth powers are 1 modulo 32, and the
eighth powers of $A,D$ are 1 modulo 5. Thus $32\mid N$ and $5\mid N$,
giving the exact gcd.

The Lean module exports `edge_pole_integer_parity`,
`edge_pole_integer_blocks` and `edge_pole_integer_content`. The two
rational entry points `coupled_integer_blocks` and
`coupled_integer_content` use the common reduced denominator and the
absolute values of the three reduced numerators.
