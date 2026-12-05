# Coefficient sum at the full transverse depth

Work on the integral physical model $E_D:y^2=x^3-D^2x$ with
$D\ne0$. At an odd prime dividing both $D$ and the nonzero transverse
step $S$, assume $p\nmid m$ and orient the two endpoint ordinates to agree
with $y_0$ modulo $p$. Then an affine relation with coefficient sum $C$
gives $p^{v_p(S)}\mid C$. In Lean this is
`full_cusp_coefficient_sum_dvd_at_valuation`. The result also applies
after multiplying the relation by a prime-to-$p$ annihilator, using
`full_cusp_coefficient_sum_dvd_of_killed`.

An exact depth $d$ means that the point is in the depth-$d$ group and
its parameter $t=-x/y$ is outside $p^{d+1}\mathbb Z_p$. At positive depth,
integer multiplication is additive in $t$ modulo $p^{5d}$. It follows
that $[p]$ raises exact depth from $d$ to $d+1$, since $5d\ge d+2$.
At depth zero the cusp congruence modulo $p^2$ gives the same step from
a unit parameter to exact depth one. The center has a unit parameter
because both its integral coordinates are units.

If an integer multiple gains at least one level, the corresponding
parameter congruence forces the integer to be divisible by $p$. Factor
out this $p$, apply the exact depth step, and repeat. The two endpoint
differences lie at depth $s=v_p(S)$, so $[C]P_0$ lies at depth $s$ by the
relation. The argument permits $s>2v_p(D)$ because only the initial step
uses a cusp congruence.

For the common prime $2$, choose the ordinates to agree modulo four.
For $s\ge2$, write the endpoint offset as $u=2v$ and the sum of
ordinates as $y_i+y_0=2L$ with $L$ odd. The secant coefficients scale
as $A=4A'$ and $B=8B'$ with $B'$ odd. Hence the difference has chart
parameters $vA'/B'$ and $v^3/B'$, at depth at least $s-1$. The same
center argument yields $2^{s-1}\mid C$, including the trivial $s=1$ case.
This is `full_dyadic_coefficient_sum_dvd`.

The specialization assumes a unit center abscissa and an oriented
relation on the physical curve. Applications to primitive boards and
the torsion quotient must supply these inputs.
