# First digits of physical axis endpoint differences

Take the integral model $E_D:y^2=x^3-D^2x$ with $D\ne0$, center
$P_0=(m,y_0)$ and endpoint $P_i=(x_i,y_i)$ with $x_i=m+u$ and $u\ne0$.
Let $p$ be an odd prime dividing $u$, and suppose $p\nmid y_0$. The curve
equations imply

$$
(y_i-y_0)(y_i+y_0)=u(x_i^2+x_im+m^2-D^2).
$$

Choose the sign of $y_i$ so that $y_i\equiv y_0\pmod p$. Then
$\ell=y_i+y_0\equiv2y_0\pmod p$ is a unit. The identity gives
$p^s\mid y_i-y_0$ whenever $p^s\mid u$.

`physical_difference` computes $P_i-P_0$ using the Mathlib affine point group
and the physical point constructor from `AxisSecant.lean`. Define

$$
A=\ell^2-(x_i+m)u^2,\qquad
B=\ell(\ell^2-(2x_i+m)u^2)+y_i u^3.
$$

The difference has affine coordinates $(A/u^2,-B/u^3)$, so its parameter
$t=-X/Y$ is $uA/B$. Since $B\equiv\ell^3\pmod p$, this fraction has a unit
denominator at $p$. The cleared error $2y_0uA-uB$ is a sum of a multiple of
$u(y_i-y_0)$ and a multiple of $u^3$. Thus $2y_0t\equiv u\pmod{p^{2s}}$.

For $S=p^s k$ with $s>0$ and $p\nmid k$, `physical_opposite_digits`
identifies the unit-denominator fractions for $t/p^s$ at offsets $-S$ and
$+S$. Their residues are $-k/(2y_0)$ and $k/(2y_0)$ in $\mathbf F_p$.

`AxisRankPhysicalSecantReduction.lean` identifies the same group difference
with the integral homogeneous representative $[uA:-B:u^3]$. It is primitive
at $p$ and reduces to a nonsingular point at infinity. This holds also if
$p\mid D$.

`AxisRankSupersingularTransverse.lean` takes a reduction homomorphism and an
additive first-digit map on a subgroup as hypotheses. The physical calculation
gives the individual reductions and the values for the two endpoints. Applying
the transverse or lattice relation argument still requires the homomorphism
on the appropriate reduction domain and additivity of $t/p^s\bmod p$ at
depth $s$. This calculation concerns the physical points with $p\nmid y_0$.
