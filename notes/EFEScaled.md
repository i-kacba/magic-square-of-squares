# Reconstruction for independently rescaled EFE rows

Fix one of the four EFE patterns in the pinned weighted table. Let $p,q,r$ be pairwise distinct odd primes with Gaussian generators $a,b,c$ of those norms. Take independent positive integers $k,j,l$. Multiply the three original weight rows by $k,j,l$ respectively, with corresponding block sizes $2k,j,l$. The resulting root is $e=p^{2k}q^jr^l$. For a fixed ordered pair of exceptional phases $(\alpha,\gamma)$, the set of compatible roots is finite. Each exceptional phase determines its prime and positive depth uniquely when such a representation exists. [Canonical EFE matrices](ThreePrimeResidual.md)

## The primitive direction of a phase

The phase of depth $k$ is $\alpha=(a/\bar a)^{2k}$ in the fraction field of $\mathbb Z[i]$. Put $A=a^{2k}$. Equality of two phase ratios $A/\bar A=A'/\bar A'$ implies $A\bar A'=A'\bar A$. Thus the integer coordinate vectors of $A$ and $A'$ are collinear. Every Gaussian power of a generator of an odd split prime is primitive over $\mathbb Z$. Indeed any rational prime dividing both coordinates must divide the norm and hence equal $p$. At the split component modulo $p^2$, the conjugate of the powered generator is a unit. Divisibility of both coordinates by $p$ would make that image nilpotent. [Primitive Gaussian powers](../lean/MagicSquareResearch/WitnessPrimePowerRecovery.lean)

A nonzero integral vector parallel to a primitive one has the same primitive norm. If both vectors are primitive, their ordinary norms agree, and collinearity then gives $A=\pm A'$. In particular $N(A)=p^{2k}$, and squaring gives $N(A^2)=p^{4k}$. Uniqueness of positive rational-prime powers fixes both $p$ and $k$. The identical argument fixes $r$ and $l$ from $\gamma$.

Multiplying $a$ by a Gaussian unit preserves $\alpha$. The square of a unit is $1$ or $-1$, so $(ua)^{2k}=\pm a^{2k}$ and numerator and denominator acquire the same sign. The primitive direction recovered from a phase is therefore specified up to sign. In a squared EFE column, the exponent sum on $A$ and $\bar A$ is $4$, and the exponent sum on $c^{2l}$ and its conjugate is $2$. Both signs cancel from every squared column and from each stripped column.

## The full-prime block

Write $a_0=a^k$, $b_0=b^j$, $c_0=c^l$. For an original block size $t$ and weight $m$, the scaled factor is $z^{k(t+m)}\bar z^{k(t-m)}$, which is the original factor evaluated at $z^k$. This identifies all four actual scaled columns with the original EFE formulas evaluated at $(a_0,b_0,c_0)$.

Use the same signed layout and strip the full-prime factor as in the exponent-one frame. The sum error aligned with $b_0^4=b^{4j}$ has odd real coordinate, because it is a signed sum of three odd real coordinates. Its primitive norm equals $N(b^{4j})=(q^j)^4$. Both signs in that error range over the fixed four choices already used by the exponent-one candidate set. The stripped columns are fixed by $(\alpha,\gamma)$, so even as $q$ and $j$ vary, $(q^j)^4$ belongs to that one finite set. Positive fourth roots are unique, and the positive prime-power decomposition of $q^j$ also determines $q$ and $j$. The fixed factors $p^{2k}$ and $r^l$ then give a finite set of possible $e$. [Full-prime frame](../lean/MagicSquareResearch/EFEFullPrime.lean) · [Primitive norm recovery](../lean/MagicSquareResearch/WitnessPrimePowerRecovery.lean)

The center theorem concerns the row-scalings of the four specified matrices. The fixed-phase theorem assumes the stated Gaussian norms and the actual offset layout. The [global arithmetic bridge](../lean/MagicSquareResearch/EFEScaledGlobal.lean) places all powered phases on the same four open phase curves and takes their finite union. The [geometric proof](EFEPhaseGeometry.md) supplies finiteness of their points over ℚ(i) by Faltings’s theorem. Together they give finitely many roots across all positive depths for these row patterns.

## Lean interface

`EFEScaledPhase.lean` defines `deepPhase`, proves `prime_depth_of_equal_deepPhase` and gives the unit-invariance theorem `deepPhase_unit`. `EFEScaledRecovery.lean` proves the column identity `scaledColumn_eq`, invariance of the stripped columns under direction signs, and `candidate_of_scaled_layout`. Its `depthFiber_subsingleton` expresses uniqueness of the prime and positive depth. `centers_subset_rootsFor` gives the explicit containment in the existing finite set from a single phase representative. `finite_centers_at_phases` concludes finiteness of the scaled fiber.

Check `EFEScaledPhase` before `EFEScaledRecovery` with `lake build`. The audited theorems use `propext`, `Classical.choice` and `Quot.sound`. [Phase log](../evidence/logs/EFEScaledPhase.log) · [Recovery log](../evidence/logs/EFEScaledRecovery.log) · [File digests](../evidence/logs/EFEScaledSHA256.txt)

