# B and D at primitive composite norms

Every signed determinant for B and D is nonzero when the two outer
Gaussian generators $a,c$ have primitive coordinates and coprime odd norms
greater than one. Primitivity means that the absolute values of the real
and imaginary coordinates are relatively prime. The two norms may contain
any number of distinct rational primes, with arbitrary positive valuations.
[Lean theorem](../lean/MagicSquareResearch/EFERungeBDComposite.lean)

The four Laurent presentations, the archimedean bounds, and the 153-value
certificate are the same as for prime norms. The four presentations give a
Gaussian integer value $w$. Reciprocity makes it real, and the odd norms
give $w\equiv h(1,1)\pmod{64}$.
[Original functions and sieve](EFERungeBD.md) · [Composite integrality](../lean/MagicSquareResearch/EFERungeBDPhysical.lean) · [Dyadic congruence](../lean/MagicSquareResearch/EFERungeDyadicSums.lean)

Choose a prime $p$ dividing $N(a)$ and a prime $r$ dividing $N(c)$.
Primitivity provides components modulo $p^2$ and $r^2$ in which $a^2$
and $c^2$, respectively, vanish. Their conjugates are units. Coprimality
makes both generators of the opposite phase units at each component. The
regular chart reduces to the same face as in the prime-norm argument and
uses the same integer $w$ at both components. The chosen primes satisfy
$p,r\equiv1\pmod4$. The conditions $p^2\mid P(w)$ and $r^2\mid R(w)$
contradict the existing integer sieve.
[Split components](../lean/MagicSquareResearch/EFERungeCompositeComponent.lean) · [Boundary algebra](../lean/MagicSquareResearch/EFERungeBDFaceAlgebra.lean) · [Finite certificate](../lean/MagicSquareResearch/EFERungeBDSieve.lean)

The layout corollary applies to `HasLayout .second` and `HasLayout .fourth`.
Its only extra hypothesis on the middle generator is $b\ne0$, which suffices
for the orientation bridge through $b^4$. `EFEComposite.Realization`
supplies that hypothesis and all outer-block assumptions, so both of those
realization predicates are empty.
[Layout and realization bridge](../lean/MagicSquareResearch/EFECompositeRecovery.lean)

The kernel audit of the boundary, determinant, layout, and realization
theorems lists `propext`, `Classical.choice`, and `Quot.sound`.
[Axiom audit](../evidence/logs/EFERungeBDComposite.log)
