# Composite blocks in the four EFE patterns

The four EFE layouts are impossible when the outer Gaussian integers $a,c$ have coprime coordinates in each generator and coprime odd norms greater than one. The middle Gaussian integer $b$ can be any nonzero value. In particular `rootSet_empty` excludes every $N(a)^2N(b)N(c)$ realized with the four fixed matrices at block exponents $(2,1,1)$. [Runge proof](../lean/MagicSquareResearch/EFERungeCompositeAll.lean) · [Kernel audit](../evidence/logs/EFERungeCompositeAll.log)

## Primitive directions and the axes

Suppose a rational prime $\ell$ divides both coordinates of $z^n$, where $n>0$. It divides $N(z)^n$, and therefore $N(z)$. Since $N(z)$ is odd, $\ell\ne2$. If $\ell$ divided $\operatorname{Re}(z)$, the norm identity would force it to divide $\operatorname{Im}(z)$, contradicting primitivity. In the Gaussian coefficients modulo $\ell$ one has
\[
z^2\equiv 2\operatorname{Re}(z)z,\qquad
z^n\equiv(2\operatorname{Re}(z))^{n-1}z.
\]
The real coordinate is nonzero modulo $\ell$, a contradiction. This proves primitive coordinates for every positive power, including $b^4$.

A primitive vector on an axis has norm one. The norm of any positive power of a block of norm greater than one is greater than one, so both powered coordinates are nonzero. Moreover, the product of two primitive Gaussian integers with coprime rational norms is primitive. If a rational prime divided both product coordinates, multiply by the conjugate of the factor whose norm is prime to that prime. Cancelling its rational norm modulo the prime contradicts primitivity of the other factor. Thus $(ac)^2$ is off both axes. With $x=(a/\bar a)^2$ and $y=(c/\bar c)^2$, both phases are nonzero and $xy\ne\pm1$. The Lean lemmas also give $x,y\ne\pm1$ individually. [Primitive and axis lemmas](../lean/MagicSquareResearch/EFECompositePrimitive.lean)

## Norms and finite root fibers

Equality of phases makes the two squared Gaussian vectors collinear. Their primitivity identifies the vectors up to sign and determines their norm, hence also the norm of the original generator. The signs cancel in the squared strip factors because each row has even total exponent. The same two phases therefore determine the stripped columns and $N(a),N(c)$.

For an actual orientation the sum error is nonzero by oddness of its real coordinate. The projection equation aligns it with $b^4$, whose integer coordinates are primitive. Its primitive norm is therefore $N(b)^4$. That number belongs to the four candidates of the existing full-prime frame. At a fixed phase pair this gives a finite set of middle norms and of center roots.

The exact orientation supplies the determinant through `signed_to_determinant` and the phase equation through `equation_of_det`. The axis result puts the image in `EFEPhaseTorus.points`. The finite union over the eight sign triples, and then the four patterns, yields the arithmetic conclusion from finiteness of those phase sets. The theorem is conditional on that phase-set premise. [Arithmetic transfer](../lean/MagicSquareResearch/EFECompositeRecovery.lean) · [Phase equations](../lean/MagicSquareResearch/EFEPhaseTorus.lean)

## Which prime rows aggregate

Fix the ordered, oriented column frame and one EFE pattern. For a selected block row with base exponent $t\in\{2,1,1\}$ write its four weights as $M$. An original prime row has exponent $e>0$ and weights $W$. Choose its simultaneous Gaussian orientation first. Conjugating its generator reverses the signs of its weights. The exact matching criterion in this orientation is
\[
tW_i=eM_i\quad\text{for all four columns }i,
\]
or equivalently $e=tk$ and $W_i=kM_i$ for a positive integer $k$. Each EFE row has a weight $-1$, which makes the multiplier integral. For the block with base exponent 2 this requires even $e$. For the other two blocks there is no divisibility restriction on $e$.

For a matched group multiply the chosen generators to their positive depths $k$. In each column the block factor is exactly the product of the original prime row factors. Conversely, in an equality of signed factors on this specified prime support, compare the exponents of a Gaussian prime and its conjugate in each column. They are $e+W_i,e-W_i$ for the original row and $k(t+M_i),k(t-M_i)$ for the grouped row, so equality gives exactly the criterion above. The comparison uses the unique factorization of Gaussian integers and allows an independent conjugation for each generator.

In the Runge proof the two outer groups must be nonempty. Each has distinct odd prime bases, and their supports are disjoint. The middle group may repeat bases and share them with either outer group. Each positive power of its Gaussian generators is nonzero, including the empty product one. `no_row_product_layout` excludes the signed magic layout directly on the four columns of these prime-row products. [Aggregation identities](../lean/MagicSquareResearch/EFECompositeAggregation.lean) · [Row-product theorem](../lean/MagicSquareResearch/EFERungeCompositeAll.lean)

## Verification

Build `EFECompositePrimitive`, then `EFECompositeRecovery`, then `EFECompositeAggregation`. The latter two modules also use the existing factor and error lemmas exposed by `EFEScaledRecovery`. The audited theorems use `propext`, `Classical.choice` and `Quot.sound`. Check each module with `lake build`. [Primitive log](../evidence/logs/EFECompositePrimitive.log) · [Recovery log](../evidence/logs/EFECompositeRecovery.log) · [Aggregation log](../evidence/logs/EFECompositeAggregation.log) · [File digests](../evidence/logs/EFECompositeSHA256.txt)

