# Rational coordinates of the Edge01 evaluation

For every `G : Edge01Abel.DivisorClass`, write `etaleEvaluation G` as
$(\alpha,\beta,\gamma)$. If $q$ is any nonzero rational representative of
$\alpha$, its coordinates in the first seven columns of `FullTwo.globalBasis` are

$$(\mathbf 1_{q<0},v_2(q),v_3(q),v_5(q),v_7(q),v_{11}(q),v_{17}(q))\pmod 2.$$

`actual_coordinates` proves that this is the unique binary vector whose
product of the listed generators represents $\alpha$. `supportedEquiv` gives
the equivalence for all rational square classes with even valuations outside
these six primes. This ambient group has 128 elements. The proof uses
`etaleEvaluation_good` for support and ordinary, unbounded rational valuations.

`actual_norm_bits` proves, for each of the seven characters $\chi$, that

$$\chi(\alpha)+\chi(N_{105}\beta)+\chi(N_{385}\gamma)=0.$$

The norms of the nine listed generators in $\mathbf Q(\sqrt{105})$ are
$(1,1,4,4,-6,-5,-14,121,289)$. The norms of the ten in
$\mathbf Q(\sqrt{385})$ are $(1,1,4,4,-6,-6,-10,14,11,289)$.
Reading their signs and valuation parities gives exactly the quadratic
columns of the first seven masks in `FullTwo.equations`. The rational
columns form the identity matrix.

`actual_literal_norm_rows` shows that the 26-bit vector is orthogonal to
each of those masks once its 9-bit and 10-bit blocks represent $\beta$ and
$\gamma$ as products of the listed generators. These two product equalities
are the only hypotheses on the vector. To apply the theorem to every
actual image, it remains to construct such products in the two quadratic
fields. The bound $\#\delta(J)\leq 8$ also requires the local and pairing comparisons.
