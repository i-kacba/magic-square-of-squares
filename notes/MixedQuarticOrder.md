# Arithmetic of the quartic field in the mixed descent

Let \(K=\mathbb Q(\theta)\), where \(D(\theta)=0\) for
\(D(X)=X^4-16X^3+126X^2+80X+1\). Translation by \(1\) gives the polynomial
\(X^4-12X^3+84X^2+288X+192\), which is Eisenstein at \(3\).
[Field construction](../lean/MagicSquareResearch/MixedQuarticOrderField.lean)

## Maximal order and class number

The integral basis consists of \(1\) and the three elements
\[
\frac{\theta^3-17\theta^2+135\theta+9}{32},\quad
\frac{-5\theta^3+81\theta^2-659\theta-153}{64},\quad
\frac{3\theta^3-47\theta^2+357\theta+231}{64}.
\]
The multiplication table has integer entries, so Cayley–Hamilton proves integrality. Its trace form has determinant \(-31968=-2^5 3^3 37\). If a prime \(p\) divides the index, then \(p=2\) or \(3\). A nonzero vector in the kernel of the order inclusion modulo \(p\) gives a combination \(u\) of the stated basis with digits in \([0,p-1]\) and with \(u/p\) integral. Lean checks the trace divisibilities \(p^j\mid\operatorname{Tr}(u^j)\) for \(j=1,2,3\) and the norm divisibility \(p^4\mid N(u)\) for all these digit vectors. Only the zero vector passes all four tests. The index is one, the field discriminant is \(-31968\), and the signature is \((2,1)\).
[Multiplication and trace form](../lean/MagicSquareResearch/MixedQuarticOrderBasis.lean) · [Saturation](../lean/MagicSquareResearch/MixedQuarticOrderMaximal.lean)

The Minkowski bound is less than \(22\). For \(p\ge5\), a prime ideal of norm at most \(21\) has residue degree one. There is no root of \(D\) modulo \(5\). For \(p=7,11,13,17,19\), the certificate gives an element of norm \(\pm p\) that vanishes at every root of \(D\) modulo \(p\). This makes each relevant prime principal. The primes above \(2\) and \(3\) are principal by the explicit power identities in the order. The class number is one.
[Principal generators at \(2,3\)](../lean/MagicSquareResearch/MixedQuarticOrderArithmetic.lean) · [Minkowski certificate](../lean/MagicSquareResearch/MixedQuarticOrderClass.lean)

## Global squareclasses

The elements \(-1,\theta,\eta\) are units of norm one. The two dyadic generators have norm \(-2\), their ideals are distinct, and the product of their squares is the ideal \((2)\). The unit rank is two. Reduction modulo the degree-one primes at \(7,11,13\) distinguishes the eight masks of \(-1,\theta,\eta\).
[Norms and dyadic factorization](../lean/MagicSquareResearch/MixedQuarticOrderArithmetic.lean) · [Unit reductions](../lean/MagicSquareResearch/MixedQuarticOrderUnits.lean)

Dirichlet's theorem supplies two integer exponents on the free part of the unit group. The exponent vectors of \(\theta,\eta\) form an invertible matrix modulo \(2\). A nonzero kernel vector would give a product of the two units equal to a signed square, contradicting the residue masks. This proves that every unit is a square times one of the eight masks.
[Unit squareclass generation](../lean/MagicSquareResearch/MixedQuarticOrderUnitClasses.lean)

For nonzero \(\beta\) in the ring of integers, suppose all prime factors of \((\beta)\) outside the two dyadic primes have even exponent, and the two dyadic exponents have common parity \(d\). Factorization and class number one then give
\[
  \beta=(-1)^a\theta^b\eta^c(\pi_1\pi_2)^d z^2,\qquad
  a,b,c,d\in\{0,1\}, \quad z\in\mathcal O_K .
\]
In particular its norm is a square in \(\mathbb Z\).
[Parity-to-mask theorem](../lean/MagicSquareResearch/MixedQuarticOrderDescent.lean)

## Interface with the rank proof

The arithmetic theorem starts with an integral \(\beta\) and its ideal exponent parities. The rank proof also needs the injective Kummer map on rational Jacobian classes, the valuation conditions for their evaluations, the intersection with the dyadic and real images, and the rational \(2\)-torsion calculation. The passage from fractional evaluations to integral squareclass representatives is part of that interface.
[Rank argument and local data](MixedGenusTwo.md)

