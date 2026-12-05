# Two corner descents determine the four edge squares

Kacper relayed an independent proof of the common-square-class lemma on 1 December 2026. Its contribution is the converse: with the center and the four corners square, the two full 2-descent tests together suffice to lift every edge. The theorem applies at every center. Distinctness remains a separate condition on the original nine entries.

## The arithmetic lemma

Let positive rationals A, B, C, D satisfy A+D=B+C=2. Assume the four averages (A+B)/2, (C+D)/2, (A+C)/2 and (B+D)/2 are rational squares. Then A, B, C and D are all squares if and only if AB, CD and AC are squares.

The three product tests give one common square class since B/A=AB/A², C/A=AC/A² and D/A=CD/(AC). Write the positive squarefree integer representative as t. Here is the integer argument used by the kernel. Choose the smallest positive n clearing the denominators of the four corner roots. Denote the scaled roots, in the order of the four averages above, by a,b,c,d. Then a²+b²=c²+d²=2n². The four scaled edge entries are the integers i²+j²−n² for i in {a,b} and j in {c,d}.

Every scaled edge entry is t times a rational square. If an integer x=t s² with s rational, then tx is an integer square. From tx=w², squarefreeness gives t∣w and then t∣x. Thus any prime p∣t divides all four integer edges. For odd p their pair sums force p to divide n and every corner root. Dividing by p contradicts minimality of n. For p=2, reduction modulo 4 of each opposite-corner equation shows that a,b,c,d and n have the same parity. An even edge forces n and then all four roots even, giving the same contradiction. Thus t=1. The proof uses the kernel's arithmetic over integers and rationals. [Common-class proof and the three-product equivalence](../lean/MagicSquareResearch/EdgeDescent.lean) · [Axiom audit](../evidence/logs/EdgeDescent.log)

The declaration `official_iff_three_products` applies this result to the exact type of `MagicSquares.exists_magic_square_squares`. It keeps positivity and injectivity of the nine integer entries and both directions of the equivalence. [Official target bridge](../lean/MagicSquareResearch/EdgeCriterion.lean) · [Audit](../evidence/logs/EdgeCriterion.log)

## The elliptic fibers

Use the order A=1−u−v, B=1−u+v, C=1+u−v and D=1+u+v. Assume u,v>0, u+v<1, and all four 1±u,1±v are squares. At X=(1−u²)²/v² the three differences from the roots of E_u are respectively nonzero square multiples of AB, 1−v² and CD. The middle term is a square. The three differences at the prescribed abscissa on E_v are likewise square multiples of AC, 1−u² and BD. On a split elliptic cubic a rational point with nonzero ordinate has a rational half precisely when all three differences are squares. The formalized statements concern these explicit coordinate tests. The elliptic-group interpretation uses the classical halving theorem. [Coordinate equivalence](../lean/MagicSquareResearch/EdgeKummer.lean) · [Axiom audit](../evidence/logs/EdgeKummer.log) · [Halbeisen–Hungerbühler, divisibility by two](https://people.math.ethz.ch/~halorenz/publications/pdf/div2.pdf)

For either specified abscissa, the existence of an ordinate is equivalent to ABCD being a rational square. Indeed, if r_v²=1−v², the first ordinate squared equals (((1−u²)² r_v)/v³)² ABCD. Swapping u,v gives the second identity and leaves ABCD unchanged. Once AB and CD are squares, the only remaining edge test is AC. An exact noncolliding solution at this stage also requires u, v, u+v and |u−v| positive and mutually distinct.

## The surviving square class after one descent

In a primitive integral normalization write the four edges as d₁a²,d₁b²,d₂c²,d₂h² with positive squarefree d₁,d₂. The primitive certificate gives coprime d₁,d₂, both coprime to the center root e. For p∣d₁, the last two edges reduce to 2e² mod p. Their average gives the quadratic character (2/p)=1. The first pair gives an odd valuation of a²+b² at p, hence p≡1 mod 4. Thus p≡1 mod 8 and (d₂/p)=1. Interchanging the pairs gives the other direction. The primitive normalization is needed for the nonzero residues.

One can localize the primes to the chosen input. For p∣d₁ the sum of the first pair shows that p divides the scaled root of 1−u, and its difference shows that p divides the numerator of v. Because p∤e these divisibilities survive reduction of the rational numbers. The same holds for d₂ and the root of 1+u. In particular every prime of the remaining class d₁d₂ divides both the numerator of v and the numerator of a positive square root of 1−u²: the other factor in that root product is a unit at p because its square reduces to 2. Hence a coprime pair of these numerators, or a gcd with no prime congruent to 1 mod 8, would make a noncolliding first lift a full witness. This is a restriction computable on each input. A global bound on the possible primes is still open.

The rational normalization is now kernel-checked. If every prime congruent to 1 modulo 8 that divides both reduced numerators occurs to even order in the numerator of v, the four edges are squares. In particular this covers coprime numerators. It uses only the four corner squares, AB and CD square, and the positive open box. [Primitive certificate](../lean/MagicSquareResearch/ResidualKummer.lean) · [Rational normalization and criterion](../lean/MagicSquareResearch/ResidualNormalization.lean) · [Proof details](ResidualKummer.md) · [Certificate audit](../evidence/logs/ResidualKummer.log) · [Normalization audit](../evidence/logs/ResidualNormalization.log)

## Two points on the unit circle

For x²+y²=z²+w²=1 put u=xz and v=yw. Then AB=(x−z)², CD=(x+z)², AC=(y−w)² and BD=(y+w)². Conversely choose l²=AB, r²=CD and h²=AC. Positivity gives h≠0. With j=lr/h one has j²=BD and lr=hj. Taking x=(r+l)/2, z=(r−l)/2, y=(j−h)/2 and w=(j+h)/2 recovers both circle equations and both products. Thus the rational parametrization accounts for every noncolliding solution after choosing positive offsets. A prospective witness on the two circles needs the four corner squares 1±xz and 1±yw, the positive chamber and distinct entries. [Equivalence](../lean/MagicSquareResearch/PairedCircles.lean) · [Audit](../evidence/logs/PairedCircles.log)

In primitive Pythagorean coordinates (a,b,H),(c,d,K), the least common multiple of the denominators of ac/(HK),bd/(HK) is HK. Hence for a primitive full square HK=e² and the integer corner offsets are ac,bd. At a prime dividing HK, divisibility of either edge offset ac±bd is equivalent to divisibility of both H and K. All such common primes are therefore 1 modulo 8. This restricts the squarefree part shared by H and K. [Proof and explicit edge roots](../lean/MagicSquareResearch/CircleHeight.lean) · [Audit](../evidence/logs/CircleHeight.log)

## Remaining question

Can the four corner-square conditions exclude a noncolliding pair of primitive Pythagorean triangles as their hypotenuses vary? The [follow-up for an independent mathematician](ExternalCircleBrief.md) gives a fixed first triangle at which all five elliptic quotients of the weaker genus-five curve have positive rank. The [geometric source review](ExternalGeometry.md) specifies the limits of dominant rational self-maps and of finite sets of Brauer classes on the original open surface.
