# Duplication on the mixed Kummer surface

Import `MixedKummerDuplicationCertificate` to obtain
`MagicSquareCenter.MixedKummerDuplication.duplicationCertificate` of type
`MagicSquareCenter.MixedMordellWeil.DuplicationCertificate`. Its `evaluates` field compares the four form values with the coordinates of the actual doubled ideal class. Its `bezout` field expresses each eighth power as a linear combination of those values with homogeneous quartic coefficients.

For the curve with f(x) = x⁵ − 16x⁴ + 126x³ + 80x² + x, a quadratic Mumford chart u = X² − sX + p, v = a + bX has coordinates (1, s, p, k), where

    k(s,p,b) = b² − 80 − 126s + 16s² − s³ + sp.

At two different abscissae x,z this is Flynn's fourth coordinate (F(x,z) − 2v(x)v(z))/(x−z)², with F(x,z) = s + 160p + 126sp − 32p² + sp². The polynomial formula also applies to a double abscissa. A linear chart at x has coordinates (0,1,x,x²), and the origin has coordinates (0,0,0,1).

The five specialized quartics in `MixedKummerDuplicationForms.lean` are the four duplication forms δ₁,…,δ₄ and the equation K of the surface. The coefficients in Flynn's order are (0,1,80,126,−16,1,0). [Appendix C, duplication](https://people.maths.ox.ac.uk/flynn/genus2/kummer/duplication) · [Appendix A, defining equations](https://people.maths.ox.ac.uk/flynn/genus2/kummer/defining.equations)

## Homogeneous Bézout identity

Write I = (δ₁,δ₂,δ₃,δ₄,K). The file `logs/MixedKummerDuplicationBezout.cas` contains a 5 × 4 rational matrix in row-major order. Multiplication in ℚ[a,b,c,d] gives

    I A = (a⁸,b⁸,c⁸,d⁸).

Every entry of A is a homogeneous quartic. Evaluating at K = 0 gives the four identities required with `degree = 4`. Over every characteristic-zero field, vanishing of the four duplication forms on the cone implies that all four input coordinates vanish. The replay file `MixedKummerDuplicationBezout.sing` computes the matrix and checks the product.

## Comparing the forms with Cantor doubling

In ℚ[X]/u impose v² = f. Write q₀ + q₁X for the remainder of (f−v²)/u modulo u. Set

    E = 2(a² + sab + pb²)
    T = aq₁ − bq₀
    L = (a+sb)q₀ + pbq₁.

When E ≠ 0, v is a unit modulo u. The equation 2v(l+tX) ≡ q₀+q₁X modulo u gives l = L/E and t = T/E. Hence W = v + u(l+tX) satisfies u² ∣ W²−f. The residual polynomial is

    (W²−f)/u² = t²X² + (2tl−1)X + l²+2bt+16−2s.

The graph y = W(X) meets the curve along twice the input divisor and the residual divisor. Its principal divisor shows that the conjugate of the residual divisor represents the doubled class. On the finite graph the divisor algebra is ℚ[X]/(W²−f). Since 2v is a unit modulo u, X is an étale parameter on these branches. Multiplicities in u² therefore count twice the input multiplicities, including a repeated root of u.

Put A = T², B = E²−2TL and C = L²+2bTE+(16−2s)E². The first three duplication coordinates are 4(A,B,C). For T ≠ 0, the doubled chart has s′ = B/A, p′ = C/A, with ordinate −W modulo X²−s′X+p′. Its slope is

    b′ = −[T(B²−AC)+(L−Ts)BA+(bE+pT−Ls)A²]/(EA²).

The fourth identity is δ₄ = 4A k(s′,p′,b′) after clearing denominators. For T = 0 the residual is linear, B = E² ≠ 0, and δ₂δ₄ = δ₃² gives the normalized linear coordinates. The script `MixedKummerDuplicationTangent.sing` checks these identities by exact reduction in the two Mumford relations. This calculation includes nonsplit and repeated-root abscissae.

The kernel proof clears the fourth-coordinate denominators before substituting the tangent. With J = l²+s−16 and H = sl−b, the polynomial t²k(s′,p′,b′) simplifies to

    (J+Ht+pt²)² + (64−6s)l² + 2lb + 2p−126 − 6lpt + 252lt − 80t².

The identity q₀+q₁X = 2v(l+tX) in ℚ[X]/u gives E(l²+slt+pt²) = (q₀²+sq₀q₁+pq₁²)/2 by taking norms. Substituting it into the displayed polynomial reduces the fourth-coordinate comparison to two polynomial multiples of the chart relations. Their coefficients are written explicitly in `MixedKummerDuplicationIdentities.lean`. At t = 0 the second interpolation equation gives 2bl = q₁, and the same polynomial becomes (l²+16−2s)².

If E = 0, u shares a factor with v, hence with f. The quartic f/X is irreducible over ℚ. A quadratic monic u can share only X with f, and v = 0 would require a quadratic divisor of f. Thus p = a = 0, v = bX and u = X(X−s). The case s = 0 contradicts X² ∣ f−v² since f′(0) = 1. This divisor consists of (0,0) and (s,bs). Doubling kills the first summand. From b²s² = f(s) one obtains sk = 1. Rescale the coordinates by s to get (s,s²,0,1). Each of the four quartics takes the same value there as at (0,1,s,s²).

On a linear chart at (x,y), the four values are

    (4f(x), 8xf(x), 4x²f(x), f′(x)² + 4f(x)k(2x,x²,0)).

When y ≠ 0 the doubled abscissa is (X−x)² and its ordinate has slope f′(x)/(2y). When y = 0, smoothness gives f′(x) ≠ 0 and doubling gives the origin. At the origin, the four forms return (0,0,0,1).



