# Minimal prime support on the 24/25 edge

The statement `first_bit_allocations_of_minimal_support` uses the primitive
orientation \(a+b=24f^2\), the actual four signed Gaussian words, and one
signed upper lift. Write \(D=R_{\rm den}\), \(A=|R_{\rm num}|\),
\(B_h=|S_{\rm num}|/2\), \(C_h=|U_{\rm num}|/2\),
\(m=DA\), and \(n=B_hC_h\). The hypotheses specify \(f=mn\), one prime
in each coordinate, all four endpoint classes, and the common first-bit
assignment of \(m,n\) from the signed corner products.

The four coordinate primes map bijectively to the four endpoint classes.
The two primes in each first-bit fibre therefore have opposite second bits.
For a first-bit fibre of size \(F\), let \(k\) be the complementary fibre,
so \(f=Fk\). The two original corner roots have the same orientations in
both classes of the fibre. Their common Gaussian divisors for the individual
classes have coprime norms and multiply to a common divisor \(g\) with
\(N(g)=F^2\). The oriented roots are \(gx,gy\) with
\(N(x)=N(y)=(5k)^2\). Integer content from the imaginary part \(24f^2\)
gives \(F^2\mid x^2+y^2\) in the Gaussian integers.

For each prime \(p\mid F\), let \(E\) be the split evaluation at which
the first corner survives. The signed ratio is
\[
  \frac{E(x)}{E(i)E(y)}
  =-\eta_A\eta_C\,\operatorname{signInt}(s_2)\,\frac{C_0}{A_0}.
\]
The ratio \(C_0/A_0\) is \(+1\) on \(D,B_h\) and \(-1\) on \(A,C_h\).
In each fibre the change in \(C_0/A_0\) cancels the change in the second
bit \(s_2\). Every prime of \(F\) therefore selects the same linear factor.
Equal quotient norms give the same selection in the conjugate evaluation,
and coprime cancellation gives \(F^2\mid x\pm iy\) on that factor at full
depth. The selected factor is nonzero because the squared corner sum has
imaginary part \(24f^2\). Its norm lies between \(F^4\) and \(100k^2\).
The two applications give \(m^4\le100n^2\), \(n^4\le100m^2\), and
`height_le_of_pair_bounds` gives \(f\le100\). The four distinct primes
are at least \(17\), so their product already exceeds this bound.

The exceptional prime \(5\) belongs to the original center root \(5f\).
It is coprime to both cofactor fibres, stays in the quotient norms, and
requires no local sign assignment. The signed products use the original
units of the words throughout. Replacing the common divisor by a unit
multiple scales both quotients and the selected linear factor by the same
inverse unit.

- [Common quotients](../lean/MagicSquareResearch/EdgeMinimalFirstBitQuotients.lean)
- [Local sign](../lean/MagicSquareResearch/EdgeMinimalFirstBitRatio.lean)
- [Full divisibility and norm](../lean/MagicSquareResearch/EdgeMinimalFirstBitBound.lean)
- [Minimal-support allocations](../lean/MagicSquareResearch/EdgeMinimalFirstBit.lean)
