# Upper quartic branches and the three retained Gaussian words

Use the orientation \(a+b=24f^2\) and retain directions \(0,1,3\).
For a Gaussian word \(w_j\) with the signed offset in its physical direction,
write \(X_j=\operatorname{re}(w_j)+\operatorname{im}(w_j)\) and
\(Y_j=\operatorname{re}(w_j)-\operatorname{im}(w_j)\). Their squares are
the two actual cells. At the chosen upper lift, the three signed paired
coordinates, multiplied by \(f^2\), are
\[
 A_0=\eta_A X_3Y_3,\qquad
 B_0=2\eta_B Y_0Y_1,\qquad
 C_0=2\eta_C X_0X_1.
\]
The three signs \(\eta_A,\eta_B,\eta_C\) are fixed rational signs for
this lift and these words, so they apply at every prime. For the words
built from the positive roots and the upper interval \(t>49\), the
two corner switches agree. The two recovered numerators there are
positive and share the same denominator \(2y\).

At a prime \(p\mid f\), let \(I\) be the image of the Gaussian imaginary
unit in the component in which the chosen Gaussian prime vanishes.
Write \(Y_j=s_j I X_j\) in \(\mathbf F_p\) with \(s_j=\pm1\).
The zero component is precisely \(s_j=-1\). This is the endpoint read
by the factorization of the original word, up to simultaneous reversal
of the endpoint convention. The unit factors in those words are retained.

The reductions of \(a+b=24f^2\) and of the cell squares give
\[
 X_1^2=-X_0^2,\qquad X_3^2=2X_0^2,\qquad
 \xi=\frac{X_1}{I X_0}\in\{1,-1\}.
\]
Consequently the two branch comparisons are
\[
 \frac{B_0}{C_0}=-\frac{\eta_B}{\eta_C}s_0s_1,\qquad
 \frac{C_0}{A_0}=\frac{\eta_C}{\eta_A}\frac{\xi}{s_3}.
\]
The first records the relative orientation of the corners with a single
fixed sign switch. The second also contains the cross-corner root sign
\(\xi\). On changing the split component, \(I,\xi,s_0,s_1,s_3\) change
sign, and both comparisons are preserved. Replacing a Gaussian word by
its negative preserves its endpoint at every prime. Negating the second
corner word changes \(\xi\) at each prime, as well as both corresponding
paired products before the fixed global switches. Conjugating one of the
words reverses its endpoint convention in that column at every prime.

For either branch test the three signed paired products are nonzero and
their squares agree in \(\mathbf F_p\). The four sign patterns relative
to \(A_0\) read as follows.

| Branch | \(B_0/A_0\) | \(C_0/A_0\) | Coordinate carrying \(p\) |
| --- | --- | --- | --- |
| \(\infty\) | \(+1\) | \(+1\) | \(D\) |
| \(0\) | \(-1\) | \(-1\) | \(A\) |
| \(-51\) | \(-1\) | \(+1\) | \(B/2\) |
| \(-4851\) | \(+1\) | \(-1\) | \(C/2\) |

For a finite branch, the corresponding value among \(t,t+51,t+4851\)
has valuation at least four. This criterion distinguishes \(0\)
and \(-51\) also at \(17\), where their reductions coincide.
Since \(p\ge17\), dividing either numerator by two preserves its prime
support. The branch comparison \(B_0=C_0\) therefore pairs the factors
\(D,A\) and pairs the factors \(B/2,C/2\) in the two opposite first-bit
fibres. If exactly three endpoint classes occur and the four quartic
blocks are nontrivial, both factors in one of these two fibres must
share a single physical endpoint triple up to common conjugation.

The local replay uses \(p=20161\), \(f=p\), \(a=12p^2+1\) and
\(b=12p^2-1\). The six unit cell roots are lifted to precision \(p^{10}\).
For one choice of roots all three upper-cover values have valuation \(-4\).
Negating both roots in the second corner changes the valuation triple
to \((4,0,0)\), with the same three Gaussian zero components. The
unit-part tests verify the three fourth powers and four squareclass
requirements of the upper cover in both cases. Because the residue
characteristic is odd and coprime to four, the nonzero unit roots lift.
This checks the two distinct local branches with the same endpoint class.

The other choices of distinguished edge reduce to the displayed
orientation by the square's symmetries. Switching \(b\) to \(-b\)
interchanges the two edge columns and reverses the second corner's
offset. Negating both offsets reverses every displacement. Apply
the induced column permutation and, where needed, conjugation of the
corresponding Gaussian word when comparing endpoint conventions.
