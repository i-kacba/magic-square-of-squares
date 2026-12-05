# Exact norm and linear factors for three physical classes

Write \(e=5f\) and orient the board by \(a+b=24f^2\). The selected
upper lift and its three global signs give a physical sign block \(F\).
Put \(m=D|A|\) and \(n=(|B|/2)(|C|/2)\), so \(f=mn\).

Choosing the Gaussian prime direction in each row of \(F\) gives a
common \(g\) of norm \(F^2\). The first corner stays in its original
orientation. The second uses its original word or \(i\) times the
conjugate, as determined by the first bit of the selected class. These
choices preserve both corner offsets. After division by \(g\) the
corner words \(x,z\) have norm \((5k)^2\), where \(f=Fk\).
The sign blocks contain entire prime powers, so \(F\) and \(5k\)
are coprime. This gives Gaussian coprimality with \(\bar g\).

For the same cover ordinate \(y\), put \(J=6545(RSU)^2\). The cubic gives
\(y^2=J^2\) and the upper interval gives \(J>0\). One common sign
\(\eta=y/J\) identifies the two signed corner products with
\(\eta M/H,\eta L/H\). The height is \(H=160f^2\).
The exact corner-sum norm is either \(900m^8\) or \(1600n^8\).
The corner-sum content gives \(x^2+z^2=F^2Q\), with \(F^8\) dividing
the corner-sum norm. The two quartic pairs are coprime and free of
\(2,3,5\). Comparing the candidate norms with the divisibility of \(F\)
by one complete pair gives exactly \((F,\operatorname{norm} Q)=(m,900)\)
or \((n,1600)\).

The magnitudes of the coordinates of a quotient of norm \(900\) are
\((0,30),(30,0),(18,24),(24,18)\). For \(1600\) they are
\((0,40),(40,0),(24,32),(32,24)\). The fixed-edge imaginary part
\(\operatorname{im}(g^2Q)=24k^2\) excludes both axial options in each
case. The normalized sum phase cannot equal any of the four physical
phases up to sign or conjugation. Equality of absolute imaginary
parts would give a physical offset of magnitude \(20k^4\) or \(15k^4\).
Both have exactly one factor of \(5\), while a Gaussian word of
norm \((5f)^2\) with offset divisible by \(5\) has offset divisible
by \(25\).

The separate full-depth transfer assigns the rational square of each
constituent of the selected pair to one of \(x+iz,x-iz\). After removing
these squares, the residual norm pairs are \(\{10,90\}\) and
\(\{20,80\}\). The finite checks use the norm sum, the equality of
the two norms modulo \(4\), the Gaussian square factor at \(3\), and
the impossibility that both norms are divisible by \(8\) when the
corner norm is an odd square.

With \(A,D\) the numerator magnitude and denominator and \(B,C\)
the two half-numerators, the norm sum then gives one of
\[
D^4+9A^4=10(BC)^2,\quad 9D^4+A^4=10(BC)^2,\quad
20B^4+80C^4=100(DA)^2,\quad 80B^4+20C^4=100(DA)^2.
\]
Using \(77A^4+3D^4=80B^4\) and \(17A^4+63D^4=80C^4\), all four
possibilities give \(A^2=D^2\). The two additional formal roots
\(A^2/D^2=51/29,3/13\) violate coprimality of \(A,D\). This is
\(t=1309\), the repeated-cell abscissa.

The theorem `primitive_edge_not_three_classes` composes the full-depth
transfer and both quartic collision branches on the original words of
the primitive grid. Injectivity excludes the repeated-cell abscissa.
