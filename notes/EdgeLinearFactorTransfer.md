# Linear factors of a merged 24/25 edge block

Write \(X_j=\operatorname{re}(w_j)+\operatorname{im}(w_j)\) and
\(Y_j=\operatorname{re}(w_j)-\operatorname{im}(w_j)\) for the roots on the
original words. Keep the signs \(\eta_A,\eta_B,\eta_C\) of the signed upper
lift in EdgeBinaryQuarticLink. Write the signed products as
\(A_0=\eta_A X_3Y_3\) and \(C_0=2\eta_C X_0X_1\).
Let \(s\) be the merged endpoint class and
\(\epsilon=\operatorname{signInt}(s.2)\).

Orient each retained word by the identity or by \(w\mapsto i\bar w\).
Both maps preserve \(X_j\). Write \(w_0=gx\) and
\(\operatorname{orientedRoot}(s.1,w_1)=gy\).
For a prime \(p\) of the block, choose the evaluation \(E\) at which
\(w_0\) survives and put \(I=E(i)\). The oriented opposite-edge word also
survives by the second endpoint bit. A surviving norm-zero word evaluates
to \((1+I)X_j\), and its minus root is \(I X_j\). In the original opposite
edge this gives \(Y_3=\epsilon I X_3\).

The offsets give \(X_1^2=-X_0^2\) and \(X_3^2=2X_0^2\) in \(\mathbf F_p\).
Cancelling the common \(g\) at the surviving component gives
\[
  \frac{E(x)}{I E(y)}
   =-\eta_A\eta_C\epsilon\,\frac{C_0}{A_0}.
\]
The sign outside \(C_0/A_0\) is fixed across the class. The signed branch
tests in EdgeBinaryQuarticTransfer give \(C_0/A_0=+1\) on \(D\) and
\(|B|/2\), and \(-1\) on \(|A|\) and \(|C|/2\). This allows \(D\) and
\(|A|\) to share an endpoint class, as in the control at \(20161\). The
linear-factor comparison uses the retained corner roots in addition to
that class.

If \(E(x)=\sigma I E(y)\), equal norms give
\(E(\bar x)=-\sigma I E(\bar y)\) because both evaluations of \(y\) are
nonzero. Thus the same sign \(\sigma\) selects \(x-\sigma i y\) in both
components, each using its own image of \(i\). The other factor evaluates
to nonzero multiples of \(2I\) times the two evaluations of \(y\). Its
norm is prime to \(p\). Consequently any rational prime power dividing
\(x^2+y^2\) at \(p\) divides \(x-\sigma i y\), by coprime cancellation.
The same cancellation applies to the square of a whole constituent of
the merged block, since the sign for that constituent is constant.

