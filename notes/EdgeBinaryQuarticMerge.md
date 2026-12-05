# Three physical endpoint classes at the 24/25 edge

Use the primitive orientation \(a+b=24f^2\), with center root \(e=5f\).
Write \(F_s\) for the sign block in the original columns \(0,1,3\) and
\[
m=D|A|,\qquad n=(|B|/2)(|C|/2),\qquad f=mn.
\]
The three signed products use a single choice of signs for the upper
lift and the input Gaussian words, including their unit factors.
The first bit is constant on the primes of \(m\), and the primes of
\(n\) have the opposite bit. Three occupied classes leave a first-bit
fibre with at most one class. For either product in that fibre, a prime
power dividing the product also divides \(f\), and its entire exponent
in \(f\) occurs in that class. This yields \(m\mid F_s\) or \(n\mid F_s\).

For a fixed \(F=F_s\), choose the direction of each Gaussian split
prime and conjugate the columns according to the class. The three
retained words have a common primitive divisor \(g\) of norm \(F^2\).
Orient their squares \(X,Y,V\) by signs so their imaginary parts are
\(a,b,a-b\). Each has the Gaussian divisor \(g^2\), of norm \(F^4\).
The first identity \(\operatorname{im}(X-Y-V)=0\) therefore gives
\[
F^4 \mid \operatorname{re}(X-Y-V).
\]
The real sum is odd and nonzero. Its absolute value is strictly less
than \(3e^2\), giving the verified whole-block bound \(F^4<75f^2\).
It also bounds whichever of \(m,n\) divides \(F\).

For the second identity \(\operatorname{im}(X+Y)=24f^2\), the balanced
word contains the rational scalar \(F\) and its square contains \(F^2\).
The three retained terms have a one-sided Gaussian divisor. In the
balanced term, the scalar \(F^2=g\bar g\) gives one \(g\) and one
\(\bar g\).

In the equal-norm corner quotients \(x=X/g^2\) and \(y=Y/g^2\),
divisibility of \(\operatorname{im}(X+Y)\) by \(F^2\) first gives
\(\bar g\mid x+y\). The identity
\[
x(\bar x+\bar y)=(x+y)\bar y
\]
then gives \(g\mid x+y\) when \(x\) is coprime to \(\bar g\).
For a full block the quotient norm has support outside the block,
because each prime power is taken at its full depth. This gives
\(F^2\mid x+y\) as Gaussian integers. The norm of the divisor
\(g^2F^2\) of \(X+Y\) is \(F^8\). The parallelogram identity and distinct
absolute offsets give \(F^4<2e^2\) under these quotient hypotheses.
The Gaussian quotient statement and its strict bound are separate from
the physical assembly of the whole-block theorem.

## Exact norm of the corner sum

The homogeneous model gives \(L-M=9600A^4D^4\) and
\(L+M=50B^4C^4\). For either orientation of the real parts, the Gaussian
norm of the corner sum is the square of the corresponding half-sum of
the paired corner products. With \(H=160f^2\), the two candidate norms
are \(900m^8\) and \(1600n^8\). Lean checks both numerator identities
and the oriented corner norm identity in EdgeBinaryQuarticCornerNorm.

The following consequence uses the identification of the signed paired
products with \(M/H,L/H\). Every prime of the merged quartic pair is
at least \(17\) and is coprime to the other pair. Since \(F^8\) divides
the corner norm under the quotient hypotheses above, a prime of the
merged pair selects its corresponding norm. Dividing by the eighth
power of the merged pair shows that the eighth power of any excess
factor in \(F\) would divide \(900\) or \(1600\). Thus \(F\) equals that
pair, and the Gaussian quotient by \(g^2F^2\) has norm \(900\) or
\(1600\), respectively. This final substitution is a mathematical
deduction from the displayed identities and is outside the Lean
assembly in this module.

## Phase comparison

A global equality or conjugacy between signed squared phases would
give equal absolute offsets. The actual grid has distinct absolute
offsets. The congruences at the common block apply to sums and give
integer content in the two equations. A global contradiction from
this content remains open.
