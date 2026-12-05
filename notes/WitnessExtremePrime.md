# Recovering an all-extreme prime from complementary Gaussian words

Let \(e=mq\), where \(m=\prod p^{k_p}\) has at least three
distinct split odd prime factors and \(q\nmid m\) is a split odd
prime of exponent one. The row at \(q\) is extreme in all four
columns. At every \(p\mid m\), allow the entire range of weights
\(-k_p,\ldots,k_p\) independently in each column.

## Completeness at a fixed block

For each factor \(p=\pi\bar\pi\), the possible squared stripped
factors, up to sign, are

\[
p^{2(k_p-|j|)}
\begin{cases}
\pi^{4j} & j\geq 0,\\
\bar\pi^{-4j} & j<0 .
\end{cases}
\qquad -k_p\le j\le k_p .
\]

Gaussian unique factorization gives this list. A Gaussian
integer of norm \(m^2\) has exponents summing to \(2k_p\) over
each \(p\). Squaring doubles those exponents, and a Gaussian
unit contributes only a sign. Multiplying the lists for all
\(p\) gives the finite set \(W_m\) of words of norm \(m^4\).
The list is closed under conjugation.

For some generator \(b\) of norm \(q\), orient each column so
that its offset is, up to sign, \(\operatorname{Im}(\overline{b^4} Z)\)
with \(Z\in W_m\). This is the \(\mathrm{strip}\), \(\mathrm{proj}\)
construction in the frame theorem. A noncolliding layout gives
three distinct words from the two corners and the sum edge.
Two equal words would give equal absolute offsets. Reordering
the three words only permutes the sign coefficients in the
sum relation. An overall sign makes the first coefficient
positive. The replay therefore tests every unordered triple
of distinct words and exactly four sign choices.

Let \(S\) be that signed sum. Every word has odd real part,
so \(S\) has odd real part and is nonzero. Put

\[
D=\frac{S}{\gcd(S_{\rm re},S_{\rm im})}.
\]

The sum relation says \(\operatorname{Im}(\overline{b^4}S)=0\).
Primitivity of \(b^4\) and this alignment give \(D=\pm b^4\).
The recovery theorem certifies \(N(D)=q^4\), where
\(N(x+iy)=x^2+y^2\). The replay takes the
integer fourth root and checks equality, \(q>1\), and
\(\gcd(q,m)=1\). This recovers every eligible \(q\) with no
input bound on \(q\). These tests also admit composite
fourth roots, so rejection before this stage applies
independently of primality testing.

A genuine column cannot have zero projected offset. Modulo
\(q\), \(b^4\) is a nonzero isotropic vector by primitivity and
its norm. A vanishing determinant with \(Z\) would make \(Z\)
a multiple of it and hence give \(N(Z)=0\bmod q\), whereas
\(N(Z)=m^4\). The balanced word \(m^2\) belongs to \(W_m\) and
does give a nonzero offset after the \(q\) factor is attached.
The replay keeps this word once. It rejects zero and repeated
absolute offsets after projection, including the case in
which a zero corner makes both edges repeat the other corner.
[Recovery theorem](../lean/MagicSquareResearch/ExtremePrimeRecovery.lean) · [Layout theorem](../lean/MagicSquareResearch/ExtremePrimeFrame.lean)

## Generators and recovery of the fourth pair

An eligible direction must have \(b^4=D\) or \(b^4=-D\).
Find every possible \(b\) by two Gaussian square-root steps.
For \(r^2=z=x+iy\) and prescribed norm \(N(r)=L\), the
coordinate squares are \((L+x)/2,(L-x)/2\). Taking exact
integer square roots and testing \(2r_{\rm re}r_{\rm im}=y\)
handles all signs. The two norms are \(q^2\) and \(q\). Units
and conjugation enter through the signs and the two oriented
fourth-power directions.

For distinct recovered offsets \(0<a<b<c=a+b\), check both
squares in each of the three known pairs. The fourth pair is
forced to be \(e^2\pm d\) for \(d=b-a\). Test both integers
exactly, including the possibility that the fourth column has
a different weight at \(q\). To recover the stripped fourth
word as well, use

\[
H^2=e^4-d^2,\qquad
Z_{\rm re}=(D_{\rm re}H-D_{\rm im}d)/q^4,\qquad
Z_{\rm im}=(D_{\rm im}H+D_{\rm re}d)/q^4 .
\]

This solves the norm and determinant equations. Try both signs
of \(H,d\), check integrality and look up the resulting words
in \(W_m\). If the two fourth roots exist, check the nine
entries for positivity, distinctness and squareness and
evaluate all eight line sums. The equality \(d=a\) is a
collision and is discarded.

The inverse has an exact control with \(m=1105\), \(q=37\),
\(b=1+6i\), \(D=1081-840i\), center entry \(1671583225\) and
offset \(1025661000\). The two roots are \(25415,51935\).
The inverse returns the two signed words \(\pm1221025\).
Putting zero in the first corner repeats the other offset
in both edge positions. [Control output](../evidence/witness/extreme_prime_recovery_control.log)

## Complete complementary-block ranges

| Batch | Block definition | Blocks | Signed sums | Fourth powers |
|---|---|---:|---:|---:|
| Small | All products of three distinct split primes at most 61 | 56 | 655,200 | 5,488 |
| Large | All products of three distinct split primes in \([10^6,10^6+200)\) | 35 | 409,500 | 3,430 |
| Powers | The ordered supports \((5,13,17)\), \((1000033,1000037,1000081)\), each with exponent vectors \((2,1,1),(1,2,1),(1,1,2),(2,2,1),(3,1,1)\) | 10 | 1,198,448 | 4,344 |
| Four | All products of four distinct primes from \(\{5,13,17,29,1000033,1000037\}\) | 15 | 5,119,200 | 8,160 |

Across 116 blocks, the 7,382,348 signed sums yielded 21,422
fourth powers after taking primitive directions. Every fourth
root was 1 or shared a prime with the block. The recovered
coprime-prime set is empty for each block, so no search triple
reached the fourth-pair check. The separate control exercises
that inverse. Forty blocks already have \(m>10^{15}\), and
the largest is \(1000221018682765657337101758121\). Thus every
eligible center root \(e=mq\) on those forty blocks would be
beyond \(10^{15}\). The exclusion is for the specified row
pattern at the new \(q\).

[Replay](../evidence/witness/extreme_prime_recovery.py) ·
[Small batch](../evidence/witness/extreme_prime_recovery_small.log) ·
[Large batch](../evidence/witness/extreme_prime_recovery_large.log) ·
[Powers batch](../evidence/witness/extreme_prime_recovery_powers.log) ·
[Four-prime blocks](../evidence/witness/extreme_prime_recovery_four.log)

## Kernel certificate

For \(m=1105=5\cdot13\cdot17\), the 27 formal words are
generated from \(1+2i,3+2i,1+4i\). Lean checks that the
primitive norm of every signed sum of three distinct indexed
words differs from \(q^4\) for each natural \(q>1\) coprime
to \(1105\). The certificate tests the double integer square
root of each primitive norm and connects the result to all
possible \(q\) by exact square-root identities.
The theorem `no_block_layout` excludes all
noncolliding layouts on the oriented word list for any odd
prime \(q\nmid1105\) via the projected-layout and prime-recovery
theorems. The layout theorem quantifies over all such \(q\).
[Lean source](../lean/MagicSquareResearch/WitnessExtremePrime.lean) · [Axiom audit](../evidence/witness/extreme_prime_recovery_lean.log)
