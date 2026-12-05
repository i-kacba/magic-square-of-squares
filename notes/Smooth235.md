# One normalized opposite pair with prime support in {2,3,5}

`MagicSquareSmoothOffset.smooth235_offset_cases` classifies a rational
\(0<w<1\) such that \(1+w\) and \(1-w\) are squares and every prime divisor
of its reduced numerator is 2, 3 or 5. The possible values are
\(24/25,\ 240/289,\ 120/169,\ 720/1681\).
`MagicSquareSmoothOffset.smooth235_offset_iff` proves that all four
possibilities meet the hypotheses.

The half-angle parameter \(m/n\) is reduced and lies in \((0,1)\).
For odd \(m,n\) replace the pair by \(((n-m)/2,(n+m)/2)\). The sum of
these new parameters is \(n\), their difference is \(m\), and the
offset is invariant under \(t\mapsto(1-t)/(1+t)\). Thus we may fix a
coprime pair with opposite parities.

The four factors \(m,n,n-m,n+m\) are then pairwise coprime. Every odd
prime in one of them survives in the reduced offset numerator by the
existing numerator divisibility lemmas. Four nonunits would need four
different allowed primes. Therefore \(m=1\) or \(n-m=1\).

- If \(m=1\), the endpoint \(n=2\) is allowed. For \(n>2\), the
  two coprime odd factors \(n-1,n+1\) must use 3 and 5 separately.
  The even factor \(n\) is \(2^k\). For \(k\ge3\), \(n-1\equiv7\bmod8\)
  contradicts the residues of a pure power of 3 or 5. The other
  possibility is \(n=4\).
- If \(n-m=1\) and \(m>1\), the three nonunits are a consecutive pair
  and its sum. Write \(a=2^k\) for the even member and \(b\) for the
  odd one. If \(b=a-1\) and \(k\ge2\), the sum has residue 7 modulo 8.
  If \(b=a+1\) and \(k\ge3\), the exponent of 3 or 5 in \(b\) is even,
  so \(b=v^2\) for odd \(v>1\). Both \((v-1)/2\) and \((v+1)/2\) divide
  \(2^k\). Their odd member must be 1, which gives \(v=3\) and sum 17.
  The surviving consecutive pairs are \((2,3)\) and \((4,5)\).

The positive square roots of \(1+w,1-w\) at the four values are
\((7/5,1/5), (23/17,7/17), (17/13,7/13), (49/41,31/41)\).

- [Integer parameters](../lean/MagicSquareResearch/Smooth235Parameters.lean)
- [Rational classification](../lean/MagicSquareResearch/Smooth235.lean)
- [Integer kernel audit](../evidence/logs/Smooth235Parameters.log)
- [Rational kernel audit](../evidence/logs/Smooth235.log)
