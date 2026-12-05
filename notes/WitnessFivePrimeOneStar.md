# Five squarefree primes and one balanced corner

No 9/9 board was recovered. Take an odd squarefree centre root \(e=pqrst\) and Gaussian generators \(P,Q,R,S,T\) of the five prime norms. The four physical columns are the projections at \(a,b,c=a+b,d=a-b\).

| Generator | \(a\) | \(b\) | \(c\) | \(d\) |
| --- | ---: | ---: | ---: | ---: |
| \(P\) | balanced | + | + | + |
| \(Q\) | + | + | + | − |
| \(R\) | + | + | − | + |
| \(S\) | + | − | + | + |
| \(T\) | + | + | + | + |
| Projection sign | + | + | + | − |

A balanced raw factor is \(P\bar P=p\), and the extreme raw factors are the squares of the corresponding generators or their conjugates. The four extreme rows give a minor of determinant 8. The five rows are pairwise distinct up to sign. Lean checks both facts. The previous five-prime construction had two equal all-extreme rows and used a composite generator. The earlier one-star experiment had four prime rows. This profile retains all five individual primes.

## Two equations and the star obstruction

Put \(Z=S^4\) and \(W=T^4\). The signed squared words after removing \(W\) are
\[
  (p^2 Q^4R^4 Z,\ P^4Q^4R^4\bar Z,\ P^4Q^4\bar R^4 Z,\
    -P^4\bar Q^4R^4 Z).
\]
Call them \(B_0,\dots,B_3\) and put \(F_0=B_2-B_0-B_1,\ H_0=B_3-B_0+B_1\).
The two layout equations are \(\Im(WF_0)=\Im(WH_0)=0\). Their determinant is a homogeneous quadratic in the direction of \(Z\), including the projective axis. With both fixed equations satisfied, the primitive direction of \(W\) is the line of \(\bar F_0\). The real part of \(F_0\) is odd on an integral odd-norm fourth power. Both signs of each primitive direction are checked for exact Gaussian fourth roots. There is no bound on either free norm.

At the balanced corner \(p^2\mid a\). Adding the two layout equations gives \(c+d=2a\). Reduce in the split component killing \(P^2\) modulo \(p^2\). The fourth power of \(P\) disappears. After cancellation of the unit factor from the two edges, the evaluations of \((R\bar Q)^4\) and its conjugate agree. The Lean theorem for the actual signed words gives
\[
  p^2\mid\Im((R\bar Q)^4)
\]
independently of \(S,T\). With the target prime norms, \(R\bar Q=x+iy\) is primitive with odd norm \(rq\). Its imaginary fourth-power coordinate is \(4xy(x-y)(x+y)\), and an odd prime can divide at most one of the four factors. They are nonzero and each has absolute value strictly below \(\sqrt{2rq}\), which gives the additional bound \(p^4<2rq\).

For local recovery at \(p\), define \(K=(Q^+/Q^-)^4,\ V=(R^+/R^-)^4,\ U=(S^+/S^-)^4,\ W_p=(T^+/T^-)^4\). In the component killing \(P\) modulo \(p\), the off-corner signed offsets modulo \(p^3\) after removing a common unit are \(-U,-V,K\). The corner is
\[
  a=p^2\xi(KVU W_p-1),\qquad \xi=(P^-)^{-4}\bmod p .
\]
Thus \(V=K\bmod p^2\). Set \(\tau=(V-K)/p^2\bmod p\). The other conditions are \(U=(V+K)/2\bmod p^3\) and \(W_p=(1-\tau/(2\xi))/K^3\bmod p\). After removing the known powers of \(p\), the derivatives in \(U,W_p\) are units. Hensel lifts the two unit fourth-power targets. For \(p=5\), all nonzero fourth residues are 1, so the condition requires \(V=K\bmod125\).

At the unstarred fixed primes, set \(X=(P^+/P^-)^2\). At \(q\) write \(V=(R^+/R^-)^4\). The signed offsets modulo \(q\) are \((-X,-U,-V,-X^2VU W_q)\), so \(U=V-X\) and \(W_q=(X-U)/(X^2 VU)\). At \(r\) write \(K=(Q^+/Q^-)^4\). The offsets are \((-X,-U,X^2KU W_r,K)\), so \(U=K+X\) and \(W_r=-(X+U)/(X^2 KU)\). Both systems have unit Jacobian on the nonzero fourth-power targets.

## Rational construction

Divide the signed strip by \(P^4Q^4R^4\bar Z\), and put \(U=Z/\bar Z\), \(\eta=(\bar P/P)^2\), \(\mu=(\bar R/R)^4\), \(\nu=-(\bar Q/Q)^4\). The phase tuple is \((\eta U,1,\mu U,\nu U)\). The resulting errors are \((\mu-\eta)U-1\) and \((\nu-\eta)U+1\). Their rational proportionality \(F=\lambda H\) gives the two circles
\[
 |\mu-\eta-\lambda(\nu-\eta)|^2=(1+\lambda)^2,\quad |\mu|=1.
\]
At rational phases \(H=0\) would force a rational unit complex number of real part \(1/2\), which is impossible. After rotating by \(\bar\eta\) the intersection has the quartic discriminant from the earlier circle construction. The new relative phase is \(n=\nu/\eta=-((\bar Q/Q)^2(P/\bar P))^2\); its chord length \(|1-n|\) is rational. The star changes both the coefficient of the first column and the condition on lifting the resulting phase to \(R\).

The tangent at \(\lambda=1\) lifts with \(R=Q\). Setting the rotated value \(\mu/\eta\) to \(1\) and \(n\) gives four additional rational starts. Neither option gives an independent fourth-power phase, since the former is a square with the starred prime at valuation 2 in the unrotated phase and the latter forces a fourth root of \(-1\). Matching a quadratic to the local square root through order two gives a residual linear factor after the triple root. The replay uses four such osculations and four two-seed intersections with relative signs. It then lifts both circle points back to the primitive direction of \(\bar R^4\), performs two exact Gaussian square roots for each sign, and tests for a prime norm distinct from \(p,q\).

The repeated positive control uses \(P=2+i,\ Q=R=S=3+2i,\ T=(3-2i)^3\). Recovery gives \(S^4=-119+120i,\ T^4=3455641-3369960i\). Lean checks all nine positive square entries and all eight sums, with common sum \(1747356384186075\). The physical offset identity holds for any \(P,Q\) on this tangent and has \(a=0\). The concrete control has three distinct values.

## Replay range

The initial three fixed pairs \((P,Q)\) are \((2+i,3+2i)\), \((4+i,5+2i)\) and \((5+2i,5+4i)\). Each scans \(R=x+iy\) with \(2\le x\le192,\ 0<|y|<x\), coprime opposite-parity coordinates, and a prime norm distinct from \(p,q\). Both conjugations of \(R\) are included. Each pair visits 4,822 generators. The star test through \(p^3\) leaves 205, 11 and 3. None passes the tests at both other fixed primes.

A supplementary selection takes \(P\) from \(2+i,3+2i,4+i\), tries \(Q\) with split prime norm at most 149 in increasing order and with both conjugations, and stops at the first positive noncolliding real section surviving the three fixed primes. It reaches the section with \(P=2+i,\ Q=5+2i,\ R=140-19i\), of norms \(5,29,19961\), after six tested pairs, two with a viable \(q\)-residue. The repeat of the full \(R\) box for this \((P,Q)\) visits 4,822 generators and leaves 194 at \(p^3\), then the single displayed triple after the other two local tests.

The selected section has \((\tau,U,W_p)=(0,66,1)\), and \((X,V,U,W_q)=(24,25,1,25)\) at 29. At 19961 the output is \((X,K,U,W_r)=(11269,6181,17450,2686)\). Exact reduction of each possible collision polynomial by the irreducible determinant quadratic verifies nine positive distinct values on both real branches. The additional replay finds simultaneous fourth-power directions at 3, 7 and 17. It rejects the selected section at 256, 11, 13, 19, 23 and 31. Modulo 19 the determinant coefficients are \((15,10,1)\). Lean checks that the discriminant 2 has no square root modulo 19 and that the leading coefficient is nonzero. This is a complete exclusion for the displayed triple and all two nonzero free generators. The counts for the full coordinate boxes and local filters are program results.

The four fixed pairs used for construction, including the selected \((2+i,5+2i)\), each give eight new rational parameters and 25 rational circle points counted at their parameters. None lifts to a distinct prime norm for \(R\).

The other signed profiles, untested fixed norms, larger \(R\), and rational points outside the replayed constructions remain open.

~~~sh
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessFivePrimeOneStar.py construct
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessFivePrimeOneStar.py 192
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessFivePrimeOneStar.py select 192
lake build +MagicSquareResearch.WitnessFivePrimeOneStar
~~~
