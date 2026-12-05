# Mixed cubed and squared rows at four split primes

No 9/9 board was recovered. The centre root is \(e=p^3q^2rs\) with four distinct odd split primes. The selected physical columns have offsets \(a,b,c=a+b,d=a-b\), with the two interiors in different corners.

| Row | \(a\) | \(b\) | \(c\) | \(d\) |
| --- | ---: | ---: | ---: | ---: |
| \(P\), depth 3 | 4 | 0 | 0 | 6 |
| \(Q\), depth 2 | 0 | 3 | 4 | 4 |
| \(R\), depth 1 | 2 | 0 | 2 | 0 |
| \(S\), depth 1 | 2 | 2 | 2 | 2 |
| Projection sign | + | − | + | + |

The reduced determinant of the exponent/sign rows in the search convention is 56. This gives four independent rows and excludes grouping rows with a single common exponent. The mixed depth signature differs from the earlier four-prime cubed and double-squared cases. The construction uses these four Gaussian blocks throughout.

## Physical equations and recovery

Write \(P,Q,R,S\) for the corresponding Gaussian generators. The raw word is the product of \(\operatorname{block}(P,6,j_p)\), \(\operatorname{block}(Q,4,j_q)\), \(\operatorname{block}(R,2,j_r)\), and \(S^2\), with \(\operatorname{block}(G,n,j)=G^j\bar G^{\,n-j}\). Its offset is the signed imaginary part of its square. At \(j_p=4\), the word has a rational factor \(p^2\), so \(p^4\mid a\). The odd \(q\) index gives \(q^2\mid b\). In fact the cubed-row divisibility holds at indices 2, 3 and 4.

With \(Z=R^4,\ W=S^4\), remove \(W\) from the signed squared words to get \(B_0,B_1,B_2,B_3\). Put \(F_0=B_2-B_0-B_1\) and \(H_0=B_3-B_0+B_1\). Alignment is equivalent to
\[
  \Im(WF_0)=\Im(WH_0)=0.
\]
The determinant is a homogeneous quadratic in the direction of \(Z\), including the point at infinity. A direction fixes the primitive candidate for \(Z\) up to sign. Then the direction of \(W\) is the line of \(\bar F_0\). The real part of \(F_0\) is odd on an integral fourth-power candidate of odd norm, so this line is defined. The recovery tests both signs of each Gaussian fourth power with no bound on either norm. If the first determinant vanishes identically, the replay switches which free block is eliminated. This fallback was not needed in the reported runs. Every recovered board is checked for integer square roots, positivity, distinctness, and all eight sums.

## Quotient and rational sections

Write \(\alpha=P/\bar P,\ \beta=Q/\bar Q,\ x=\alpha^2,\ y=\beta^2,\ U=Z/\bar Z\). After removing \(\bar P^{12}\bar Q^8\bar Z\) the signed strip has phases
\[
 (x^4U,\ -y^3,\ y^4U,\ x^6y^4).
\]
Divide the errors by \(y^3\) and set \(T=(y/x)^4,\ D=x^6y,\ V=x^4y^{-3}U\). The two quotient errors are \(F=(T-1)V+1,\ H=D-1-V\). For \(H\ne0\) the alignment condition is \(F=\lambda H\) for some rational \(\lambda\). The resulting unit-phase equation
\[
  (T+\lambda-1)V=\lambda D-(\lambda+1)
\]
is solvable for \(V\) of norm one, when its coefficient is nonzero, precisely when
\[
  2\lambda(\lambda+1)\Re D+2(\lambda-1)\Re T=\lambda^2+4\lambda-1.
\]
Thus a rational quotient point yields a rational determinant direction. Lifting it to the original phases also requires \(T=(y/x)^4\), \(D=x^6y\), odd prime norms, and both actual Gaussian fourth powers.

Use half angles \(t,z\) for \(T,D\). The quotient equation becomes
\[
 (\lambda^2-1)+(\lambda-1)(\lambda-3)t^2
 -(\lambda+1)(3\lambda+1)z^2-(3\lambda-1)(\lambda+3)t^2z^2=0.
\]
Writing this as \(z^2=(n_0+n_2t^2)/(m_0+m_2t^2)\), the cross determinant is \(n_0m_2-n_2m_0=16\lambda(\lambda^2-1)\). The generic smooth section has genus one in this quotient. The four nontrivial conic specializations \(\lambda=3,-1/3,1/3,-3\) reduce in pairs to
\[
 u^2=5+6v^2,\qquad 2u^2-3v^2=1.
\]
Each homogeneous conic has no nonzero rational point. Modulo 9 any integral solution has all three coordinates divisible by 3. Lean checks the residue implication in the kernel, then descends on the sum of absolute values over the integers and clears rational denominators. The half-angle charts cover this application since \(T=-1\) and \(D=-1\) each contradict Gaussian prime valuations at distinct \(p,q\). The same valuations rule out \(T=1\) and \(D=1\), the sections forced by \(\lambda=-1\) and \(\lambda=1\). If one error vanishes exactly, a rational norm-one phase would have real part \(1/2\), which is impossible over \(\mathbb Q(i)\).

The degenerate-support loci \(T=1\) and \(D=1\) supply rational determinant anchors. At \(T=1,\ y=x\) the two possible \(U\) are \(x^6\) and \(-x^{-8}\). The first lifts with \(Q=P,\ R=P^3,\ S=P^5\), and gives \(b=0\). At \(D=1,\ y=x^{-6}\) the two possibilities are \(-y^{-1}\) and \(x^{-8}y^7\). The second lifts with \(Q=\bar P^6,\ R=\bar P^{25},\ S=P^{12}\), and gives \(a=0\). At \(P=2+i\) the exact recovery finds the expected fourth powers in both cases. Each recovered board has nine positive square entries, three distinct values, and eight equal sums. Both controls use only the prime 5.

At \(P=5+4i\), set \(u=\Im(Q^2)/\Re(Q^2)\). The determinant coefficient polynomials have common content 2. Exact factorization gives a squarefree discriminant core of degree 16 in \(u\) and degree 32 after the Gaussian lift \(u=2v/(1-v^2)\). The two hyperelliptic genera are 7 and 15. The five section anchors come from \(y/x\in\{1,i,-1,-i\}\) and \(y=x^{-6}\). The replay constructs two order-nine osculations and six Hermite secants with contacts of orders 4 and 5, testing both relative square-root signs. Their residual intersection polynomials have degree seven and give no further rational root. None of the five anchors lifts to a distinct split prime norm for \(Q\). The affine point at infinity in \(u\) cannot come from an odd split prime norm, since it forces equal absolute coordinates of \(Q\). The factorization and intersection outcomes are program results. The Lean norm criterion and the four conic exclusions are symbolic statements independent of this finite replay.

## Local checks and supplementary range

At \(p\), evaluate in the split component killing \(P\) and set \(L=Q^+/Q^-\). For the local fourth-power ratios \(U=(R^+/R^-)^4\), \(V=(S^+/S^-)^4\), the normalized offsets modulo \(p^2\) are
\[
  (0,-L^6V,L^8UV,-U).
\]
Thus \(U=-L^{-2}\) and \(V=L^{-8}\). When \(p=41\) both are fourth powers precisely when \(q\) is a square modulo \(p\). At \(q\), set \(M=P^+/P^-\) in the component killing \(Q\). The normalized offsets are
\[
  (M^8UV,0,-M^{12},-U).
\]
They give \(U=M^{12},\ V=-M^{-8}\), requiring \(q\equiv1\bmod8\). Both unit systems have invertible Jacobian modulo the respective prime. The determinants with equations in a suitable order are \(-L^{14}V\) and \(-M^8U\), so each surviving system lifts at its own prime, including the two fourth roots.

The supplementary test fixes \(P=5+4i\) and checks \(Q=x+iy\) with \(2\le x\le192,\ 0<|y|<x\), coprime coordinates of opposite parity, and split prime norm distinct from 41. It visits 4,824 oriented \(Q\) generators, of which 1,138 satisfy both interior-prime tests and enter exact recovery. None gives a rational direction. These are counts from the program.

The pair \(P=5+4i,Q=80-13i\) of norms \(41,6569\) has unit fourth-power targets \((365,1609)\bmod41^2\) and \((4987443,9886013)\bmod6569^2\). The replay also finds simultaneous fourth-power directions at \(256,3,5,7,11,13,17,19,23,29,31\). Its exact noncollision test verifies two real directions with nine positive distinct values. In this test, after \(W\) is taken in the direction of \(\bar F_0\), every zero-entry or collision condition is a polynomial of degree at most two in the slope of \(Z\). None is proportional to the irreducible real determinant quadratic, which checks both branches.

The determinant coefficients \((23,6,21)\bmod43\) exclude rational directions. The discriminant is \(39\bmod43\). The Lean theorem `excluded_mod43` carries this exclusion over to all \(P\equiv5+4i,\ Q\equiv80-13i\bmod43\), with arbitrary \(S\ne0\) and \(R\) of norm nonzero modulo 43. The latter holds for split prime norms. The kernel checks all residues for a square root of the discriminant, and the leading coefficient handles the projective axis.

The remaining signed layouts, other \(P\), larger \(Q\), and rational points outside the checked constructions are open. The local filters only supplement the determinant construction and recovery.

Replay in the workshop.

~~~sh
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessCubedSquaredFour.py construct
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessCubedSquaredFour.py 192
lake build +MagicSquareResearch.WitnessCubedSquaredFour
~~~
