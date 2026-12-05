# One odd interior in a cubed center row

The center root is \(e=p^3qrs\) for four distinct split primes. The selected edge \(p\) row has index 5 at the second edge and index 0 elsewhere. The simple rows for \(q,r,s\) have signs \((+,+,-,-)\), \((+,-,-,+)\), and \((+,+,+,+)\), respectively. All four signed projections use the positive sign. The first pair of columns differs only in the \(r\) row, the second and third differ only in the \(q\) row, and the fourth has a different \(p\) index. Together with the constant \(s\) row these differences give rank four. The proportional-row and common-scale cases are absent. This profile is disjoint from the [two interior indices at depth two](WitnessFourPrimeTwoOdd.md) and [one interior index at depth two](WitnessFourPrimeOddInterior.md).

## Elimination and a conic quotient

Set \(C=\bar P^{12}\), \(B=P^{10}\bar P^2\), \(X=Q^4\), \(Z=R^4\), and \(W=S^4\). The signed stripped columns in physical order \((a,b,a+b,a-b)\) are
\[
 V_0=CXZ,\quad V_1=CX\bar Z,\quad V_2=C\bar X\bar Z,\quad V_3=B\bar X Z.
\]
Let \(F=V_2-V_0-V_1\) and \(H=V_3-V_0+V_1\). The edge equations are \(\operatorname{Im}(WF)=\operatorname{Im}(WH)=0\). At fixed \(P,Q\), their determinant is an exact quadratic in the projective coordinates of \(Z\). This gives both rational directions, including the projective axis when it occurs. The two errors have odd real parts at integral Gaussian fourth powers, so \(W\) has the unique direction of \(\bar F\) on a determinant root. The program tests the two signs of each primitive direction for exact Gaussian fourth powers and checks both edge equations, all nine integer squares, all eight sums, positivity, and distinctness. It has no search bound on \(R,S\). An identically zero first determinant is treated by exchanging \(R,S\). A double identity would make the two equations proportional on \((WZ,W\bar Z)\), by the [double identity algebra](WitnessCubedTwoFree.md). Each sign group contains two nonparallel coefficients at distinct fixed prime norms, and each pair of physical error-coefficient columns is independent. This excludes a double identity in the given profile. [Recovery and point replay](../evidence/WitnessFourPrimeCubedOdd.py)

For the quotient set
\[
 U=X/\bar X,\quad V=Z/\bar Z,\quad \kappa=B/C=(P/\bar P)^{10},
 \quad K=(P/\bar P)^5,\quad c=\operatorname{Re}K.
\]
After dividing \(F,H\) by \(C\bar X\bar Z\), they become \(1-U-UV\) and \(U+(\kappa-U)V\). Their determinant is equivalently
\[
 \operatorname{Im}\big((U+\kappa/U-\kappa-2)V\big)
 =\operatorname{Im}\big(U(1+\kappa^{-1})\big).
\]
Put \(T=\operatorname{Re}(U/K)\). The squared length left after fixing this projection is
\[
 D(T)=4(1+c^2)T^2-12cT+1+4c^2.
\]
In fact the coefficient of \(V\) has squared norm \(4T^2-12cT+1+8c^2\), and the square of the specified imaginary projection is \(4c^2(1-T^2)\). The conic \(Y^2=D(T)\) has the rational anchor \((c,2c^2-1)\). A finite lift requires \(1-T^2\) to be a rational square and the reconstructed \(U\) to be the ratio of a Gaussian fourth power to its conjugate. At the anchor those two circle points give \(U=1,\kappa\). The first has only a unit primitive Gaussian fourth-power direction. The second has valuation 10 at the Gaussian prime \(P\), incompatible with a fourth power. The discriminant of \(D\) in \(T\) is \(-16(2c^2-1)^2\), which is negative since \(c\) is rational. Thus the conic projection has two real branches throughout the real circle chart. The pullback to \(U\) has genus one, since \(D(1),D(-1)>0\) and its two simple roots each have two preimages. Pulling back by the fourth-power map \(Q/\bar Q\mapsto U\) gives genus seven.

## Prime 113 and exact local lifting

Take \(P=8+7i\), of norm \(p=113\). Choose the root \(i_0\) of \(-1\) over \(\mathbb Z_p\) with \(P^+=0\bmod p\), where \(A^+,A^-\) denote the two Gaussian evaluations. Then \(P^+\) has valuation one and \(P^-\) is a unit. The variables \(U,V,\kappa\) in the following equations are evaluated on the plus branch. The \(p\)-part of all three extreme columns is the same. The interior edge vanishes modulo \(p^2\); the signed relations \(a=b\), \(a+b=2a\) therefore give \(V=1\), \(2U=1\bmod p^2\). With \(Q=x+iy\), the Gaussian ratio \(\lambda=(x+i_0 y)/(x-i_0 y)\) has \(2\lambda^4=1\bmod p^2\). All four roots modulo \(p\) are simple. Lifting them gives the four slopes \(y/x\bmod113^2\) listed in the replay. A generator at a projective axis would give \(\lambda=\pm1\), so \(x\) is a unit at \(p\).

There is one more necessary condition. The minus components of \(F,H\) have valuations at least 12 and exactly 2, respectively. If \(W^\pm\) are units, then \(v_p(F^+)\ge12\) and \(v_p(H^+)=2\). Since \(F^+\) is a unit times \(1-U-UV\), this gives \(V=U^{-1}-1\bmod p^{12}\). The plus component of \(H\) is consequently
\[
 H^+\equiv (P^-)^{12}(Q^-)^4(R^-)^4(2U-1)\pmod{p^3}.
\]
The minus component satisfies
\[
 H^-/p^2\equiv(P^-)^8(Q^+)^4(R^-)^4\pmod p.
\]
The equality \(W^+H^+=W^-H^-\) now requires \((2U-1)/p^2\) to be a nonzero fourth power modulo \(p\).

These conditions also supply actual local solutions at \(p\). In the determinant equation \(F^+H^- - F^-H^+=0\), divide by \(p^2\). After removing unit Gaussian factors the left side reduces modulo \(p\) to \(1-U-UV\) times a unit times \(V^{-1}\). Its derivative at \(V=1\) is a unit. Hensel lifting gives \(V\) there. The determinant and the valuations of the minus components then give \(V=U^{-1}-1\bmod p^{12}\). It is a fourth power by Hensel, and \(H^-/H^+\) is a unit fourth power by the nonzero leading-residue condition. These determine unit Gaussian \(R,S\) quotients locally and satisfy both edge equations. At seven the depth-three \(p\) coefficients are horizontal because \(P\equiv1\bmod7\). The axes of \(R^4,S^4\) can be chosen to cancel the axis of \(Q^4\), giving all four projections zero modulo seven.

## Exact searches and control

For \(Q=x+iy\) the program covered \(2\le x\le8192,\ 0<|y|<x\), coprime coordinates of opposite parity, and split prime norm distinct from \(p\). It enumerated all four required slopes modulo \(113^2\) inside this range. There were 1,620 prime generators at that stage and 404 passing the fourth-power condition modulo \(113^3\). All 404 had irrational or absent determinant directions. The free \(R,S\) heights were unrestricted. This is the exact program range.

The direct conic search tested all 20,087 reduced secant slopes \(n/d\) with \(|n|,d\le128\), \(d>0\). None of the second intersections in this range passed the circle rational-square test. The two lifts of the anchor are excluded separately as above.

The positive control uses \(P=S=2+i\), \(Q=2-i\), \(R=(2-i)^2\), cubic indices \((5,6,0,0)\), \(q\) signs \((+,+,+,-)\), \(r\) signs \((+,+,-,-)\), and projection signs \((+,+,-,-)\). The row determinant is \(-4\). The replay recovered \(R^4=-527+336i\) and \(S^4=-7+24i\) from the direction \((527:-336)\) and its recovered partner. It checked the nine square roots in \(\{15625,78125,109375\}\) and all eight sums of \(18{,}310{,}546{,}875\). Its norms are \(5,5,25,5\). This control detects a sign or conjugation error in either of the two recovery stages. [Search and control audit](../evidence/WitnessFourPrimeCubedOddSearch.log)

The fixture \(Q=410-397i\) has prime norm \(325709\), leading residue \(2\) at \(113^3\), and a positive nonsquare determinant discriminant. Reducing the projected words modulo that irreducible quadratic shows both real solutions have nine distinct positive values after normalization. The congruence certificate instead uses the residue obstruction modulo 11. It covers every \(Q\equiv3-i\pmod {11}\), including the fixture, and every \(R,S\) of unrestricted height having nonzero \(R\) norm modulo 11 and \(S\ne0\). For all nonzero projective coordinate pairs of \(R^4\) modulo 11 the Lean table excludes the determinant equation. The theorem starts from the signed Gaussian index words. [Lean certificate](../lean/MagicSquareResearch/WitnessFourPrimeCubedOdd.lean) · [Lean audit](../evidence/WitnessFourPrimeCubedOddLean.log)

An additional modular replay finds failures at 11, 13 or 17 for every one of the 404 surviving edge generators in the finite program range. The first failing modulus is 11 for 131 generators, 13 for 87 and 17 for 186. This motivated the independently chosen sign-compatible corner below. [Edge local audit](../evidence/WitnessFourPrimeCubedOddLocal.log)


## A sign-compatible corner at prime 37

At \(P=6+i\) choose indices \((0,5,0,0)\), simple rows \((+,-,-,-)\), \((+,-,-,+)\), and \((+,+,+,+)\), and projection signs \((+,-,+,+)\). The centered matrix has rank four. With the above notation its stripped words are \(CXZ,-B\bar X\bar Z,C\bar X\bar Z,C\bar X Z\). The corner at position 1 vanishes modulo \(37^2\). The extreme columns differ on the \(q\) and \(r\) rows separately, so the two fourth-power ratios \(U,V\) must both equal one modulo \(37^2\). Thus \(37^2\) divides one of \(x,y,x-y,x+y\) for \(Q=x+iy\), since for primitive coordinates the odd prime 37 can divide at most one factor of \(\operatorname{Im}(Q^4)=4xy(x-y)(x+y)\).

The normalized errors are \(F'=\kappa+1-UV\), \(H'=(1-U)V-\kappa\). In the split local chart at 37 the determinant reduces, after dividing out the common power of 37, to \((2U-1)V=1\bmod37^{10}\). Its derivative at \(V=1\) modulo 37 is a unit. The minus component of \(F\) has valuation two, while \(F^+\) is congruent to \((P^-)^{12}(Q^-)^4(R^-)^4(U-1)\) modulo \(37^3\). Therefore \((U-1)/37^2\) must be a nonzero fourth power modulo 37. The same Hensel argument as for the edge proves sufficiency for local unit \(R,S\) quotients at 37. At other finite moduli where \(Q\equiv1\) and \(P\) has unit norm, take \(R=1,S=\bar P^2\). The product \(W B\) is real and the three extreme signed projections coincide. This gives a local test point for that residue class of \(Q\).

The real phase determinant again has a conic quotient. Writing \(c=\operatorname{Re}\kappa\) and \(t=\operatorname{Im}X/\operatorname{Re}X\), the complement of the prescribed projection has square class
\[
  (c^2+12c+12)t^4+(2c^2+12c+8)t^2+c^2.
\]
It follows from \(\operatorname{Im}\big(((2U-1)/\kappa+U-1)V\big)=\operatorname{Im}(U-\kappa)\). The quotient \(T=t^2\) has rational points at \(T=0,-1\). The guided corner batch uses the stronger local conditions at 37 to generate actual prime \(Q\) and recover the two free blocks exactly, then checks the full grid whenever both fourth powers exist. [Corner replay](../evidence/WitnessFourPrimeCubedOddCorner.py)


Within \(2\le x\le8192,\ 0<|y|<x\), the program includes both conjugations of every primitive \(Q\) of odd split prime norm distinct from 37 that meets the necessary congruences. There were 14,168 generators at \(37^2\) and 3,525 with the nonzero fourth-power leading residue at \(37^3\). None supplied a rational determinant direction for the free \(R^4\). Neither free block was bounded.

A concrete viable test is \(Q=5336+1229i\), of prime norm \(29{,}983{,}337\), with leading residue 9 at \(37^3\). It has a positive nonsquare determinant discriminant and two real solutions with nine positive distinct values. The finite residue replay exhibits both free fourth-power directions satisfying the exact edge equations at each of \(256,3,5,7,11,13,17,19,23,29,31\). The listed directions are modular or real according to their respective test. The exact rational determinant test gives no direction for this \(P,Q\). [Corner search and modular directions](../evidence/WitnessFourPrimeCubedOddCorner.log)

## Verification and remaining ranges

The Lean kernel checks the entire depth-two exclusion and the stated residue class on the prime-113 edge. Its audits use only the standard axioms displayed by the compiler. The cubed-center coordinate, secant and local counts, including the prime-37 corner, are program results. Larger \(Q\) outside the certified edge residue class, larger \(Q\) for the corner, and other placements and prime generators in the rank-four cubed family remain open.

Run these in the workshop.

```sh
lake build +MagicSquareResearch.WitnessFourPrimeTwoOdd
lake build +MagicSquareResearch.WitnessFourPrimeCubedOdd
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessFourPrimeCubedOdd.py 128 8192
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessFourPrimeCubedOdd.py local 8192
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessFourPrimeCubedOddCorner.py 8192
```
