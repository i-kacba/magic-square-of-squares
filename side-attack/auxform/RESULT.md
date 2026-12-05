# Explicit centre bounds from auxiliary forms

[proved] With all eight progressions primitive, \(e>\sqrt{584325558976905216/7441}=8\,861\,592.789\ldots\), so \(e\ge8\,861\,593\). Four explicit quadratics give this bound with no height search. They do not need sign agreement at 5 or 7.

[proved] For unrestricted primitive boards the local difference argument gives \(e>625/2\). The existing centre support theorem alone raises this to \(e\ge27625\). The campaign's stated cubed-centre theorem on the two simple primes further gives \(e\ge32045\). These last two bounds use the cited results as inputs.

## 1. Signs and the linear baseline

[proved] For \(p\mid\gcd(a,b)\), let \(F_p\) be the mixed difference \(F=\sum_{i,j}w_iw_j z_{ij}\), \(w_{\pm1}=1,w_0=-2\), with each root signed to equal \(e\) modulo \(p\) for odd \(p\), or modulo 4 for \(p=2\). Primitivity makes \(e\) a unit. For \(A=v_p(a), B=v_p(b)\),
\[
 v_p(F_p)=2A+2B+v_p(15/16).
\]
In the binomial series only even bidegrees \((r,s)\) with \(r,s\ge2\) survive, starting with \(-15a^2b^2/(16e^7)\). The odd-prime binomial coefficients are integral and successors gain at least two powers above \(2A+2B\). At 2 the coefficient in the normalized variables \(a/e^2,b/e^2\) has valuation \(2-r-s-v_2(r!)-v_2(s!)\). Since \(v_2(n!)\le n-1\), every successor gains at least \((r-2)(A-2)+(s-2)(B-2)>0\) over the first term. Thus \(F_p\ne0\). For any signs, \(|F|<16e\) by weighted Cauchy–Schwarz, since the absolute weights have sum 16 and their weighted mean square is \(e^2\). For all positive roots the manuscript proves \(0<-F<ce\), \(c=2\sqrt6+\sqrt2-6\). [Manuscript, mixed difference](../../paper/Manuscript.tex)

[proved] Let \(\theta_z=\chi_{12}(z)\) on positive roots. The sign multiplier from the dyadic orientation to the triadic one is \(\theta_z\theta_e\). In physical order \(A,B,C;D,e,F;G,H,I\), each outer row and column is primitive. A common prime in such a line divides \(e\) by the sum and then \(a,b\) by the two corners. The manuscript's primitive sphere character law and \(\chi_4(e)=1\) give
\[
 \theta_B=\theta_A\theta_C,\quad \theta_D=\theta_A\theta_G,\quad
 \theta_F=\theta_C\theta_I,\quad \theta_H=\theta_G\theta_I .
\]
Thus the 2 and 3 orientations coincide everywhere exactly when all \(\theta_z=\theta_e\). In general, the four arithmetic corners are the four physical edges, whose relative signs have product \(+1\). Passing from \(F_2\) to \(F_3\) changes the weight-one terms modulo 4 by \(2\) times an even count. The changes from the other terms are multiples of 4. Hence \(4\mid F_3\), giving \(e>243/4\) on every primitive board. If the orientations coincide, their common integer is divisible by \(2^8 3^5\). [Manuscript, character laws](../../paper/Manuscript.tex)

[proved] If \(5\nmid e\), the only \(d\) with both \(1\pm d\) squares modulo 5 is zero. Thus \(5\mid a,b\), and \(F_5\) is even with \(v_5(F_5)\ge5\), giving \(e>3125/8\). If \(5\mid e\), square residues force exactly one step, say \(D\), to vanish modulo 5. Indeed \(a,b\in\{0,\pm1\}\bmod5\), and if both are nonzero one of \(a\pm b\) is \(\pm2\). Primitivity excludes both vanishing. Both endpoints in the central progression with step \(D\) are divisible by 5, so \(25\mid D\). In the parallel line with smaller midpoint square \(M=e^2-|S|\), where \(S\) is the other step, \(M\) is a 5-unit. Sign the endpoints to agree with its fixed midpoint root modulo 5. Their second difference \(T\) has valuation \(2v_5(D)\) by the expansion with leading coefficient \(-1/4\). It is even and \(|T|\le4\sqrt M<4e\) by weighted Cauchy–Schwarz, so \(e>5^{2v_5(D)}/2\ge625/2\).

[proved] With eight primitive progressions, the manuscript gives \(e\equiv1\bmod24\), physical corner roots \(1\bmod24\), physical edge roots \(\pm1\bmod24\), and \(16\mid a,b\). Hence the same orientation gives \(F_2,F_3\), flipping only arithmetic corners. Modulo 5, the \(5\mid e\) case above would give a nonprimitive central progression. At 7, \(e\) is a unit, and \(1\pm d\) both squares forces \(d\in\{0,\pm1\}\). If both steps are nonzero one of their sum and difference fails. If just one is nonzero a full outer progression vanishes modulo 7. Thus \(1680\mid a,b\). [Manuscript, common residues](../../paper/Manuscript.tex)

[proved] In that common orientation \(F_{23}\) is at most the positive-root \(F<0\) and at least the value with all four arithmetic corners flipped. The negative of the latter is the corner sum plus twice the axial sum minus \(4e\), strictly below \(8e\) by concavity. Thus \(e>2^{12}3^5/8=124416\). If the orientation also agrees at \(p=5\) or \(7\), multiply the numerator by \(5^5\) or \(7^4\), respectively. If both agree this gives \(e>933508800000\). When signs differ at an odd shared prime, the normalized value modulo that prime is the weighted sum of the relative signs, which can be a unit. The square congruences at an individual odd prime allow all root sign choices locally. The valuations from individually oriented \(F_5,F_7\) therefore enter one product only when proved for the same integer. If the common orientation is positive, \(c\) can be used in place of \(8\).

## 2. The four quadratic forms

[proved] Set \(x=a/(4e^2), y=b/(4e^2)\). The normalized root in the oriented chart is \(1+2f(ix+jy)\), where
\[
 f(t)=\frac{\sqrt{1+4t}-1}{2}
 =\sum_{n\ge1}(-1)^{n-1}\frac{1}{n}\binom{2n-2}{n-1}t^n .
\]
The coefficients are integral. The convergent series gives the branch \(1\bmod4\) at 2 and \(1\bmod p\) at odd shared primes. Thus an integer form of Taylor order \(T\) gains at least \(T(\min(v_2(a),v_2(b))-2)\) at 2 and \(T\min(v_p(a),v_p(b))\) at a compatible odd shared prime.

[proved] In the common 2,3 orientation let \(A_i=z_{i0}, B_j=z_{0j}\) be the four positive axial roots, \(C_{ij}=z_{ij}\) the four signed corners, with \(i,j=\pm1\). Write \(S_A,P_A\) for the sum and product of \(A_-,A_+\), and similarly \(S_B,P_B\). Use these nine expressions in the following order.
\[
 \begin{gathered}
 e^2,\quad e\sum C_{ij},\quad e(S_A+S_B),\quad
 \sum C_{ij}(A_i+B_j),\quad (C_{--}+C_{++})(C_{-+}+C_{+-}),\\
 \sum C_{ij}(A_{-i}+B_{-j}),\quad
 C_{--}C_{++}+C_{-+}C_{+-},\quad S_A S_B,\quad P_A+P_B .
 \end{gathered}
\]

| Form | Coefficients in order |
|---|---|
| \(Q\) | \(-1560,304,256,0,97,-640,756,208,854\) |
| \(H\) | \(2712,1584,-1920,-448,543,-128,-1204,-48,1834\) |
| \(R\) | \(-5784,-80,1792,256,-47,-1664,2740,592,1270\) |

[proved] The fourth quadratic, antisymmetric on exchange of the axes, is
\[
 J=224e(S_A-S_B)-334(P_A-P_B)
 +25\bigl(\sum_i C_{i,-}C_{i,+}-\sum_j C_{-,j}C_{+,j}\bigr)
 +\sum_{i,j}C_{ij}\{16(A_i-B_j)+96(A_{-i}-B_{-j})\}.
\]

[computed] After division by \(e^2\) all four forms are even in both variables, of Taylor order 10, and vanish identically on each axis. The axis identities are verified by collapsing to \(1,\sqrt{1+4t},\sqrt{1-4t}\) and reducing the endpoint squares. Their series are thus divisible by \(x^2y^2\). The degree-10 leading part of each symmetric form is
\[
 x^2y^2(x^2+y^2)\,[L(x^2-y^2)^2+(L+K)x^2y^2]
\]
with \((L,K)=(1638400,-1490944),(4341760,-17317888),(1966080,5849088)\) for \(Q,H,R\). For \(J/e^2\) it is
\[
 x^2y^2(x^2-y^2)\,[518144(x^2-y^2)^2-2230272x^2y^2].
\]
The degree-12 coefficients of \(Q,J\) are multiples of 3. Every coefficient of \(J\) in degrees 12 and 14 is divisible by \(2^{12}\). [Certificate](verify.py)

[computed] For \(x=4X,y=4Y\) the following substitutions produce coefficientwise congruences for the Taylor polynomials of degree less than 22. The omitted terms have valuation at least 44. These are symbolic coefficient checks, with \(U,V\) formal integral variables.

| Form | \(X^2\) | \(Y^2\) | Value |
|---|---|---|---|
| \(H\) | \(1+8U\) | \(1+8V\) | \(0\bmod2^{40}\) |
| \(Q\) | \(4+32U\) | \(1+8V\) | \(0\bmod2^{41}\) |
| \(Q\) | \(64U\) | \(1+8V\) | \(0\bmod2^{42}\) |
| \(Q\) | \(4U\) | \(4V\) | \(0\bmod2^{42}\) |
| \(R\) | \(16+128U\) | \(1+8V\) | \(0\bmod2^{44}\) |

[proved] The full \(J\) series is divisible by \(x^2y^2(x^2-y^2)\) by antisymmetry. Division by these monic factors preserves the coefficient congruences degree by degree. When \(\min(v_2(x),v_2(y))=2\), its normalized leading quotient has exact valuation 19. Indeed \(518144/2^{11}=253\) and \(-2230272/2^{11}=-1089\) are odd, and \((X^2-Y^2)^2+X^2Y^2\) is odd when at least one of \(X,Y\) is odd. Quotients from degrees 12 and 14 have valuation at least \(2(n-6)+12\), and those from degree \(n\ge16\) at least \(2(n-6)\), both strictly above 19. Therefore
\[
 v_2(J)=2v_2(x)+2v_2(y)+v_2(x^2-y^2)+19 .
\]
Distinctness gives \(x^2\ne y^2\), so this is finite.

[proved] Put \(h=\min(v_3(x),v_3(y))\ge1\) and \(\ell=|v_3(x)-v_3(y)|\). For \(\ell>0\), the favoured degree-10 endpoint monomial is uniquely of lowest valuation for \(Q,H,R\), since \(v_3(L)\) is 0, 0, 1, respectively. All higher terms have \(x^2y^2\) as a factor and degree at least 12. Thus the exact valuations are \(10h+2\ell,\ 10h+2\ell,\ 10h+2\ell+1\), respectively. For \(\ell=0\) put \(x=3^h X,y=3^h Y\) with units \(X,Y\). For \(Q\), after removing \(3^{10h+2}\) the leading term is a unit. Its normalized bracket reduces to \(((X^2-Y^2)/3)^2+1\bmod3\), while \(X^2+Y^2\) and \(X^2Y^2\) are units. Degree 12 has valuation at least \(12h+1\) and higher degrees at least \(14h\). Hence \(v_3(Q)=10h+2\) for equal depths as well.

[proved] For \(J\) with equal triadic depths write \(\delta=(X^2-Y^2)/3\). After extracting \(3^2\) the leading bracket reduces to \(2\delta^2+1\bmod3\). If \(\delta\) is a unit this residue is zero, and otherwise \(X^2-Y^2\) is divisible by 9. Thus the bracket and the antisymmetric factor together gain at least four powers over \(10h\). The degree-12 part gains one from its coefficients and one from antisymmetry. Higher terms start at degree 14. Consequently \(v_3(J)\ge14\) in this case, and its nonvanishing is certified at 2.

## 3. Real size and the bound

[proved] Normalize \(e=1\) and put \(u=a/e^2,v=b/e^2\), with \(|u|+|v|<1\). The unsigned corners are \(c_{ij}=\sqrt{1+iu+jv}\). Every orbit sum of absolute products is at most its number of terms by \(2|zw|\le z^2+w^2\) and averaging over the reflections and swap. The analogous bound for single magnitudes follows by concavity. In particular \(|R|\le39208 e^2\).

[proved] For \(Q\), the coefficient at a signed corner is \(304-640(A_{-i}+B_{-j})<0\), since the latter axial sum is at least 1. The far product sum satisfies
\[
 \sum c_{ij}(A_{-i}+B_{-j})\le (S_A+S_B)\sum c_{ij}/2\le2\sum c_{ij}
\]
by pairing larger corner group sums with smaller axial roots in each direction. Thus the corner-linear contribution is at most \(976\sum c_{ij}\le3904\) in magnitude. The full upper bound is \(-1560+1024+3904+388+1512+832+1708=7808\). For the lower side the axial terms are positive and the possible negative contributions have total magnitude at most \(1560+3904+388+1512=7364\). This gives \(|Q|\le7808 e^2\).

[proved] For \(H\), separate the axial and constant part \(B_0=2712-1920(S_A+S_B)-48S_A S_B+1834(P_A+P_B)\). Here \(P_A+P_B\ge1\) by concavity on the triangle and \(S_A=\sqrt{2+2P_A}\), \(S_B=\sqrt{2+2P_B}\). The function \(g(t)=1834t-1920\sqrt{2+2t}\) is increasing and convex on \([0,1]\). Jensen's inequality gives \(B_0\ge2712+2g(1/2)-192=4354-3840\sqrt3>-2298\), while \(B_0\le2712+2g(1)<0\).

[proved] The coefficient \(1584-448(A_i+B_j)-128(A_{-i}+B_{-j})\) at each signed corner is positive since each axial sum is at most \(\sqrt6\). Write \(s=S_A+S_B\ge2+\sqrt2\). The near product sum with \(c_{ij}\) is at least the far product sum by the same pairing argument used for \(Q\). Together they sum to \(s\sum c_{ij}\). Thus the absolute linear contribution is at most \((1584-288s)\sum c_{ij}\le4032-1152\sqrt2<2403\). The absolute bound 4580 on the corner-quadratic contribution gives \(H<6983\) on the upper side.

[proved] For the lower side the corner-quadratic part is \(543\) times the product of the opposite signed pair sums minus \(1204\) times the sum of the opposite signed pair products. If both opposite products are negative this is at least \(-2172\). If exactly one is negative it is at least \(-1204-1086\sqrt2>-2740\), since the opposite-sign pair sum has magnitude at most \(\sqrt2\) and the other at most 2. If all signs agree the lower bound is \(-2408\).

[proved] For the one remaining case, two same-sign pairs of opposite signs to one another, reflect so \(u,v\ge0\). Write \(r_1,r_2\) and \(d_1,d_2\) for the unsigned magnitude sums and differences within the opposite pairs, starting respectively at \((+,+)\) and \((+,-)\). Put \(t_1=(A_+-A_-)+(B_+-B_-)\), \(t_2=(A_+-A_-)-(B_+-B_-)\). The signed linear term has magnitude at most
\[
 (1584-288s)|r_1-r_2|+160|d_1t_1-d_2t_2|.
\]
We have \(r_i^2+d_i^2=4,\ r_i\ge\sqrt2\), and \(0\le d_2t_2\le d_1t_1\le\sqrt2\,d_1^2\). The latter uses \(|d_2|\le d_1,\ |t_2|\le t_1\), matching signs for \(d_2,t_2\), and \(t_1\le\sqrt2(u+v)\le\sqrt2 d_1\). The linear magnitude is therefore at most \((601/(2\sqrt2)+160\sqrt2)(d_1^2+d_2^2)\). The corner-quadratic term is at least \(-4580+602(d_1^2+d_2^2)\), so their sum is at least \(-4580\). Combining the cases proves \(|H|<7441 e^2\).

[proved] For \(J\) the axial part is \(j(P_A)-j(P_B)\), with \(j(t)=224\sqrt{2+2t}-334t\). This function is decreasing, so that part has magnitude at most \(334-224(2-\sqrt2)<203\). The corner products contribute at most \(100\) in magnitude. Each near or far axial difference has magnitude less than 1 because its squared radicands differ by at most \(|u|+|v|<1\), and \(|\sqrt{z}-\sqrt{w}|\le\sqrt{|z-w|}\). The remaining contribution is at most \(448\). Thus \(|J|<751 e^2\).

[proved] The following cases cover every all-eight-primitive board. The dyadic pair records \(v_2(X),v_2(Y)\) with \(x=4X,y=4Y\), allowing a swap. In every case the chosen integer is nonzero by the valuation argument.

| Dyadic pair | Triadic depths | Form | Guaranteed divisor |
|---|---|---|---|
| both 0 | unequal | \(H\) | \(2^{40}3^{12}\) |
| both 0 | equal | \(J\) | \(2^{34}3^{14}\) |
| \(0,2\) | unequal | \(R\) | \(2^{44}3^{13}\) |
| \(0,2\) | equal | \(J\) | \(2^{35}3^{14}\) |
| all other pairs | unrestricted | \(Q\) | \(2^{41}3^{12}\) |

[proved] The smallest ratio of guaranteed divisor to real size multiplier is \(2^{40}3^{12}/7441\). This proves the headline bound. The proof only needs \(16\mid a,b\), agreement of the 2 and 3 orientations, and positivity of the axial roots in that orientation. At a shared \(p=5,7\) where that same orientation agrees with \(e\), all the selected forms also gain \(p^{10\min(v_p(a),v_p(b))}\) by their order. The bound on \(e\) then gains \(p^{5\min(v_p(a),v_p(b))}\). When both signs agree the guaranteed extra factor is \(35^5\).

## 4. Cubic trial and asymptotic scope

[computed] The exact jet matrix uses squarefree products of the eight noncentral roots and factors \(e,a/4,b/4\) of weights \(1,2,2\). Repeated roots are eliminated by the nine square identities. For degrees 1, 2, 3 the spaces have dimensions 9, 39, 111. At a single sign point the highest nonzero orders are 4, 10, 18. The degree-3 order-18 rational kernel has dimension one. That form did not produce a better certified bound.

[computed] A shorter invariant cubic \(C\) of order 14, with coefficient norm 1680, is specified in the certificate. Its leading coefficients at \((4,10),(6,8),(8,6),(10,4)\) are \(20643840,-30965760,-30965760,20643840\). [Certificate](verify.py)

[proved] On the common 2,3 branch with \(16\mid a,b\), \(2^{44}\mid C\). The only terms with coefficient valuation plus twice the total degree below 44 are the two middle degree-14 terms, both at valuation 43 in the both-unit substitution \(x=4X,y=4Y\). They cancel modulo the next power if \(X,Y\) are odd and both gain if either is even. At 3, if the two depths are both 1, the leading outside terms sum to a unit after stripping \(3^{16}\). The degree-16 coefficients are multiples of 3. If the depths are 1 and 2, the favoured outside term has valuation 20 and the higher terms have valuation at least 21 by the checked jets. Thus in both cases \(C\ne0\) and \(3^{16}\mid C\). In the remaining triadic cases \(v_3(a)+v_3(b)\ge4\), and the linear form already gives \(e>2^{12}3^9/8\). The cubic yields the unconditional all-eight-primitive bound \(e>(2^{44}3^{16}/(3360\sqrt2))^{1/3}\) by \(|C|\le1680(\sqrt2e)^3\), weaker than the quadratics.

[proved] The square map \(V\to\mathbf P^2\) is finite of degree \(2^8\). The eight distinct noncentral linear forms have independent square classes over the chart \(m=1\), detected along their zero lines. The root hyperplane class \(L\) satisfies \(2L=\pi^*\mathcal O(1)\), so \(L^2=64\). For the 128-fold cover in the brief, with \(L\) pulled back, the corresponding square is \(8192\).

[proved] For an ample class \(L\) on a projective surface, \(h^0(DL)=L^2D^2/2+O(D)\). Vanishing below \(T\) at a smooth point imposes at most \(T(T+1)/2\) conditions. Thus with one marked smooth sign point the dimension-count rates are \(T/D<8\) on \(V\) and \(T/D<64\sqrt2\) on the cover, in the sense that any fixed smaller rate works for all large \(D\). With \(r\) distinct marked smooth points the corresponding rate is \(\sqrt{L^2/r}\). These are upper bounds for two degree-\(D\) sections whose divisors intersect properly and vanish to order \(T\) at the \(r\) points, since the total intersection multiplicity there is at least \(rT^2\). Fixed curve components can change what a single section achieves. A coarse absolute bound for one section is \(T/D\le2L^2\) at a point étale over the base, by intersecting with a general pullback of a line through its image. The pencil has a smooth member at the point and can avoid fixed curve components of the section since the base map is finite.

[proved] On \(V\) the effective compatible 2,3 modulus bases per order are at least 6 for unrestricted depths and 12 with eight primitive progressions. With 5 and 7 also oriented compatibly the all-eight-primitive base is 420. The positive primitive progression lift on the cover can lie on different sign charts or twists. On the untwisted all-plus chart let \(G_L=g_L/(4e)\). It has integral series in \(x,y\), constant 1 and an even linear coefficient, since \(G_L-1=(2f(t_w)+f(t_x)+f(t_y))/2\) and the endpoint linear forms are congruent modulo 2. Thus \(G_L(2x,2y)\in1+4\mathbf Z[[x,y]]\), and \(\sqrt{G_L G_{L'}}\) has integral coefficients after this rescaling. This proves an effective dyadic gain of at least \(\min(v_2(a),v_2(b))-3\) per order for those coordinates in that chart. It does not settle compatible lift signs or valuation gains in every twist.

[heuristic] Ignoring auxiliary coefficient heights and assuming nonvanishing, a fixed compatible base \(B\) suggests a scale of \(B^8\) on \(V\) and \(B^{64\sqrt2}\) on the cover at one marked point. The dimension argument provides no coefficient bound or exclusion of the common zero locus over the admissible real region. Multiple sign points cost jets. A fixed modulus base and a bounded order-to-degree ratio yield a finite height cutoff, not nonexistence.

## 5. Unrestricted primitive boards using prior support results

[proved] The established centre support theorem gives at least three distinct split primes in \(e\), with at least five factors counted with multiplicity if there are precisely three. Four distinct split primes cost at least \(5\cdot13\cdot17\cdot29=32045\). Three split primes can give \(e=5^3\cdot13\cdot17=27625\) by this constraint. If either larger prime differs from \(13,17\), the minimum is at least \(5^3\cdot13\cdot29\). Four or more factors of 5 cost at least \(5^4\cdot13\cdot17\), while assigning one of the two extra factors to a prime other than 5 costs at least \(5^2\cdot13^2\cdot17\). Thus only \(27625\) can fall below \(32045\). [Centre support proof reference](../../notes/ThreePrimeCenterExclusion.md)

[proved] To exclude \(27625\) use the campaign's stated result for \(e=p^3qr\) with three distinct split primes, that at least one of \(q,r\) divides none of the four offsets. At \(q=13\) and \(r=17\), where \(m=0\), having all four offsets nonzero would require a square \(t=b/a\) with \(1\pm t\) nonzero squares. The square ratios up to sign are \(1,3,4\) at 13 and \(1,2,4,8\) at 17. Direct substitution excludes each. Thus both simple primes divide an offset, contradicting the stated theorem. This gives \(e\ge32045\) using that prior input. The auxiliary difference bound alone remains \(e>625/2\). [Cubed-centre theorem and audit reference](../../notes/README.md#L227)

## Exact reproduction

[computed] Both commands use the Python standard library. The proof certificate uses symbolic coefficient arithmetic and does not search for boards, centres, or steps.

    cd side-attack/auxform
    python3 -B auxform.py
    python3 -B verify.py

