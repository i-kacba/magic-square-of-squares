# The function-field lattice model

Four actual quadratic twists over $\mathbb C(t)$ realize the second review's numerical constraints with three independent shortest vectors on each axis. The axis Grams admit degree-two atoms. The marked points do not realize the coordinate identities of a grid.

## Scope of the geometric theorem

Let $U^\times$ be the open locus of the projective surface of square roots where the nine entries are distinct and nonzero. Constant grids exist over $\mathbb C$: the usual Lo Shu entries $1,\ldots,9$ have complex square roots. Multiplying the nine roots by a common $r(t)\in\mathbb C(t)^\times$ can make every entry vary with constant projective class. A genuinely nonconstant projective grid over $\mathbb C(t)$ is equivalent to a rational curve meeting $U^\times$. A nonconstant map from $\mathbb P^1$ to the normalization of its image forces genus zero by Riemann–Hurwitz, and a rational parametrization gives the converse.

Bruin–Thomas–Várilly-Alvarado, Theorem 1.5, proves **finiteness** of the curves of geometric genus zero or one. Their §7 explicitly leaves the special curves unclassified on this surface. Auel–Singer, Proposition 3.1, classifies the nondistinct locus, including its 128 rational conics. Their Remark A.2 leaves open whether these are all conics. These sources leave the existence of a rational curve meeting $U^\times$ unresolved. [BTVA, Theorem 1.5](https://arxiv.org/pdf/1912.08908v3#page=7) · [BTVA, §7](https://arxiv.org/pdf/1912.08908v3#page=21) · [Auel–Singer, Proposition 3.1](https://arxiv.org/pdf/2609.09351#page=16) · [Auel–Singer, Remark A.2](https://arxiv.org/pdf/2609.09351#page=41)

The later computational report M3-12 gives a genus-zero classification by an explicit symmetric differential, a pencil of cubics and genus computations. Its stated corollary excludes nonconstant projective families meeting the distinct locus, and its corrections explain the common-scale exception. The lattice example below is independent of that classification. [M3-12, verification and corrections](https://github.com/drew2apps/magic-square-of-squares-lean/tree/main/experiments/research-pairing/round16_moonshot)

## Twists, degree and height

Write $b_0=h^2d$ with $d$ a squarefree polynomial and $h\in\mathbb C(t)^\times$. On $E_{b_0}\colon y^2=x^3-b_0^2x$, the preliminary coordinate change is $(x/h^2,y/h^3)$. For a nonsquare class let $C$ be the smooth projective curve $s^2=d(t)$. Over $\mathbb C(C)$, $(x/b_0,y/(h^3s^3))$ identifies the twist with $E_0\colon y^2=x^3-x$. Descent identifies $E_{b_0}(\mathbb C(t))$ with maps $f\colon C\to E_0$ satisfying $f\circ\iota=-f$ for the deck involution $\iota$. Choosing a ramification point $w$ as the Abel–Jacobi origin gives

$$E_{b_0}(\mathbb C(t))\simeq E_0[2]\oplus\operatorname{Hom}(J(C),E_0).$$

Indeed $f(w)\in E_0[2]$ and $\iota$ acts by $-1$ on $J(C)$ since $p+\iota(p)\sim2w$. The Hom group is torsion-free, so the torsion is exactly the four points in $E_0[2]$. Over $\mathbb C$, multiplication by $i$ is $[i](x,y)=(-x,iy)$ and the Hom group is a free $\mathbb Z[i]$-module. The real rank is even. For the square class, $E_{b_0}(\mathbb C(t))\simeq E_0(\mathbb C)$ and every point has height zero.

Put $D=\deg d$ and $N=2\lceil D/2\rceil$. There are $N$ branch points, including infinity exactly when $D$ is odd, and $g(C)=N/2-1$. The relatively minimal twist has precisely $N$ singular fibres of type $I_0^*$, with discriminant valuation six at each branch point and good reduction elsewhere. At infinity use $u=1/t$ and the local twist parameter $u^N d(1/u)$, of valuation $N-D$. The Euler number is $6N$, so $\chi(\mathcal O)=N/2$ and $h^{1,1}=5N$. Shioda–Tate gives $\operatorname{rank} E_{b_0}(\mathbb C(t))\le5N-(2+4N)=N-2$, also immediate from the Hom description and $g(C)$. [Schütt–Shioda, Table 1, §6.11 and Corollary 6.13](https://arxiv.org/pdf/0907.0298)

Use the quadratic form $q(P)=\deg f_P$ on the free group, taking $q=0$ on torsion. For a nontorsion point, $q(P)=\deg_t(x(P)/b_0)$ since $x_0\colon E_0\to\mathbb P^1$ and $C\to\mathbb P^1$ both have degree two. This is the norm $\langle P,P\rangle$ in Shioda's pairing. Over the degree-two base change, the graph of $f_P$ meets the zero section in degree $\deg f_P$, giving norm $2\deg f_P$ upstairs. In the Néron–Tate convention associated to the divisor $(O)$, $\widehat h=q/2$. Below $B$ denotes the bilinear pairing with $B(P,P)=q(P)$. [Schütt–Shioda, §11.8 and Proposition 11.14](https://arxiv.org/pdf/0907.0298#page=51)

Every branch point of $C\to\mathbb P^1$ maps to $E_0[2]$, so $f_{2R}$ hits $O$ at all $N$ of them. Thus $q(R)\ge\lceil N/4\rceil$ for $R$ nontorsion. Equality at $N/4$ requires those $N$ points to exhaust $f_{2R}^{-1}(O)$ with multiplicity one. For a row point $x(P_i)=m+ia$ on step $b_0$, the actual norm is $q(P_i)=\deg_t((m+ia)/b_0)$. Step degree alone gives the lower bound. If $N=4$ and the bound is attained, the degree-one map identifies $C$ with $E_0$. The shortest vectors are then the Gaussian units, giving only two distinct classes up to sign and hence at most two distinct doubled abscissae.

## When the atom formula is exact

Assume the step $b=b_0$ is squarefree of even degree $N$, $a$ is squarefree of degree $N$ coprime to $b$, and each $P_i=2R_i$ has $q(P_i)=N$. Write $F_i=f_{P_i}$ and let $A_+^{ij}$ and $A_-^{ij}$ count the zeros of $a$ where $F_i=F_j$ and $F_i=-F_j$, respectively. For different $i,j$, pull back the divisor of $x_0(z)-x_0(w)$ on $E_0\times E_0$ to get

$$\operatorname{div}_C((i-j)a/b)=(F_i-F_j)^*(O)+(F_i+F_j)^*(O)-2F_i^*(O)-2F_j^*(O).$$

At a branch point, each $F_i^*(O)$ has multiplicity one and $a/b$ has pole order two on $C$. Both sum and difference therefore hit $O$ there with multiplicity one. Above each simple zero of $a$ exactly one of the two signs contributes, also with multiplicity one. The sign is the same at the two points above the zero. Consequently

$$q(P_i\mp P_j)=N+2 A_{\pm}^{ij},\qquad B(P_i,P_j)=N/2-A_+^{ij},\qquad B(R_i,R_j)=\tfrac14 B(P_i,P_j).$$

At each zero of $a$, two signs relative to $F_0$ give four atoms indexed by $(\varepsilon_-,\varepsilon_+)$. The three same-sign counts sum the degrees on $\varepsilon_-=+$, $\varepsilon_+=+$, and $\varepsilon_-=\varepsilon_+$, respectively. If the steps share zeros, are not squarefree, or the doubled heights exceed $N$, the displayed divisor identity still applies and the simplified degree formula requires new local counts.

## A configuration on actual Jacobians

Let $p_c=t^8+4t^6+ct^4+4t^2+1$ and take $a=p_{-74/9}$ and $b=2p_{-12}$. The diagonal steps are $a+b=3p_{-290/27}$ and $a-b=-p_{-142/9}$. The identity $p_c=t^4((t+t^{-1})^4+c-6)$ shows that the roots are simple when $c\notin\{6,-10\}$. Distinct parameters give disjoint roots because the difference of the monic polynomials is a nonzero multiple of $t^4$ and neither has a root at zero. Each normalized twist thus has $N=D=8$ and $g(C)=3$. Nonzero constant factors are squares over $\mathbb C$.

On $s^2=p_c(t)$ the involutions $t\mapsto1/t$, $t\mapsto-1/t$ (both with $s\mapsto s/t^4$), and $t\mapsto-t$ (with $s$ fixed) give degree-two maps to the following genus-one curves. Their coordinates are $(t+t^{-1},s/t^2)$, $(t-t^{-1},s/t^2)$ and $(t^2,s)$, in that order.

$$E_+: v^2=u^4+c-6,\qquad E_-: v^2=u^4+8u^2+c+10,\qquad E_{\rm ev}: v^2=u^4+4u^3+cu^2+4u+1.$$

Every $E_+$ has $j=1728$. On the $a$-axis twist $E_-$ also has $j=1728$ since its quadratic coefficient is $8$ and constant is $16/9$. On the $b$-axis twist, $u=(1+z)/(1-z)$ gives the quartic $-2+36z^2-18z^4$ after multiplying by $(1-z)^4$, so $E_{\rm ev}$ also has $j=1728$. For an even monic quartic $v^2=u^4+\alpha u^2+\beta$, the change $X=2(v+u^2)+\alpha$, $Y=2uX$ gives $Y^2=X(X^2-2\alpha X+\alpha^2-4\beta)$. After shifting $X$ by $2\alpha/3$, the constant vanishes for $\alpha=0$ or $\alpha^2=36\beta$. This verifies the three isomorphism claims over $\mathbb C$.

Choose origins by translating each quotient map to send the same chosen ramification point to $O$. On each axis let $R$ be the map from $E_+$, and $S$ the map from $E_-$ on $a$ or $E_{\rm ev}$ on $b$, composed with isomorphisms to $E_0$. Precomposition by $t\mapsto1/t$ fixes $R$ and negates $S$ modulo translations, as seen on the pulled-back differentials $(t^2-1)dt/s$ and $(t^2+1)dt/s$ or $2t\,dt/s$. It preserves degree, giving $B(R,S)=B(iR,S)=0$. CM gives $B(R,iR)=0$. Mark $(R_{-1},R_0,R_1)=(R,S,iR)$ on each axis and the map from $E_+$ on each diagonal. All eight marks have $q=2=N/4$, the minimum. The axis Gram is $2I_3$ on the halves and $8I_3$ on the doubles. Each $q(P_i\pm P_j)=16$ agrees with $A_+^{ij}=A_-^{ij}=4$, supplied numerically by four atoms of degree two on the opposite step. The rank cap on every twist is six.

The axis ranks are in fact four. The three displayed quotient differentials span $H^0(C,\Omega^1)$, so their maps induce an isogeny from $J(C)$ to the product of the three elliptic quotients. The third quotient on each axis has $j=-8000/81$, obtained from the even monic quartic formula $16(\alpha^2+12\beta)^3/[\beta(\alpha^2-4\beta)^2]$. On the $a$ axis the substitution used for $E_{\rm ev}$ gives $(\alpha,\beta)=(-2,-1/8)$, and on the $b$ axis $E_-$ has $(8,-2)$. This rational noninteger $j$ precludes CM and hence isogeny to $E_0$.

These atom degrees specify numerical data. The displayed maps have $x(P_{-1})+x(P_1)=0$ by CM while $x(P_0)$ varies, so their abscissae cannot satisfy the required arithmetic progression. The degree data lose the common collision divisors and the coordinate identities joining the four twists. A proof using only the review's minima, rank bounds, CM and numerical atom Grams therefore cannot exclude a grid in the toy model.
