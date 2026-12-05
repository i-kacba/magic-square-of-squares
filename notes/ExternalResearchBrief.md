# Nine distinct squares in a 3 × 3 magic square

**Request for an independent mathematician.** We seek a proof or a counterexample for the classical order-three problem. Our priority is a proof of nonexistence. The most useful contribution would be one new lemma that applies as the center varies, or one exact counterexample to a proposed intermediate lemma. A partial advance with a precisely stated missing premise is welcome. [Exact problem](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/MagicSquares.lean)

## The problem in two rational variables

Divide every entry by the central square. After changing signs of the corner offsets, a full solution is equivalent to rational numbers $u,v>0$, $u+v<1$, such that all nine numbers
$$
  1,\quad 1\pm u,\quad 1\pm v,\quad 1\pm(u+v),\quad 1\pm(u-v)
$$
are distinct rational squares. The four absolute offsets $u,v,u+v,|u-v|$ must be positive and pairwise distinct. The corresponding rows are $(1+u,1-u-v,1+v)$, $(1-u+v,1,1+u-v)$ and $(1-v,1+u+v,1-u)$. Each of the eight lines sums to 3. Multiplication by the square of a common denominator of the nine roots gives the integer square. Dividing the integer roots by their common gcd gives its primitive representative. Write $e$ for the positive integer root of its center.

## What already constrains a proof

- **An effective bound with one missing hypothesis.** In a primitive grid the least common multiple of the reduced denominators of *any two distinct* absolute offsets is exactly $e^2$. For each offset $w$, there are coprime integers $0<m<n$ with
$$
  w=\frac{4mn(n-m)(n+m)}{(n^2+m^2)^2}.
$$
  Every odd prime of $mn(n-m)(n+m)$ survives in the reduced numerator. If one specified finite set $S$, independent of the grid, contains all numerator primes for some two offsets in every full solution, the rational $S\cup\{2\}$-unit equation $m/n+(n-m)/n=1$ yields a computable list and center bound. These denominator and parametrization results are checked in Lean. The uniform support hypothesis is open.
- **A control for any proposed local argument.** Given any finite set of tested primes, even at a fixed noncolliding corner slope of 1:11, primitive positive distinct integer grids of arbitrarily large center pass all those local square tests and all eight line sums. One can also prescribe a prime dividing all four reduced offset numerators. These grids need only have square cells over the specified local rings. An argument for uniform support must use more global information.
- **Fixing a parameter helps, but it can move.** At fixed $u$ a full grid gives a rational point on the genus-two curve $y^2=\prod_{\lambda\in\{1-u,1,1+u\}}(\lambda^2-v^2)$. Faltings gives finiteness on each such fiber. Both the set of possible $u$ and an effective bound on $e$ remain open. A reported exhaustive computation reaches center *root* $e\le10^{15}$. [Faltings](https://doi.org/10.1007/BF01388432) · [Search report and scope](https://labs.ofertiber.com/magic-square/research.html?doc=research%2Fcompleted-validation-20261004%2FREADME.md)

## A concrete test case for a new idea

Put $(a,b,c)=(1-u,1,1+u)$. A full lift gives six positive squares $\lambda\pm v$ and hence $z_\lambda^2=\lambda^2-v^2$ for each $\lambda=a,b,c$. The three cubics $y^2=x(x-\lambda^2)(x-\mu^2)$ must have points at the **same** $x=v^2$. At $u=5544/7225$, the levels are $(41/85)^2,1,(113/85)^2$. All three cubics have positive rank at this corner. Separate rank tests therefore let it through.

The even sextic above also gives the elliptic curve
$$
 E_u:\qquad Y^2=(X-b^2c^2)(X-a^2c^2)(X-a^2b^2),
 \qquad X=(abc/v)^2.
$$
Here $X-b^2c^2=(bc z_a/v)^2$, and the other two differences are squares by permutation. All three are nonzero. Moreover, after choosing $z_\lambda>0$, the individual lift on each level is recovered exactly by requiring $2(\lambda+z_\lambda)$ to be square. Indeed, if the latter square has root $t>0$, the two cell roots are $(\lambda\pm v+z_\lambda)/t$.

For the same $u=5544/7225$, PARI/GP gives rank bounds $[0,0]$ and torsion $(\mathbb Z/2)^2$ on $E_u$. Lean checks the implication from a full grid to a point with nonzero ordinate on the exact minimal model below. The rank and torsion input comes from PARI/GP. Together they exclude this corner for every rational $v\ne0$. To reproduce it, take the three integral levels $1681,7225,12769$ in the displayed cubic. This rescales $X,Y$ by $7225^4,7225^6$. A direct GP check on the minimal model uses

```gp
E = ellinit([0,0,0,-1083933354153486604685663977,-13668316415841237939463772212052059256904]);
[ellrank(E), elltors(E)]
```

## What the two corners actually share

Assume $1\pm u$ and $1\pm v$ are already positive rational squares. Write the four edge entries in the order $A=1-u-v$, $B=1-u+v$, $C=1+u-v$, $D=1+u+v$. The square tests on the two outer pair-products for corner $u$ give $AB,CD$ square. At corner $v$ they give $AC,BD$ square. Together these are equivalent to $A,B,C,D$ having a single square class $d$. Indeed, $B/A=(AB)/A^2$, $C/A=(AC)/A^2$ and $D/A=(BD)/(AB)$ are all squares. Conversely a common class makes all four products squares. Taking $d$ positive and squarefree, $A+D=2$ also shows that $2/d$ is a sum of two rational squares. Every odd prime of $d$ is therefore $1$ modulo $4$. A full lift requires $d=1$.

## Questions, in order of priority

1. **Can one use both corners at once?** A full grid supplies the point above on $E_u$ with parameter $v$, and on $E_v$ with parameter $u$. Is there an explicit descent, reciprocity condition or relation between these two points that rules out a moving family of corners? State a falsifiable implication, give the map or invariant, and identify where it uses $d=1$. The example $u=5544/7225$ can test the first step. An explicit rational example that passes a proposed weaker test would help identify the next necessary premise.
2. **Can the denominator identity produce a strict descent?** Starting from a hypothetical primitive grid, can all nine square conditions force two offsets to have uniformly controlled numerator support, or produce another positive distinct full grid with smaller center root? In the first case, specify a set of primes or an effective way to compute a finite list independent of the input. In the second, specify the transformation and the quantity that strictly decreases. The finite-place examples above test a proposed argument.
3. **Is there a different global obstruction worth testing first?** One possibility is a Brauer class on the surface of square roots of the nine entries. Can you exhibit one candidate class, determine where it is unramified and how its evaluation could exclude a rational point away from repeated entries? In particular, account for rational points with repeated entries, such as the all-ones grid, when invoking local constancy of evaluations. A different approach is welcome if you can state its first checkable consequence. [Auel–Singer, the magic-square surface](https://arxiv.org/abs/2609.09351) · [Bruin–Thomas–Várilly-Alvarado, the surface of magic squares](https://arxiv.org/abs/1912.08908)

Please choose the question where you can go furthest. Return an explicit statement with quantifiers, a proof or exact counterexample, and the weakest unresolved step. For a computation, include the curve or equations, a reproducible command and its scope. Our internal work already covers a formal descent for Cremona 195a5 and local sieving of up to 6912 covers for the fixed **edge** offset $24/25$. A contribution outside those two cases would be particularly valuable.

