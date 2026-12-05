# The coefficient sum at a common odd prime

Let $p$ be prime, $n>0$, and $p^n\mid D^2$ on the integral model
$E_D:y^2=x^3-D^2x$. Use the rational subgroup with integral $p$-adic
coordinates in the chart $[t:-1:w]$, where $t=-x/y$ and $w=-1/y$.
Infinity is $[0:-1:0]$. The chart equation gives $w\equiv t^3\pmod{p^n}$,
so this is the smooth cusp chart modulo $p^n$.

`cusp_chart_add` uses the affine group law. In the exact chord and tangent
formula, both denominators are $1$ modulo $p^n$. The slope and intercept
are integral and the error in $t(P+Q)-(t(P)+t(Q))$ has a factor $-D^2$.
This also covers inverse pairs, whose sum is infinity. The resulting
homomorphism `cuspParameterMod` takes values in $\mathbb Z/p^n\mathbb Z$.

Now let $p$ be odd and $p^n\mid S$. Assume $p\nmid m$ and orient
$y_-,y_+$ to agree with $y_0$ modulo $p$. The curve equation gives
$p\nmid y_0$. The oriented ordinates agree modulo $p^n$ by the physical
secant lemmas. Each of the three residues satisfies $y_0t=-m$ modulo
$p^n$. Applying the additive map to an affine relation and multiplying by
$y_0$ gives $m(a+b+c)=0$ modulo $p^n$. Coprimality of $m$ and $p^n$
gives $p^n\mid a+b+c$.

`physical_cusp_coefficient_sum_dvd` uses the full common-prime modulus
$p^{\min(v_p(S),2v_p(D))}$ for nonzero $D,S$ with $p\mid D$ and $p\mid S$.
The center unit and orientation are inputs. Use on a primitive board
requires its primitivity argument for $p\nmid m$ and a lift of the
relation to the physical affine group. The lift may be annihilated by
an integer prime to $p$, as in `physical_cusp_coefficient_sum_dvd_of_killed`.
The result concerns the odd-prime
divisor of the coefficient sum. The dyadic factor is separate.
