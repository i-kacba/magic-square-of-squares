# Two cubic forms in the mixed squarefree case

Let a primitive magic grid of distinct positive squares have center $e^2$, with $e$ squarefree, and suppose its Gaussian valuation matrix has rank three. The two doubled positions of its $(1,1,2,2)$ relation are a corner and an edge. Choose signs and exchange corners so the doubled offsets are $a$ and $a+b$. The two row types with a balanced position give the prime products $B_0,B_1$. The two full row types give $B_2,B_3$. Each product exceeds one and the four are pairwise coprime. Put $k=B_2B_3$. [Physical placements](../lean/MagicSquareResearch/SquarefreeDoublePair.lean) · [Groups and offset gcds](../lean/MagicSquareResearch/CenterOffsetDenominatorProfile.lean)

The two projection equations give one rational circle point $(r,t)$ with $rt\ne0$. Write $r=n/d$ in lowest terms with $d>0$. Define
\[
 K=8n^3+12n^2d-8nd^2-13d^3,\qquad
 L=16n^3+12n^2d-16nd^2-13d^3 .
\]
Then $\gcd(k,d)=1$, $k^4\mid KL$, and $0<KL\le255d^6$. Let $g=\gcd(e,|a|)$ and $h=\gcd(e,|a+b|)$ for the chosen doubled offsets. The actual denominator is $d=(gh)^2$ and $e=kgh$. Consequently $k<4(gh)^3$ and $e<4(gh)^4$. [Exact denominator](../lean/MagicSquareResearch/MixedSlopeDen.lean) · [All four placements](../lean/MagicSquareResearch/MixedSlopeDenBounds.lean) [Divisibility](../lean/MagicSquareResearch/MixedPairResultant.lean) · [Real bound](../lean/MagicSquareResearch/MixedPairResultantHeight.lean) · [Physical theorem](../lean/MagicSquareResearch/MixedPairResultantPhysical.lean)

## Elimination

With $M=e^2$, clearing the two projection equations gives
\[
\begin{aligned}
 A a^2+B ab+C b^2 &=0,\\
 d\bigl(2(d+n)a^2+2(d+n)ab+d b^2\bigr)&=(d^2-n^2)M^2 ,
\end{aligned}
\]
where $A=d^3-8n^2(d+n)$, $B=-4d^3-4n^2d-8n^3$, and $C=4d^3-8n^2d$. The homogeneous quadratic resultant is $d^2 KL$. An integral polynomial identity gives $M^2\mid(db)^3 KL$.

If an odd prime of $k$ divided $d$, reducing the first equation would give $-8n^3a(a+b)=0$ modulo that prime. Coprimality of $n,d$ and the definition of a full row exclude each factor. Since $k$ is coprime to $db$, its fourth power divides $KL$.

For $-1\le r\le1$, the normalized negatives $-K/d^3$ and $-L/d^3$ equal $1+(12+8r)(1-r^2)$ and $1+(12+16r)(1-r^2)$. Quadratic estimates put them in $(0,15]$ and $(0,17]$, respectively. Scaling back by $d^6$ gives the bound. [Kernel audit](../evidence/logs/MixedPairResultantHeight.log)
