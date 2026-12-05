# Fourth-power descent for the single edge cover

Any point on the residual cover with the first recovered square test has
$$
t=1309R^4,\qquad t+51=85S^4,\qquad t+4851=385U^4
$$
for rational $R,S,U$. Thus the remaining noncollision problem has the
additional necessary equations
$$
77R^4+3=5S^4,\qquad 17R^4+63=5U^4,\qquad R^4\ne1.
$$
The collision point has $(R,S,U)=(1,2,2)$. The four original factor
equations and the three square tests still apply on this cover.

## Valuation proof

Write $a,b,c,h$ for the valuations of $t,t+51,t+4851,y$ at a prime $p$.
The cubic gives $2h=a+b+c$. The fixed square-class profile gives the
parities of $a,b,c$. For $A=t^2-247401$ the first recovered square test
has the form
$$
50+\left|\frac{A}{y}\right|\ \text{is a square}.
$$
If $\operatorname{ord}_p(A)<h$, the second term has negative valuation
and determines the valuation of the sum. Hence
$\operatorname{ord}_p(A)-h$ is even.

- If $a<0$, the integral shifts give $a=b=c$ and
  $\operatorname{ord}_p(A)=2a$. Thus $a/2=2a-h$ is even.
  The three twist coefficients are squarefree, so their valuations
  are zero at this prime.
- At a prime outside $\{2,3,5,7,11,17\}$ with $a\ge0$, at most one
  of $a,b,c$ is positive. If one is positive, $A$ is a unit.
  This follows by reducing $A$ at the corresponding root
  $0,-51,-4851$. The first test forces $h$ even, and hence the
  positive valuation is divisible by four.
- At 2, the valuation of $t+99=22q^2$ is odd, while that of
  $t+51=85r_1^2$ is even. Their difference is 48, of valuation 4.
  The smaller of their valuations must be 4, so $b=4$ and then
  $(a,b,c)=(0,4,4)$.
- At 3, 5 and 7 with $a\ge0$, the known parities and the valuations
  of $51,4851,4800$ force the triples $(0,0,0)$, $(0,1,1)$ and
  $(1,0,1)$, respectively.
- At 11 the odd pair is $(a,c)$ and at 17 it is $(a,b)$.
  One valuation in the pair is exactly 1, and the third cubic factor
  is a unit. Here $\operatorname{ord}_p(A)=1$. If $h>1$, the test
  forces $h$ odd. This also holds if $h=1$. The other member of the
  pair is consequently $1\bmod4$.

In every case each cubic valuation agrees with its twist coefficient
modulo four. The rational square roots from the previous descent
therefore have even valuations everywhere. In lowest terms the
absolute values of their numerators and their denominators are
squares, which supplies the rational fourth roots.

## Exact scope

[EdgeSingleCoverQuartic.lean](../lean/MagicSquareResearch/EdgeSingleCoverQuartic.lean) checks the
case split at every prime and [EdgeSingleCover.lean](../lean/MagicSquareResearch/EdgeSingleCover.lean)
constructs the fourth roots. The latter proves `edge_coupled_quartics`
for every `SixSquares` point of the open edge interval, and identifies
$R^4=1$ with $v^2=576$. The remaining question is whether the coupled
quartics with $R^4\ne1$ have a rational point that lies on the exact
single cover and passes the three recovered tests.

[Valuation audit](../evidence/logs/EdgeSingleCoverQuartic.lean.log) ·
[Fourth-power audit](../evidence/logs/EdgeSingleCover.lean.log)
