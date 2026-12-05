# A parameter must pass both quadratic twists

Write the two rational parameters as `x,y` and let `f(t)=(t+1)/(t−1)`. The nonzero-offset conditions exclude `0,1,−1` for both parameters. Put `C(p,t)` for the two requirements that `1+(pt)²` and `1+(p/t)²` be rational squares. Multiplying by the squares `(y−1)²,(y+1)²` shows that the first two corner tests are exactly `C(x,f(y))`. The other two give `C(y,f(x))`. Taking a reciprocal in the second test proves `C(p,t) ↔ C(t,p)`.

For each `p=x,f(x),y,f(y)`, the four corner squares therefore force split abscissae on both curves
```text
E⁺: W² = X(X+1)(X+p⁴)
E⁻: W² = X(X−1)(X−p⁴).
```
A split abscissa here means that all three displayed factors are positive rational squares. The two abscissae may differ. The implication uses the nonzero offsets and four corner tests. The square test for the center is available separately. [Twist transfer](../lean/MagicSquareResearch/TwistPair.lean) · [Kernel audit](../evidence/logs/TwistPair.log)

## Transfer

From `C(p,t)`, the abscissa `X=(pt)²` works on the positive curve because `X+p⁴=X(1+(p/t)²)`. For the negative curve at parameter `f(p)`, put

```text
L = p(t−1/t),     J = p(t+1/t),     K = p²+1,     b = 2p,     N = (p−1)².
X = (L²+K²)(L²+b²)/(LN)².
```

The identities `L²+K²=(1+(pt)²)(1+(p/t)²)` and `L²+b²=J²` make this abscissa a square. Subtracting the two roots gives the squares of `(L²+Kb)/(LN)` and `(L²−Kb)/(LN)`. Neither numerator can vanish. If `2p(p²+1)=z²` with `p≠0`, then `p>0`. For `p≠1`, put `c=z/(2p)`; then `c²=(p²+1)/(2p)>1` and `c⁴−1=((p²−1)/(2p))²`, contrary to Fermat's fourth-power difference theorem. The same argument with `−p` handles the opposite sign. Applying the transfer at `f(p)` and using `f(f(p))=p` gives the negative curve at `p`. [Fermat descent](../lean/MagicSquareResearch/NoncongruentAxisFermat.lean)

## Excluded fibers and control

The negative curves at `p=5` and `p=4/3` are already covered by two kernel descents. The first is `W²=X(X−1)(X−625)`. In the second, scaling the abscissa by 81 gives the roots 0, 81 and 256. The involution also excludes `p=3/2` and `p=7`. These exclusions apply in either rational-parameter position and at every height. [195a5 descent](../lean/MagicSquareResearch/Descent195Halving.lean) · [Second descent](../lean/MagicSquareResearch/Secant35.lean) · [Fiber applications](../lean/MagicSquareResearch/TwistPairFibers.lean)

The two twists alone can pass. At `p=8/3`, the positive and negative integral models with constants 81 and 4096 have the rational points
```text
(−3456, 86400)
(34733031424/8450649, 375413317959680/24566036643).
```
The doubled abscissae, normalized by 81, pass both split tests. Nevertheless the original five square forms have no lift at this parameter: after writing the second parameter as a reduced fraction, the square tests force both numerator and denominator to vanish modulo 7. The finite residue argument covers every rational denominator. [Numerical discovery](../evidence/logs/TwistPairCandidate.log) · [Exact control and exclusions](../lean/MagicSquareResearch/TwistPairFibers.lean) · [Audit](../evidence/logs/TwistPairFibers.log)
