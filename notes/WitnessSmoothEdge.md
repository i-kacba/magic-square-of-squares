# Square-class descent for the fixed edge 24/25

Let `V = 25v` for the second edge. The six remaining values are squares
precisely when `25±V`, `2(26±V)`, and `2(74±V)` are squares. Work in
`|V|<25`, with the signed corners `(24±V)/50`. The six square tests
already fail at `V=0`. The points `V=±24` pass and repeat the center
value at a corner.

## Pair products and their recovery

Multiplying opposite signs and removing the square factor 4 where
needed gives positive roots `a,b,c` with

```text
a² = 625-V²,   b² = 676-V²,   c² = 5476-V².
```

If `p,q>0` and `w>=0` with `w²=pq`, both `p` and `q` are squares
if and only if `p+q+2w` is a square. A nonzero root `r` of that sum
gives the roots `(p+w)/r` and `(q+w)/r`. Consequently the individual
lift checks after pairing are exactly

```text
50+2a,   26+b,   74+c.
```

The paired data give `(X,Y)=(a²,abc)` on `E: Y²=X(X+51)(X+4851)`.
A half of this point has coordinates

```text
T=(a+b)(a+c),   y=(a+b)(a+c)(b+c).
```

Indeed `y²=T(T+51)(T+4851)` and `T²-247401=2ya`. The split quartic
`F(T)=(5049-T)(T+2499)(T+99)(T-49)` then satisfies

```text
F(T) = 2500 T(T+51)(T+4851) - (T²-247401)² = (2yV)².
```

For `V≠0`, this half satisfies `49<T<5049`. Conversely, at a point on
the cubic with `y≠0` and `F(T)=(2yV)²`, the paired roots are the absolute
values of the following three expressions.

```text
(T²-247401)/(2y),   ((T+51)²+244800)/(2y),
((T+4851)²-23284800)/(2y).
```

Within `|V|<25` the three individual lift checks above are then necessary
and sufficient for all six squares. Testing distinctness also remains
necessary for a magic-square witness.

## Finite square-class covers

Write `T=m/n` in lowest terms with `n>0`. In the required interval the
four integers `5049n-m`, `m+2499n`, `m+99n`, and `m-49n` are positive
and have square product. Write each as `d_i k_i²` with positive
squarefree `d_i`. If a prime marks one `d_i`, it must mark an even number
of the four, and all marked branches must coincide modulo that prime.
The reason is that a common prime divisor of two distinct factors
cannot divide `n` and must divide the difference of the corresponding
branch roots. The prime list is `2,3,5,7,11,13,17,37`.

The allowed counts of marked subsets are `8,4,3,2,2,3,2,3`, respectively.
Their product gives at most **6912** square-class tuples. For each tuple
the four factor equations can be written as two quadrics by eliminating
`m,n`.

```text
5000(d₁k₁²-d₃k₃²) = 2548(d₀k₀²+d₃k₃²)
5000(d₂k₂²-d₃k₃²) =  148(d₀k₀²+d₃k₃²)
```

Here the indices 0 through 3 follow the four factors in their displayed
order. Recover `n=(d₀k₀²+d₃k₃²)/5000`, `m=d₃k₃²+49n`, and `T=m/n`.
Keep the interval, cubic, and three individual lift tests above. This
reduces the fixed edge to finitely many explicit covers. Their full sets
of rational points remain unresolved.

## Exact orbit experiment

At `V=24`, `P=(49,4900)=2(1309,104720)` on `E`. The script evaluates
`nP` for `1<=n<=8`, checks the three paired squares, and tries
`V²=625-X(nP)`. Negative multiples have the same abscissa. The first
point gives only the colliding `V=±24`. The second gives `V=0`, which
fails the six-square test. For `n=3,5,8`, `625-X(nP)` is negative. For
`n=4,6,7` it is positive and nonsquare. The whole eight-point scope is
checked in Lean. No rank computation enters the reduction or this run.

[Cover and orbit proof](../lean/MagicSquareResearch/WitnessSmoothEdge.lean) · [Square-class proof](../lean/MagicSquareResearch/WitnessSmoothEdgeDescent.lean) · [Script](../evidence/witness/smooth_edge.py) · [Run output](../evidence/witness/smooth_edge.log) · [Cover audit](../evidence/witness/smooth_edge_lean.log) · [Descent audit](../evidence/witness/smooth_edge_descent_lean.log)
