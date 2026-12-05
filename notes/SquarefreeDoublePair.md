# Squarefree rank-three profile with weights 1, 1, 2, 2

`SquarefreeDoublePair.residual_mixed_layout` applies to the actual Gaussian
column words of a primitive, distinct grid of positive squares. For a
squarefree center root and valuation rank at most three it gives rank three,
the signed kernel generator up to scale, all four projective row types and
the positive-sign mixed pair witness. The normalization is the one exported by
`SquarefreeResidualProfiles`.

In sorted weight order the row types, up to a row sign and the column signs,
are

```text
(1, 1, -1,  0)
(1, 1,  0, -1)
(1,-1,  1, -1)
(1,-1, -1,  1)
```

If a type is absent, aggregation gives a three-block physical fit. The
kernel-checked orbit table covers the four omitted types and the six choices
of the corner pair. The existing binary exclusions, including the cubic
descent for class 17, eliminate every fit.

Each doubled column has an odd center prime whose square divides its offset
and which divides none of the other offsets. For a mixed pair, the prime
belonging to the doubled corner rules out the negative product sign. Write
the real coordinate of the high product as `r = n/d` in lowest terms.
The high-pair circle forces `p | d` and hence `p ∤ n`. The negative-sign
slope then reduces to `0 = 8 n³ b` modulo `p`, with `b` the other signed
corner offset.

Both unmixed placements are excluded using
`HeavyCornerEleven.no_corner_pair` and
`HeavyEdgeIsogeny.original_x_eq_zero`. For the remaining placements,
`MixedLayoutTest` chooses the normalized coordinates below. Here
`a` and `b` have been divided by the center square.

| Doubled directions | Normalized coordinates `(A, B)` |
| --- | --- |
| `a, a+b` | `(a, b)` |
| `a, a-b` | `(a, -b)` |
| `b, a+b` | `(b, a)` |
| `b, a-b` | `(b, -a)` |

The witness is `P : PairData A (A+B) B (A-B)` with
`P.s = 2*P.r^2 - 1`. Its high and low projection equations hold for the
same `P`. It also satisfies the quartic square condition
`IsSquare (4*P.r^4 - 12*P.r^3 - 15*P.r^2 + 12*P.r + 12)`.
The positive mixed cases remain open in this module.
