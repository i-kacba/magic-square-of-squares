# The 24/25 edge in the official grid

For a centered grid, let `A=a/e²` and `B=b/e²`. The two
opposite edge pairs have offsets from the normalized center
`±(A+B)` and `±(A-B)`. In the official natural-number grid,
the representative cells are the bottom middle and the middle
right, respectively. Their opposite cells have the negatives
of these offsets by the line equations.

If `A+B=24/25`, put `V=25(A-B)`. The other two edges give
`25±V` after multiplying by `5²`. The four corners give
`2(26±V)` and `2(74±V)` after multiplying by `10²`. The
other edges are positive, so `-25<V<25`. Negating both corner
offsets changes the sign of the fixed sum and of `V`.
The six tests are invariant under `V ↦ -V`. Negating `B`
interchanges the two edge pairs in the positive-square box.

Given the lift conclusion `V²=576`, the absolute values of
both normalized edge offsets are `24/25`. The sum and difference
therefore force `A=0` or `B=0`. One of the corners equals the
center, in contradiction with the required injectivity.

All four declarations below are in
`MagicSquares.Witness.EdgeSieve.EdgeJ01FisherYan`.

| Declaration | Conclusion |
| --- | --- |
| `six_squares_of_centered_edge` | Either fixed pair gives `SmoothEdge.SixSquares` for the other edge, with both strict bounds. |
| `six_squares_of_official_edge` | The same transport for the cells, positivity, square values and lines of the official witness. |
| `centered_edge_excluded` | The centered grid with distinct entries cannot have either fixed edge. |
| `official_edge_excluded` | The official witness cannot have either fixed edge. |

The two exclusion theorems take exactly the uniform lift conclusion
`∀ {v : ℚ}, -25 < v → v < 25 → SmoothEdge.SixSquares v → v² = 576`.
It is the conclusion of `full_edge_from_classical_inputs` with
its classical inputs supplied. The transport proofs use only
`propext`, `Classical.choice` and `Quot.sound`.
[Lean source](../lean/MagicSquareResearch/EdgeJ01GridBridge.lean) ·
[Kernel audit](../evidence/logs/EdgeJ01GridBridge.lean.log) ·
[Classical edge argument](EdgeJ01FisherYan.md)
