# Weighted progression on the two edges and a corner

The directions are ordered as the two corners followed by the two edges.
`edgeEdgeProgressionExponents` selects either corner and both edges. It
assigns magnitude two to any one of these three positions, magnitude one
to the other two, and zero to the unselected corner. The three signs
are independent.

- For a doubled corner, the rational half angles give the product and
  quotient circle points. The real part of the signed square relation
  either makes the edge magnitudes equal or gives three rational squares
  in an arithmetic progression with nonzero square difference.
  `MagicSquareNoncongruentAxis.no_square_progression` closes the latter case.
- For a doubled edge, the positive sign gives a nonzero ordinate on
  $Y^2=X(X-1)(X+7)$. `MagicSquareEdgeSeven.zero_ordinate` excludes it.
  For the negative sign, the two distinct unit-circle roots of the chord
  equation are rational squares in $\mathbb Q(i)$. Their product makes
  the squared length of the chord normal a rational square. The circle
  identity then gives two square hypotenuses with the same leg and the
  other legs in ratio three, excluded by `Binary.simultaneous`.

`GlobalQuartet.grid_word_edge_edge_progression` excludes both $1$ and
$-1$ for Gaussian words matching a distinct grid. The normalized word
supplies a rational half angle directly. The matrix consequence is
`MagicSquareCenter.PhaseRelations.edge_edge_progression_not_in_kernel`.
It uses the exact character identity for any vector in the kernel of the
normalized valuation matrix.
