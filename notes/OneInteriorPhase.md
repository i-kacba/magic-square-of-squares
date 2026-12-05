# One strict index at depth two

Let `p` be the distinguished prime and `s` its strict column. The depth
at `p` is two and its index in column `s` is one or three. Every other
prime uses only its two endpoints and its midpoint. Physical
extremality puts the other entries of the distinguished row at the
endpoints, so its normalized magnitudes are `1/2,1,1,1`.

## Rank and physical phase relations

The full matrix has rank at least three. At rank three, the binary part
has rank two with the distinguished row outside its span, or rank three
with the distinguished row in its span. Choose three independent rows
and clear the denominator by two only on the distinguished row. The
absolute cofactor bound is eight and the strict column has an even
cofactor. When the binary part already has rank three, its ternary
cofactors have absolute value at most four. The exceptional row belongs
to the binary span, so these cofactors still annihilate the original
four words. The binary columns are active and separated up to sign
because any violation extends to the full span.

For physical words an integer normal of the actual matrix gives the
phase product equal to one by `character_one_of_mem_ker`. Conversely a
phase product with fourth power one gives an integer normal by
`physical_relation_mem_ker`. The chosen coefficient order labels the
actual columns. The proof uses whichever corner or edge is omitted in
the original layout.

## Census and physical exclusions

The census signs the distinguished row coordinatewise and uses
`(1,2,2,2)` after doubling. This is a calculation on the matrix.
For binary rank two, add each independent pair of binary projective
rows to the distinguished one and check whether the resulting span
has four active, separated columns. For binary rank three, the
distinguished nonzero row is in that span and can be extended to a
basis with two binary rows. For each such candidate, the binary rows
in its normal hyperplane must span rank three.

The initial lists consist of 28 and 4 pairs of absolute profile and
distinguished magnitude respectively. The signed representatives in
the log retain the strict position. For the zero strict coefficient the
log prints only the three other signed coefficients. Sorting their last three
coordinates only labels the other coefficients. The four original
board positions are retained for physical arguments.

An oriented retained triple gives a primitive common divisor of the
actual words, allowing conjugation. Each generator contributes its
actual depth, and the distinguished prime contributes one extra
power because the three retained entries are strictly positive in
that orientation. The norm is consequently `e * p`, whereas the
physical layout gives an upper bound smaller than `sqrt(3) * e`.
Lean verifies the retained-triple test for the seven exceptional-row
oriented profiles `0122`, `1112`, `1123`, `1235`, `1245`, `1445`, and
`2335`, with their signed forms given in the census log. These
exclusions apply at either binary rank and for every labeling of the
actual board columns. The `0112` profile is excluded by the existing
physical progression lemmas.

The census leaves 20 profiles at binary rank two after the
progression and retained-triple filters. The census is a finite
calculation on candidate matrices, and it supplies no physical
board. For binary rank three, `rank_three_binary_part_remaining`
verifies that the only remaining normal is proportional to the signed
`(4,-3,-1,2)` profile oriented by the exceptional row, with its first
coefficient attached to the strict column. The full rank-three kernel
has dimension one. In these coefficient positions its three binary
projective rows are represented by `(1,1,1,0)`, `(1,1,-1,-1)`,
and `(0,1,-1,1)`. The second row retains mixed signs under any single
deletion in the exceptional-row orientation, so the retained-triple
test leaves this profile open.

