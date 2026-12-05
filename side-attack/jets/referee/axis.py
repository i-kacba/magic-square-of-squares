"""Exact maximal vanishing order on the X axis curve itself."""
from sage.all import GF, QQ, ZZ, matrix, vector

from jets import Taylor, monomial_basis

_, basis = monomial_basis(True, 2)
taylor = Taylor(QQ, 33)  # Restriction has line-bundle degree 32.
term = [k for k, (_, j) in enumerate(taylor.term) if j == 0]
root_series = taylor.coordinates(True, slope=(1, 0))
restriction = matrix(QQ, list(taylor.rows(root_series, basis, term)))
pivots = restriction.echelon_form(algorithm="multimodular").pivots()
print("X D=2, axis restriction dimension", len(pivots), "orders", pivots)

# An even-even global section witnessing that the axis is still visible at t=28.
taylor = Taylor(QQ, 29)
terms = [k for k, (i, j) in enumerate(taylor.term)
         if (i%2 == j%2 == 0 and i+j < 28) or (i, j) == (28, 0)]
grid = matrix(ZZ, list(taylor.rows(taylor.coordinates(True), basis, terms))).T
reduced = grid.change_ring(GF(1009))
rows = list(reduced.T.pivots())
assert rows[-1] == len(terms)-1
cols = reduced.matrix_from_rows(rows).pivots()
column = vector(ZZ, [0]*(len(rows)-1) + [1])
coeff = grid.matrix_from_rows_and_columns(rows, cols).solve_right(column)
assert grid.matrix_from_columns(cols)*coeff == vector(QQ, [0]*(len(terms)-1) + [1])
print("Exact t=28 witness on the axis, normal monomial indices and coefficients:")
print([(basis[k], c) for k, c in zip(cols, coeff) if c])
