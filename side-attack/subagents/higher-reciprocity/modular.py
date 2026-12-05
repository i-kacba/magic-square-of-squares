"""Kernels over Z/8 and Z/4, using only invertible row and column operations."""

from collections import Counter

import numpy as np


def reduce_matrix(matrix, modulus):
    """Return the nonzero Smith diagonal and the column change matrix V."""
    data = np.unique(matrix.astype(np.uint8, copy=False), axis=0)
    nrows, ncols = data.shape
    change = np.eye(ncols, dtype=np.uint8)
    diagonal = []
    for k in range(min(nrows, ncols)):
        for pivot in (1, 2, 4):
            if pivot >= modulus:
                break
            matches = np.flatnonzero(data[k:, k:] & pivot)
            if matches.size:
                i, j = divmod(int(matches[0]), ncols - k)
                break
        else:
            matches = np.empty(0)
        if not matches.size:
            break
        if i:
            data[[k, k + i]] = data[[k + i, k]]
        if j:
            data[:, [k, k + j]] = data[:, [k + j, k]]
            change[:, [k, k + j]] = change[:, [k + j, k]]
        d = int(data[k, k])
        data[k, k:] *= pow(d // pivot, -1, modulus)
        data[k, k:] &= modulus - 1
        assert data[k, k] == pivot
        lower = data[k + 1:, k] // pivot
        data[k + 1:, k:] -= lower[:, None] * data[k, k:]
        data[k + 1:, k:] &= modulus - 1
        right = data[k, k + 1:] // pivot
        # All other entries of pivot column are already zero.
        change[:, k + 1:] -= change[:, [k]] * right
        change[:, k + 1:] &= modulus - 1
        data[k, k + 1:] = 0
        diagonal.append(pivot)
    return diagonal, change


def kernel(matrix, modulus):
    diag, change = reduce_matrix(matrix, modulus)
    basis = []
    for k in range(matrix.shape[1]):
        d = diag[k] if k < len(diag) else modulus
        if d > 1:
            v = (modulus // d * change[:, k]) & (modulus - 1)
            basis.append((d, v))
    if basis:
        vectors = np.stack([v for _, v in basis], axis=1)
        assert not np.any((matrix @ vectors) & (modulus - 1))
    return dict(sorted(Counter(diag).items())), basis


def report(matrix, names, modulus):
    first = matrix[0]
    different = (matrix[1:] - first) & (modulus - 1)
    diag, identities = kernel(matrix, modulus)
    diff_diag, constant = kernel(different, modulus)

    def named(v):
        return {names[i]: int(x) for i, x in enumerate(v) if x}

    return dict(rows=len(matrix), columns=len(names), modulus=modulus,
                diagonal=diag, difference_diagonal=diff_diag,
                identity_orders=dict(sorted(Counter(order for order, _ in identities).items())),
                identities=[dict(order=order, product=named(v)) for order, v in identities],
                nontrivial_constants=[dict(exponent=value, product=named(v)) for _, v in constant
                                      if (value := int(first @ v) % modulus)])
