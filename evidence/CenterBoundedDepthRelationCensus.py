"""Enumerate projective kernels of squarefree rank-three row matrices."""

from itertools import combinations, product
from math import gcd


def primitive(vector):
    divisor = gcd(*vector)
    if divisor == 0:
        return tuple(vector)
    first = next(value for value in vector if value)
    if first < 0:
        divisor = -divisor
    return tuple(value // divisor for value in vector)


def determinant(rows):
    (a, b, c), (d, e, f), (g, h, i) = rows
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


def cofactor_vector(rows):
    return tuple(
        (-1) ** (3 + omitted)
        * determinant(tuple(row[:omitted] + row[omitted + 1:] for row in rows))
        for omitted in range(4)
    )


def main():
    rows = sorted(
        {primitive(row) for row in product((-1, 0, 1), repeat=4) if row.count(0) <= 1}
    )
    assert len(rows) == 24
    all_relations = {}
    separated_relations = {}
    nonzero_separated_relations = {}
    rank_three_count = 0
    separated_count = 0
    nonzero_separated_count = 0
    for basis in combinations(rows, 3):
        cofactors = cofactor_vector(basis)
        if not any(cofactors):
            continue
        rank_three_count += 1
        relation = primitive(cofactors)
        assert all(sum(a * b for a, b in zip(row, relation)) == 0 for row in basis)
        assert max(map(abs, relation)) <= 4
        all_relations.setdefault(relation, basis)
        columns = [primitive(column) for column in zip(*basis)]
        if len(set(columns)) == 4:
            separated_count += 1
            separated_relations.setdefault(relation, basis)
            if all(any(column) for column in columns):
                nonzero_separated_count += 1
                nonzero_separated_relations.setdefault(relation, basis)

    print("projective rows", len(rows))
    print("independent triples", rank_three_count)
    print("independent triples with separated columns", separated_count)
    print("independent triples with nonzero separated columns", nonzero_separated_count)
    for label, results in (
        ("all", all_relations),
        ("separated", separated_relations),
        ("nonzero_separated", nonzero_separated_relations),
    ):
        profiles = {tuple(sorted(map(abs, relation))) for relation in results}
        print(label, "projective relations", len(results), "profiles", sorted(profiles))
        for relation, basis in sorted(results.items()):
            print(label, relation, "basis", basis)


if __name__ == "__main__":
    main()
