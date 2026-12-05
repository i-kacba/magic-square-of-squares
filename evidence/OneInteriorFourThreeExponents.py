from itertools import combinations, product

# Rows A, B, C, P. Entries are exponents relative to a balanced block.
weights = ((1, 1, 1, 0), (1, 1, -1, -1), (0, 1, -1, 1), (1, 2, 2, 2))
deletions = [(o, tuple(j for j in range(4) if j != o)) for o in range(4)]


def common_vectors():
    for _, triple in deletions:
        for tail in product((-1, 1), repeat=2):
            signs = (1, *tail)
            signed = [tuple(row[j]*s for j, s in zip(triple, signs)) for row in weights]
            yield tuple(max(min(row), -max(row)) for row in signed)


def two_term_vectors(corners):
    for base, exceptional in ((0, 3), (2, 0), (3, 0)):
        for j, k in combinations([i for i in range(4) if i != exceptional], 2):
            triple = {exceptional, j, k}
            lone_corners = corners & triple
            skew = len(lone_corners) == 1 and exceptional not in lone_corners
            signs = tuple(1 if weights[base][i] > 0 else -1 for i in (j, k))
            delta = [abs(row[j]*signs[0] - row[k]*signs[1]) for row in weights]
            delta[base] = -1 if skew else -2
            yield tuple(delta)


def dot(a, b):
    return sum(a_i*b_i for a_i, b_i in zip(a, b))


common = sorted(set(common_vectors()))
print(f"{len(common)} distinct common-divisor exponent vectors")
for c in combinations(range(4), 2):
    local = list(two_term_vectors(set(c)))
    weak = None
    strict = None
    for v in product(range(1, 18), repeat=4):
        if all(dot(x, v) > 0 for x in local):
            gmax = max(dot(x, v) for x in common)
            if gmax <= 0 and weak is None:
                weak = v
            if gmax < 0:
                strict = v
                break
    print(f"corners={c}, local={local}, weak_ray={weak}, strict_ray={strict}")

