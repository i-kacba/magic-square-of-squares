
"""Exact projective sieve for common right rotations of two root matrices."""

from itertools import product

SEEDS = {
    "Elliptic": (
        (2319826, 5079619, 1131359),
        (3879709, 2579761, 3279754),
        (3468481, 79994, 4519661),
    ),
    "RankThree": (
        (584595, 885082, 263151),
        (361174, 629055, 817443),
        (849807, 123651, 675950),
    ),
}
PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43)
INDICES = range(3)


def signed_seed(seed, mask):
    return tuple(
        tuple(-a if i and j and mask & (1 << (2 * (i - 1) + j - 1)) else a
              for j, a in enumerate(row))
        for i, row in enumerate(seed)
    )


def quaternion_matrix(w, x, y, z):
    return (
        (w*w + x*x - y*y - z*z, 2*(x*y - w*z), 2*(x*z + w*y)),
        (2*(x*y + w*z), w*w - x*x + y*y - z*z, 2*(y*z - w*x)),
        (2*(x*z - w*y), 2*(y*z + w*x), w*w - x*x - y*y + z*z),
    )


def squares(seed, matrix, modulus):
    result = []
    for a, b, c in seed:
        row = tuple(a*matrix[0][j] + b*matrix[1][j] + c*matrix[2][j] for j in INDICES)
        result.append(tuple((v % modulus)**2 if modulus else v*v for v in row))
    return result


def line_sums(grid):
    a, b, c = grid
    return (sum(a), sum(b), sum(c), *(sum(column) for column in zip(*grid)),
            a[0] + b[1] + c[2], a[2] + b[1] + c[0])


def projective_points(p):
    for pivot in range(4):
        for tail in product(range(p), repeat=3-pivot):
            yield (0,)*pivot + (1,) + tail


def sieve():
    seeds = {}
    for name, seed in SEEDS.items():
        identity = squares(seed, quaternion_matrix(1, 0, 0, 0), 0)
        lines = line_sums(identity)
        assert len({v for row in identity for v in row}) == 9
        assert min(v for row in identity for v in row) > 0
        assert lines[:7] == (lines[0],)*7 and lines[-1] != lines[0]
        print(f"{name} identity lines={lines}", flush=True)
        for mask in range(16):
            seeds[name, mask] = (signed_seed(seed, mask), lines[0])
    for p in PRIMES:
        tested = tuple(seeds)
        hits = dict.fromkeys(tested, 0)
        isotropic = hits.copy()
        for q in projective_points(p):
            t = quaternion_matrix(*q)
            norm = sum(v*v for v in q) % p
            for key, (seed, magic) in seeds.items():
                target = magic * norm*norm % p
                lines = line_sums(squares(seed, t, p))
                if all(value % p == target for value in lines[3:]):
                    hits[key] += 1
                    isotropic[key] += norm == 0
        expected = p**3 + p*p + p + 1
        print(f"p={p} projective_classes={expected} " +
              " ".join(f"{name}/{mask}:{hits[name,mask]}/{isotropic[name,mask]}"
                       for name, mask in tested), flush=True)
        seeds = {key: value for key, value in seeds.items() if hits[key]}
        if not seeds:
            break
    print(f"survivors={tuple(seeds)}", flush=True)


if __name__ == "__main__":
    sieve()
