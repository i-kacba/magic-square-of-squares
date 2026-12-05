"""Emit routing hints for the normalized 3 by 3 sign bits, checked in Lean."""
from itertools import permutations

reps = ((0, 1, 2, 4), (0, 1, 2, 5), (0, 3, 1, 4), (0, 3, 1, 5), (0, 3, 5, 6))
layouts = ((0, 1, 2, 3), (0, 1, 3, 2), (1, 0, 2, 3), (1, 0, 3, 2))
routes = {}
for n, rep in enumerate(reps):
    for t, primes in enumerate(permutations(range(4))):
        for u, cells in enumerate(layouts):
            def bit(j, i):
                return (rep[cells[j]] >> (3 - primes[i])) & 1

            key = 0
            for j in range(1, 4):
                for i in range(1, 4):
                    key = 2 * key + (bit(j, i) ^ bit(j, 0) ^ bit(0, i) ^ bit(0, 0))
            assert key not in routes or routes[key] // 96 == n
            routes[key] = n * 96 + 4 * t + u
print(",".join(str(routes.get(x, 480)) for x in range(512)))
for p in permutations(range(4)):
    print("![" + ",".join(map(str, p)) + "]")
