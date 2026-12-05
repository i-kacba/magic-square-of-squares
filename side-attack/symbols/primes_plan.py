import random, sys
def is_prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0: return False
        d += 2
    return True
rng = random.Random(2026)
small = [p for p in range(5, 400) if is_prime(p)]
mid = rng.sample([p for p in range(400, 6000) if is_prime(p)], 150)
big = rng.sample([p for p in range(6000, 30000) if is_prime(p) and p % 8 == 1], 30) + \
      rng.sample([p for p in range(6000, 30000) if is_prime(p) and p % 8 != 1], 30)
huge = rng.sample([p for p in range(30000, 70000) if is_prime(p) and p % 8 == 1], 12)
allp = small + mid + big + huge
nchunks = int(sys.argv[1])
# balance by estimated cost ~ p
chunks = [[] for _ in range(nchunks)]
load = [0] * nchunks
for p in sorted(allp, reverse=True):
    k = load.index(min(load))
    chunks[k].append(p)
    load[k] += p + 300
for c in chunks:
    print(" ".join(map(str, sorted(c))))
