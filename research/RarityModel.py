"""Exact finite-population model at a square center and rigorous model-tail bounds.

The worked input is the published complete offset set at e=65. The numerical
tail uses primes only. Neither calculation enumerates candidate boards.
"""
from collections import Counter
from decimal import Decimal, ROUND_CEILING, localcontext
from fractions import Fraction
from itertools import combinations
from math import comb, gcd, isqrt, prod


def residue_count(limit, residue, modulus):
    first = residue % modulus or modulus
    return max(0, 1 + (limit - first) // modulus)


def geometry(limit, modulus, primes):
    """Count primitive (x,y) per residue pair by summing arithmetic progressions."""
    counts = Counter()
    for size in range(len(primes) + 1):
        for subset in combinations(primes, size):
            scale = prod(subset) ** 2
            bound = limit // scale
            for r in range(modulus):
                first = r or modulus
                rows = residue_count((bound - 1) // 2, r, modulus)
                if not rows:
                    continue
                for s in range(modulus):
                    # On the next row x+modulus, the y interval loses two periods.
                    initial = (bound - first - s) // modulus - (first - s) // modulus
                    total = rows * (initial - rows + 1)
                    if s == 2*r % modulus:
                        total -= residue_count(bound // 3, r, modulus)
                    counts[scale*r % modulus, scale*s % modulus] += (-1)**size * total
    return counts


def slot_classes(e, modulus, full_offsets):
    """Counts of empty, single and double hits. Full offsets are in units of 24."""
    m = e*e
    limit = (m - 1) // 24
    period = 24 * modulus
    end = isqrt(2*m - 1)
    cells = Counter()
    for root in range(1, period+1):
        if gcd(root, 6) != 1:
            continue
        residue = (root*root - m) // 24 % modulus
        cells[-residue % modulus] += residue_count(e-1, root, period)
        cells[residue] += residue_count(end, root, period) - residue_count(e, root, period)
    full = Counter(d % modulus for d in full_offsets)
    classes = {}
    for r in range(modulus):
        slots = residue_count(limit, r, modulus)
        classes[r] = (slots - cells[r] + full[r], cells[r] - 2*full[r], full[r])
        assert min(classes[r]) >= 0
    return classes


def score_law(population, draws):
    """Distribution of the number of square cells in draws unordered slots."""
    empty, single, double = population
    weights = Counter()
    for two in range(min(double, draws)+1):
        for one in range(min(single, draws-two)+1):
            zero = draws-one-two
            if zero <= empty:
                weights[one+2*two] += comb(double,two)*comb(single,one)*comb(empty,zero)
    denominator = comb(sum(population),draws)
    assert sum(weights.values()) == denominator
    return {j: Fraction(n,denominator) for j,n in weights.items()}


def model_scores(geometry_counts, classes):
    """Expected counts, including the square center, in canonical geometries."""
    q = len(classes)
    counts = Counter()
    for (r,s), number in geometry_counts.items():
        assert number >= 0
        if not number:
            continue
        score = {1: Fraction(1)}
        for residue, draws in Counter((r,s,(r+s)%q,(s-r)%q)).items():
            updated = Counter()
            for extra, probability in score_law(classes[residue],draws).items():
                for j, weight in score.items():
                    updated[j+extra] += probability*weight
            score = updated
        for j, weight in score.items():
            counts[j] += number*weight
    assert sum(counts.values()) == sum(geometry_counts.values())
    return counts


def upper_scientific(value):
    with localcontext() as ctx:
        ctx.prec = 4
        ctx.rounding = ROUND_CEILING
        return format(Decimal(value.numerator)/Decimal(value.denominator), '.3E')


def root_power_of_two(n, degree):
    assert degree >= 1 and degree & (degree-1) == 0
    while degree > 1:
        n = isqrt(n)
        degree //= 2
    return n


def unsigned_buckets_19(factors):
    """Gaussian generators (a,b,exponent); convolve on the order-five quotient."""
    def mul(z, w):
        a,b = z
        c,d = w
        return ((a*c-b*d)%19,(a*d+b*c)%19)

    identity = (1,0)
    counts = {identity: 1}
    for a,b,exponent in factors:
        inv_norm = pow(a*a+b*b,-1,19)
        ratio = ((a*a-b*b)*inv_norm%19,2*a*b*inv_norm%19)
        square = mul(ratio,ratio)
        g = mul(square,square)
        power = identity
        updated = Counter()
        for residue in range(5):
            n = (exponent-residue)//5 - (-exponent-1-residue)//5
            for z, count in counts.items():
                updated[mul(z,power)] += n*count
            power = mul(power,g)
        assert power == identity
        counts = updated
    counts[identity] -= 1
    buckets = Counter()
    for (real,_), count in counts.items():
        square_offset = (1-real)*10%19
        label = {0:0,9:3,16:4}[square_offset]
        buckets[label] += count
    assert all(n%2 == 0 for n in buckets.values())
    return {j:buckets[j]//2 for j in (0,3,4)}


def euler_majorant(sigma):
    # The cutoff is a multiple of the wheel modulus 420.
    limit = 42_000
    prime = bytearray([1])*(limit+1)
    for p in range(2, isqrt(limit)+1):
        if prime[p]:
            prime[p*p::p] = bytes((limit-p*p)//p+1)
    scale = 10**30
    acc = scale
    used = 0
    for p in range(5,limit+1,4):
        if not prime[p]:
            continue
        unit = 10**10
        d = root_power_of_two(unit**sigma.denominator * p**sigma.numerator, sigma.denominator)
        numerator = d*(d**4 + 76*d**3*unit + 230*d*d*unit**2 + 76*d*unit**3 + unit**4)
        denominator = (d-unit)**5
        acc = (acc*numerator + denominator-1)//denominator
        used += 1
    wheel = 420
    residues = sum(gcd(r,wheel)==1 and r%4==1 for r in range(wheel))
    assert residues == 48 and limit % wheel == 0
    eta = sigma-1
    power = root_power_of_two(limit**eta.numerator,eta.denominator)
    reciprocal_sum = Fraction(residues,power)*(Fraction(1,limit)+1/(wheel*eta))
    log_tail = 81*reciprocal_sum/(1-Fraction(81,limit))
    assert log_tail < 16
    majorant = Fraction(acc,scale)/(1-log_tail/16)**16
    print(f"Euler product sigma={sigma}, {used} factors through {limit}, including tail < {upper_scientific(majorant)}")
    return majorant


def main():
    # Normalized displacements at 19 have square endpoints iff t is in A.
    squares = {i*i % 19 for i in range(19)}
    allowed = {t for t in range(19) if (1+t)%19 in squares and (1-t)%19 in squares}
    assert allowed == {0,3,4,15,16}
    for domain in (allowed, allowed-{0}):
        marginals = Counter(((x+y)%19 in allowed,(y-x)%19 in allowed)
                            for x in domain for y in domain)
        plus = marginals[True,False]+marginals[True,True]
        minus = marginals[False,True]+marginals[True,True]
        print(f"F19 ordered classes {len(domain)**2}: sum={plus}, difference={minus}, both={marginals[True,True]}")
    e = 65
    limit = (e*e-1)//24
    offsets = (2016,3000,3696,4056)
    assert all(value%24 == 0 for value in offsets)
    full = [v//24 for v in offsets]
    assert len(full) == (3*3-1)//2
    buckets = unsigned_buckets_19(((2,1,1),(3,2,1)))
    actual = Counter(min(t,19-t) for v in offsets for t in (v*pow(e*e,-1,19)%19,))
    assert buckets == {j:actual[j] for j in (0,3,4)} == {0:0,3:2,4:2}
    print("e=65 unsigned buckets from Gaussian factors:",buckets)
    for modulus in (1,19):
        geometry_counts = geometry(limit,modulus,(5,13))
        classes = slot_classes(e,modulus,full)
        scores = model_scores(geometry_counts,classes)
        # Direct Mobius count of the four-distinct-slot geometries.
        def shapes(m):
            return ((m-1)**2//4 - m//3) if m else 0
        primitive = shapes(limit)-shapes(limit//25)-shapes(limit//169)+shapes(0)
        assert sum(geometry_counts.values()) == primitive
        if modulus == 1:
            assert scores[9] == Fraction(primitive*comb(4,4),comb(limit,4))
            pairs_mean = Fraction(primitive*comb(4,2),comb(limit,2))
            assert full[0]+full[1] > limit and full == sorted(full)
            print(f"e=65 distinct complete corner pairs with admissible geometry: observed=0, unstratified mean={pairs_mean}")
        else:
            assert scores[9] == 0
        print(f"e=65 q={modulus} geometries={primitive} full slots={len(full)}")
        print("  expected counts 6..9:", *(f"{j}={scores[j]}" for j in range(6,10)))
    # A second held-fixed center comes from the archived seven-square orbit.
    # These are seven inequivalent representations U^2+V^2=425^2.
    # Jacobi's count certifies the list. We do not form candidate grids.
    e = 425
    reps = ((255,340),(119,408),(87,416),(385,180),(375,200),(65,420),(297,304))
    assert all(u*u+v*v == e*e and 2*u*v%24 == 0 for u,v in reps)
    full = sorted({2*u*v//24 for u,v in reps})
    assert len(full) == (5*3-1)//2 == 7
    assert gcd(41496//24,138600//24) == 7 and e%7 != 0
    for modulus in (1,19):
        geometry_counts = geometry((e*e-1)//24,modulus,(5,17))
        scores = model_scores(geometry_counts,slot_classes(e,modulus,full))
        print(f"e=425 q={modulus}, expected 6..9:", *(f"{j}={float(scores[j]):.8g}" for j in range(6,10)))
    products = {s:euler_majorant(s) for s in (Fraction(11,8),Fraction(23,16),Fraction(3,2))}
    for e_min in (5*10**12,10**15):
        bounds = {}
        for sigma, majorant in products.items():
            exponent = 4-sigma
            denominator = root_power_of_two(e_min**exponent.numerator,exponent.denominator)
            bounds[sigma] = 12*majorant/denominator
        best = min(bounds,key=bounds.get)
        baseline = bounds[best]
        print(f"selected sigma for {e_min}: {best}")
        # Count the candidate geometries per ordered residue pair. The possible
        # numerators across those pairs use disjoint ordered tuples of labels.
        for modulus in (1,19):
            min_slots = (e_min**2 - 1)//24
            loss = 1
            if modulus > 1:
                loss = (modulus * Fraction(min_slots+2*modulus,min_slots))**2
                loss *= Fraction(min_slots,min_slots-4*modulus)**4
            print(f"model tail e >= {e_min}, q={modulus}: <= {upper_scientific(baseline*loss)}")


if __name__ == "__main__":
    main()
