from math import isqrt, prod
import sys

from search import MIN_CENTER_ROOT, check_center, split_prime, stop_if_requested


FIXED = {
    'A': ((1009, 2), (1013, 1), (1021, 1)),
    'B': ((37, 3), (41, 2), (1009, 1)),
}


def prime_sieve(limit):
    prime = bytearray(b'\x01') * limit
    prime[0] = prime[1] = 0
    for divisor in range(2, isqrt(limit - 1) + 1):
        if prime[divisor]:
            start = divisor * divisor
            prime[start:limit:divisor] = b'\x00' * ((limit - 1 - start) // divisor + 1)
    return prime


def scan(family, lo, hi):
    fixed = FIXED[family]
    prime = prime_sieve(max(hi, max(p for p, _ in fixed) + 1))
    assert all(prime[p] and p % 4 == 1 for p, _ in fixed)
    gaussian = tuple((p, split_prime(p), k) for p, k in fixed)
    fixed_primes = {p for p, _ in fixed}
    fixed_powers = [p**k for p, k in fixed]
    fixed_product = prod(fixed_powers)
    count = pairs = 0
    first = last = None
    for p in range(lo + (1 - lo) % 4, hi, 4):
        if not prime[p] or p in fixed_primes:
            continue
        e = fixed_product * p
        if e < MIN_CENTER_ROOT or max(p, *fixed_powers)**2 >= e:
            continue
        stop_if_requested()
        factors = (*gaussian, (p, split_prime(p), 1))
        e, size, tried = check_center(factors, record_hourglass=True)
        if first is None:
            first = (e, p, size)
            print(f'FIRST family={family} center={e} sets={factors} offsets={size}', flush=True)
        last = (e, p, size)
        count += 1
        pairs += tried
    print(f'Four blocks family={family} p_range=[{lo},{hi}) centers={count} '
          f'first={first} last={last} pairs_after_max_offset={pairs} hits=0', flush=True)


if __name__ == '__main__':
    family, lo, hi = sys.argv[1:]
    scan(family, int(lo), int(hi))
