from edge_sieve import BAD, local_signatures, profiles, squareclass


def main():
    initial = profiles()
    primes = BAD + (23,)
    moduli = {p: local_signatures(p)[0] for p in primes}
    by_prime = {p: {k: local_signatures(p, k)[3] for k in range(1, 10) if p**k <= moduli[p]} for p in primes}
    all_pass = {p: {k: {d for d in initial if tuple(squareclass(z,p) for z in d) in possible}
                    for k, possible in by_prime[p].items()} for p in primes}
    for p in primes:
        all_pass[p][0] = initial
    choice = {p: max(all_pass[p]) for p in primes}
    for p in sorted(primes, key=moduli.get, reverse=True):
        remaining = set.intersection(*(all_pass[q][choice[q]] for q in primes if q != p))
        choice[p] = next(k for k in sorted(all_pass[p]) if len(remaining & all_pass[p][k]) == 4)
    current = initial
    for p,k in choice.items():
        if not k:
            continue
        current &= all_pass[p][k]
        print(f'NECESSARY p={p} exponent={k} modulus={p**k} signature_count={len(by_prime[p][k])} remaining={len(current)}')
    print(f'RETAIN {sorted(current)}')


if __name__ == '__main__':
    main()
