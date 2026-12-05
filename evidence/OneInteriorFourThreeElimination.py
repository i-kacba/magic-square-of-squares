from collections import Counter
from itertools import combinations, product

from sympy import Poly, cancel, factor_list, symbols


q, x, z = symbols("q x z")
variables = (q, x, z)
residual = (q*x, q**2*x*z, z/(q**2*x), 1/(q**2*z))
conjugate = tuple(1/u for u in residual)
histogram = Counter()
examples = {}
unique_extreme = {}
for corners in combinations(range(4), 2):
    i, j = corners
    k, l = [u for u in range(4) if u not in corners]
    for s, t, u in product((-1, 1), repeat=3):
        def error(values):
            a, b, c, d = (values[i], s*values[j], t*values[k], u*values[l])
            return c - a - b, d - a + b

        U, V = error(residual)
        Ubar, Vbar = error(conjugate)
        numerator, _ = cancel(U*Vbar - Ubar*V).as_numer_denom()
        _, factors = factor_list(numerator, *variables)
        signature = tuple(sorted(
            (Poly(f, *variables).total_degree(), len(Poly(f, *variables).terms()), m)
            for f, m in factors
        ))
        surviving = [f for f, m in factors if len(Poly(f, *variables).terms()) > 2]
        witnesses = []
        for f in surviving:
            terms = Poly(f, *variables).terms()
            for h, variable in enumerate(variables):
                extreme = [coeff for power, coeff in terms if power[h] == max(t[0][h] for t in terms)]
                if len(extreme) == 1 and abs(extreme[0]) in (1, 2):
                    witnesses.append(str(variable))
        if witnesses:
            unique_extreme.setdefault(corners, []).append(((1, s, t, u), witnesses))
        histogram[signature] += 1
        examples[signature] = (corners, (1, s, t, u), factors)

print("48 sign and corner assignments after identifying overall negation")
for signature, count in sorted(histogram.items()):
    print(f"{signature}: {count}")
    print(f"  representative {examples[signature]}")
print("Unique extreme terms of residual factors at odd primes")
for corners, cases in sorted(unique_extreme.items()):
    print(f"{corners}: {cases}")
print(f"Total: {sum(map(len, unique_extreme.values()))}")

